import {createHash, randomUUID} from 'node:crypto';
import {mkdir, readFile, realpath, rename, rm, stat, writeFile} from 'node:fs/promises';
import {connect} from 'node:net';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {parseArgs} from 'node:util';
import {McpServer} from '@modelcontextprotocol/server';
import {serveStdio, StdioServerTransport} from '@modelcontextprotocol/server/stdio';
import {z} from 'zod';
import draftHelper from '../vscode/stepper-draft-helper.cjs';

const {values} = parseArgs({options: {
  workspace: {type: 'string'}, 'drafts-dir': {type: 'string'}, engine: {type: 'string'}
}});
if (!values.workspace) throw new Error('Supply --workspace with the folder containing the Redex program.');
const workspace = await realpath(values.workspace);
const engine = values.engine || fileURLToPath(new URL('../racket/stepper-draft.rkt', import.meta.url));
const draftsDir = values['drafts-dir'];
const file = z.string().min(1).describe('Path of the chosen .rkt source, relative to this workspace.');
const datum = z.string().min(1).describe('One Racket datum as text, for example (add 1 2).');

function outside(relative) {
  return relative === '' || relative === '..' || relative.startsWith('..' + path.sep) || path.isAbsolute(relative);
}
async function source(relative) {
  if (path.isAbsolute(relative) || path.extname(relative) !== '.rkt')
    throw new Error('Choose a workspace-relative .rkt source path.');
  const lexical = path.resolve(workspace, relative);
  if (outside(path.relative(workspace, lexical))) throw new Error('Choose a .rkt file inside this workspace.');
  const filename = await realpath(lexical);
  const local = path.relative(workspace, filename);
  if (outside(local) || path.extname(filename) !== '.rkt' || !(await stat(filename)).isFile())
    throw new Error('Choose a .rkt file inside this workspace.');
  return {filename, local: local.split(path.sep).join('/')};
}

async function hash(filename) {
  return createHash('sha256').update(await readFile(filename)).digest('hex');
}

async function query(relative, action, input, expected) {
  const {filename, local} = await source(relative);
  const sourceHash = await hash(filename);
  const changed = 'The source changed. Inspect it again before proposing a stepper.';
  if (expected !== undefined && expected !== sourceHash) throw new Error(changed);
  const result = await draftHelper.runDraftHelper(engine, action, filename, input);
  if (await hash(filename) !== sourceHash) throw new Error(changed);
  return {file: local, sourceHash, ...result};
}

async function propose({file, sourceHash, ...input}) {
  const proposal = await query(file, 'propose', input, sourceHash);
  if (!draftsDir) return {...proposal, status: 'preview'};
  const id = Date.now() + '-' + randomUUID();
  const record = {version: 1, id, input, ...proposal};
  await mkdir(draftsDir, {recursive: true, mode: 0o700});
  const temp = path.join(draftsDir, '.' + id + '.tmp');
  try {
    await writeFile(temp, JSON.stringify(record), {flag: 'wx', mode: 0o600});
    await rename(temp, path.join(draftsDir, id + '.json'));
  } finally {
    await rm(temp, {force: true});
  }
  return {...proposal, id, status: 'awaiting_review',
    next: 'Show the draft and its meaning to the user. In the target folder, run Reflex: Review Stepper Draft to preview and apply it in the editor.'};
}

function makeServer() {
  const server = new McpServer({name: 'reflex-stepper-assistant', version: '1.0.0'});
  function tool(name, description, inputSchema, readOnlyHint, run) {
    server.registerTool(name, {description, inputSchema,
      annotations: {readOnlyHint, destructiveHint: false, openWorldHint: false}}, async args => {
      try {
        const result = await run(args);
        return {content: [{type: 'text', text: JSON.stringify(result)}], structuredContent: result};
      } catch (error) {
        return {isError: true, content: [{type: 'text', text: error.message}]};
      }
    });
  }
  tool('inspect_stepper_source', 'Inspect a chosen Redex source for languages, nonterminals, reduction relations and existing stepper calls. Reads its declarations without evaluating the model. Use the returned sourceHash when proposing a stepper.',
    z.object({file}), true, ({file}) => query(file, 'inspect'));
  tool('propose_stepper', 'Prepare a stepper draft for human review. For an existing relation, supply its name and a starting term. When a grammar has no relation, first ask the user for a specific before/after example and choose its language and nonterminal. This describes one concrete root transition. The tool never edits or runs the user program.',
    z.object({file, sourceHash: z.string().regex(/^[a-f0-9]{64}$/), term: datum,
      relation: z.string().optional().describe('Existing named reduction relation.'),
      language: z.string().optional(), nonterminal: z.string().optional(),
      before: datum.optional(), after: datum.optional()}), !draftsDir, propose);
  return server;
}
// Report a live session only after a successful MCP response has gone out over stdio.
// This works for both initialize-based clients and clients using server/discover.
class MonitoredStdioTransport extends StdioServerTransport {
  closed = false;
  statusSocket;

  async send(message) {
    await super.send(message);
    if (this.closed || this.statusSocket || !('result' in message)) return;
    const socket = connect({host: '127.0.0.1', port: Number(process.env.REFLEX_STATUS_PORT)},
      () => socket.write(process.env.REFLEX_STATUS_TOKEN));
    this.statusSocket = socket;
    socket.on('error', () => socket.destroy());
    socket.unref();
  }

  async close() {
    this.closed = true;
    this.statusSocket?.destroy();
    await super.close();
  }
}

const port = Number(process.env.REFLEX_STATUS_PORT);
const monitored = Number.isInteger(port) && port > 0 && port <= 65535 && process.env.REFLEX_STATUS_TOKEN;
serveStdio(makeServer, monitored ? {transport: new MonitoredStdioTransport()} : {});
