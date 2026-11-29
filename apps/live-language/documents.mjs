import { readFile, readdir, writeFile } from 'node:fs/promises';
import { createHash } from 'node:crypto';
import path from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

export const workspaceRoot = path.resolve(fileURLToPath(new URL('../..', import.meta.url)));
const folders = ['apps/live-language/examples', 'tutorials/1-toy-requirement'];
const hash = source => createHash('sha256').update(source).digest('hex');

export async function listDocuments() {
  const groups = await Promise.all(folders.map(async folder => (await readdir(path.join(workspaceRoot, folder)))
    .filter(name => name.endsWith('.rhm')).sort().map(name => {
      const id = `${folder}/${name}`;
      return { id, name, uri: pathToFileURL(path.join(workspaceRoot, id)).href };
    })));
  return groups.flat();
}

export async function readDocument(id) {
  const entry = (await listDocuments()).find(doc => doc.id === id);
  if (!entry) throw Object.assign(new Error('Choose a Rhombus file from this workspace.'), { status: 404 });
  const source = await readFile(path.join(workspaceRoot, id), 'utf8');
  return { ...entry, source, hash: hash(source) };
}

// Serialize saves so two browser windows cannot both pass the same hash check.
let saving = Promise.resolve();
export function saveDocument(id, source, expectedHash) {
  const next = saving.catch(() => {}).then(async () => {
    const current = await readDocument(id);
    if (current.hash !== expectedHash) throw Object.assign(new Error('This file changed on disk. Reload it before saving.'), { status: 409 });
    if (typeof source !== 'string' || Buffer.byteLength(source) > 256_000) {
      throw Object.assign(new Error('The editor accepts files up to 256 KB.'), { status: 400 });
    }
    await writeFile(path.join(workspaceRoot, id), source, 'utf8');
    return { ...current, source, hash: hash(source) };
  });
  saving = next;
  return next;
}
