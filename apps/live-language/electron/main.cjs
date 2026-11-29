const { app, BrowserWindow, dialog } = require('electron');
const { fork } = require('node:child_process');
const path = require('node:path');
let server;

app.whenReady().then(() => {
  server = fork(path.join(__dirname, '..', 'server.mjs'), [], {
    env: { ...process.env, ELECTRON_RUN_AS_NODE: '1', PORT: '4327' },
    stdio: ['ignore', 'pipe', 'pipe', 'ipc'],
  });
  let logs = '';
  server.stderr.on('data', chunk => { logs = (logs + chunk).slice(-3000); });
  server.on('message', message => {
    if (!message.ready) return;
    const window = new BrowserWindow({
      width: 1440, height: 940, minWidth: 760, minHeight: 620,
      title: 'Closer · Live language', backgroundColor: '#f7f6f2',
      webPreferences: { nodeIntegration: false, contextIsolation: true, sandbox: true },
    });
    window.webContents.setWindowOpenHandler(() => ({ action: 'deny' }));
    window.webContents.on('will-navigate', (event, url) => {
      if (new URL(url).origin !== new URL(message.url).origin) event.preventDefault();
    });
    window.loadURL(message.url);
  });
  server.on('exit', code => {
    if (code && !app.isQuitting) dialog.showErrorBox('Local service stopped', logs || `Exit code ${code}`);
  });
});
app.on('window-all-closed', () => app.quit());
app.on('before-quit', () => { app.isQuitting = true; server?.kill(); });
