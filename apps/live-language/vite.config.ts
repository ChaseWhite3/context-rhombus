import { defineConfig } from 'vite';
import react from '@vitejs/plugin-react';

export default defineConfig({ plugins: [react()], resolve: { dedupe: ['vscode', 'monaco-editor'] },
  optimizeDeps: { include: ['monaco-editor', 'vscode', 'monaco-languageclient/editorApp',
    'monaco-languageclient/lcwrapper', 'monaco-languageclient/vscodeApiWrapper', 'monaco-languageclient/workerFactory'] },
});
