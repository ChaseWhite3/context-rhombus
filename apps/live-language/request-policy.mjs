// The backend stays on loopback. An explicit HTTPS origin can be allowed for
// an authenticated reverse proxy such as Tailscale Serve.
export function requestPolicy(port, externalOrigin) {
  const hosts = new Set([`127.0.0.1:${port}`, `localhost:${port}`]);
  const origins = new Set([...hosts].map(host => `http://${host}`));
  if (externalOrigin) {
    const url = new URL(externalOrigin);
    if (url.protocol !== 'https:' || url.username || url.password || url.pathname !== '/' || url.search || url.hash) {
      throw new Error('WORKBENCH_ORIGIN must be a single HTTPS origin without a path.');
    }
    hosts.add(url.host);
    origins.add(url.origin);
  }
  return (request, requireOrigin = false) => hosts.has(request.headers.host) &&
    (request.headers.origin ? origins.has(request.headers.origin) : !requireOrigin);
}
