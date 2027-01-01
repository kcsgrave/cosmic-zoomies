// Offline play. New files win when online; the saved copy steps in when offline or slow.
const C='cosmic-zoomies-1.1',F=['./','gfx.js','logo.webp','manifest.webmanifest','icon-180.png','icon-192.png','icon-512.png'];
self.addEventListener('install',e=>e.waitUntil(caches.open(C).then(c=>c.addAll(F)).then(()=>self.skipWaiting())));
self.addEventListener('activate',e=>e.waitUntil(caches.keys().then(k=>Promise.all(k.filter(x=>x.startsWith('cosmic-zoomies-')&&x!==C).map(x=>caches.delete(x)))).then(()=>self.clients.claim())));
self.addEventListener('fetch',e=>{const r=e.request;if(r.method!=='GET')return;const own=new URL(r.url).origin===location.origin,font=/fonts\.(googleapis|gstatic)\.com$/.test(new URL(r.url).hostname);if(!own&&!font)return;
 e.respondWith((async()=>{const c=await caches.open(C),hit=await c.match(r,{ignoreSearch:true});if(font&&hit)return hit;
  const net=fetch(r,own?{cache:'no-cache'}:undefined).then(a=>{if(a.ok||a.type==='opaque')c.put(r,a.clone());return a});
  if(!hit)return net;net.catch(()=>{});return Promise.race([net.catch(()=>hit),new Promise(k=>setTimeout(()=>k(hit),4000))])})())});
