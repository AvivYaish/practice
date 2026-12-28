// Optional. With this file beside index.html on a website, the app opens at once from the copy on this device, also without internet. Each visit fetches the newest page meanwhile, and the app then changes to it by itself.
const store = caches.open('practice'), place = url => { const {origin,pathname} = new URL(url); return origin+pathname.replace(/index\.html$/,'') } // Without what follows ? or #, which can hold a code.
let last // The latest visit's fetch.
async function renew(url) {
  const answer = await fetch(url.split(/[?#]/)[0],{cache:'no-cache'})
  if (!answer.ok || answer.redirected) return {answer}
  const text = await answer.clone().text(), kept = await (await store).match(place(url)), newer = !!kept && await kept.text() !== text
  if (text.includes('<title>Practice Test</title>') && (newer || !kept)) await (await store).put(place(url),answer.clone())
  return {answer,newer}
}
addEventListener('install',() => skipWaiting())
addEventListener('activate',event => event.waitUntil((async () => {
  await clients.claim()
  for (const {url} of await clients.matchAll()) await renew(url).catch(() => {}) // The page that is open right now, too.
})()))
addEventListener('fetch',event => {
  const {request} = event
  if (request.mode !== 'navigate' || request.method !== 'GET') return
  const fresh = renew(request.url)
  event.waitUntil(last = fresh.catch(() => ({})))
  event.respondWith((async () => await (await store).match(place(request.url)) || fresh.then(({answer}) => answer.redirected ? Response.redirect(answer.url) : answer))())
})
// The app asks this once it has started.
addEventListener('message',event => event.waitUntil(Promise.resolve(last).then(visit => { if (visit?.newer) event.source.postMessage('newer') })))
