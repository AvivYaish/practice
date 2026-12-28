// Optional. With this file beside index.html on a website, the app also opens without internet. Online you always get the newest page, unless the network takes over 4 seconds.
addEventListener('install',() => skipWaiting())
addEventListener('activate',event => event.waitUntil((async () => {
  await clients.claim()
  const store = await caches.open('practice')
  for (const {url} of await clients.matchAll()) await store.add(url.split(/[?#]/)[0]).catch(() => {}) // The page that is open right now, too.
})()))
addEventListener('fetch',event => {
  const {request} = event, {origin,pathname} = new URL(request.url), key = origin+pathname
  if (request.mode !== 'navigate' || origin !== location.origin) return
  const store = caches.open('practice')
  const fresh = fetch(key,{cache:'no-cache'}).then(async answer => {
    if (answer.ok && !answer.redirected) await (await store).put(key,answer.clone())
    return answer
  })
  event.waitUntil(fresh.catch(() => {}))
  event.respondWith((async () => {
    const kept = await (await store).match(key)
    if (!kept) return fresh.then(answer => answer.redirected ? Response.redirect(answer.url) : answer)
    return Promise.race([fresh.then(answer => answer.ok && !answer.redirected ? answer : kept).catch(() => kept),new Promise(done => setTimeout(done,4000,kept))])
  })())
})
