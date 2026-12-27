'use strict'

// Verify the recovery snapshot. With a destination, also create a fresh tree.
// No recovered code is run and the fragments directory is never installed.
const fs = require('node:fs')
const path = require('node:path')
const { createHash } = require('node:crypto')

const args = process.argv.slice(2)
if (args.length > 1) throw Error('Usage: node restore.js [new-directory]')
const list = fs.readFileSync(path.join(__dirname, 'manifest.tsv'), 'utf8').trimEnd().split('\n')
if (list.shift() !== 'path\tgit_blob\tobserved_prefix') throw Error('Bad manifest header')
const files = new Map()
for (const row of list) {
  const [name, expected] = row.split('\t')
  if (!/^oracle\/(?:lean|notes|sim\/cart)\/(?:[\w-]+\/)*[\w-]+\.\w+$/.test(name) ||
      files.has(name)) throw Error('Invalid or duplicate entry ' + name)
  const data = fs.readFileSync(path.join(__dirname, 'snapshot', name + '.txt'))
  const sha = createHash('sha1').update('blob ' + data.length + '\0').update(data).digest('hex')
  if (sha !== expected) throw Error('Git blob mismatch for ' + name)
  files.set(name, data)
}
if (!files.size) throw Error('Empty snapshot')
console.log('Verified', files.size, 'snapshot files')
if (args.length) {
  const dest = path.resolve(args[0])
  fs.mkdirSync(dest)
  for (const [name, data] of files) {
    const target = path.join(dest, name)
    fs.mkdirSync(path.dirname(target), {recursive: true})
    fs.writeFileSync(target, data, {flag: 'wx'})
  }
  console.log('Recovered files in', dest)
}
