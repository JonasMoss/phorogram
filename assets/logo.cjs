// Original 320-pixel title screen. Run node assets/logo.cjs from the root.
// Colodore palette by Pepto, https://lospec.com/palette-list/colodore
const fs = require('node:fs'), zlib = require('node:zlib')
const colors = '000000 4a4a4a 7b7b7b b2b2b2 ffffff 813338 c46c71 553800 8e5029 edf171 a9ff9f 56ac4d 75cec8 706deb 2e2c9b 8e3c97'.split(' ')
const W=320,H=100, pixels = new Uint8Array(W*H)
function put(x,y,c) {
  if(x>=0 && x<W && y>=0 && y<H) pixels[y*W+x]=c
}
function bar(x,y,w,h,c) {
  for(let j=y;j<y+h;j++) for(let i=x;i<x+w;i++) put(i,j,c)
}
function gleam(x,y,c) {
  bar(x-2,y,5,1,c)
  bar(x,y-3,1,7,c)
  put(x,y,4)
}
let seed=64
function rand(n){ seed=seed*16807%2147483647; return Math.floor(seed*n/2147483647) }
for(let i=0;i<100;i++) put(rand(W),rand(58),[14,13,15,12,4][rand(5)])
for(const [x,y] of [[16,25],[92,13],[216,19],[294,12],[281,31],[110,28]]) gleam(x,y,13)
// Striped sun and two unequal histogram peaks
for(let y=5;y<45;y++){
  const w=Math.round(Math.sqrt(32**2-(y-37)**2))
  if(y>16 && (y%5===0 || y>26 && y%5===1)) continue
  bar(160-w,y,2*w+1,1,y<9?4:y<18?9:y<24?8:y<32?6:15)
}
for(let x=0;x<W;x+=8){
  const g=(u,s)=>Math.exp(-(((x+4-u)/s)**2))
  const y=48-Math.round(31*g(65,31)+18*g(102,27)+34*g(243,22)+15*g(213,31)+6*g(276,20))
  bar(x,y,7,62-y,14)
  bar(x,y,7,2,12)
  bar(x,y+2,7,3,13)
  for(let j=y+7;j<56;j+=4) bar(x,j,7,1,0)
}
// Perspective floor
for(let y=66;y<H;y++){
  for(let n=-26;n<=26;n++) put(160+Math.round(n*(y-60)*1.24),y,14)
}
for(const y of [67,69,72,77,85,97]) bar(0,y,W,1,y===69?13:14)
// Nine custom glyphs. Each row is a nine-bit mask.
const glyphs={
 P:[510,511,455,455,511,510,448,448,448],
 H:[455,455,455,511,511,455,455,455,455],
 O:[254,511,455,455,455,455,455,511,254],
 R:[510,511,455,455,511,508,462,455,455],
 G:[255,511,448,448,479,455,455,511,254],
 A:[124,254,455,455,511,511,455,455,455],
 M:[387,455,495,511,511,471,455,455,455]
}
const face=new Set()
for(const [i,ch] of [...'PHOROGRAM'].entries()){
  for(let y=0;y<27;y++) for(let x=0;x<27;x++){
    const u=Math.floor(x/3),v=Math.floor(y/3)
    if(glyphs[ch][v] & (256>>u)){
      const a=23+i*31+x+Math.floor((26-y)/3)-4
      face.add((35+y)*W+a)
    }
  }
}
for(const k of face) bar(k%W-2,Math.floor(k/W)-2,6,11,0)
for(let j=6;j>=1;j--) for(const k of face) pixels[k+j*W-Math.floor(j/3)]=j>4?14:j>2?15:5
const chrome=[4,4,12,12,12,13,13,13,13,14,14,14,13,4,9,9,9,8,8,6,6,6,15,15,15,6,9]
for(const k of face){
  const y=Math.floor(k/W)-35
  let c=chrome[y]
  if(!face.has(k+1)) c=y<13?14:5
  if(!face.has(k-W)||!face.has(k-1)) c=y<14?4:9
  pixels[k]=c
}
for(const [x,y] of [[32,35],[114,49],[197,35],[268,61]]) gleam(x,y,4)
// Encode an indexed PNG with integer scaling and no interpolation.
function word(n){const b=Buffer.alloc(4); b.writeUInt32BE(n>>>0); return b}
function chunk(name,data){
  const buf=Buffer.concat([Buffer.from(name),data])
  let crc=-1
  for(const v of buf){
    crc^=v
    for(let j=0;j<8;j++) crc=(crc>>>1)^((crc&1)?0xedb88320:0)
  }
  return Buffer.concat([word(data.length),buf,word(~crc)])
}
const scale=4, stride=W*scale+1, data=Buffer.alloc(stride*H*scale)
for(let y=0;y<H*scale;y++) for(let x=0;x<W*scale;x++)
  data[y*stride+1+x]=pixels[Math.floor(y/scale)*W+Math.floor(x/scale)]
fs.writeFileSync('assets/phorogram.png',Buffer.concat([
  Buffer.from('89504e470d0a1a0a','hex'),
  chunk('IHDR',Buffer.concat([word(W*scale),word(H*scale),Buffer.from([8,3,0,0,0])])),
  chunk('PLTE',Buffer.from(colors.join(''),'hex')),
  chunk('IDAT',zlib.deflateSync(data)),chunk('IEND',Buffer.alloc(0))
]))
