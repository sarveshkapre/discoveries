// Recheck the small certificates without the Python bitset recurrence.
// Only the ordered input terms and N are shared. No package dependencies.
import { readFileSync } from 'node:fs'
import assert from 'node:assert/strict'

const data = JSON.parse(readFileSync(new URL('examples.json', import.meta.url), 'utf8'))
assert.deepEqual(data.map(row => row[0]), [3, 4, 5, 6])

function checkSet(h, seq) {
  assert.equal(seq[0], 0)
  assert(seq.every((x, i) => Number.isSafeInteger(h*x) && (!i || x > seq[i-1])))
  const sums = new Set()
  function visit(start, left, total) {
    if (left === 0) {
      assert(!sums.has(total), 'repeated sum '+total)
      sums.add(total)
      return
    }
    for (let i=start; i<seq.length; i++) visit(i, left-1, total+seq[i])
  }
  visit(0,h,0)
}

function checkSkipped(h, seq) {
  const sums = Array.from({length:h+1}, () => [0])
  let total = 0
  for (let i=1; i<seq.length; i++) {
    const lo = seq[i-1]+1, hi = seq[i]
    const hit = new Uint8Array(hi-lo)
    let missing = hi-lo
    // Sweep pairs of sorted sum lists. Only differences in [t*lo,t*hi) matter.
    for (let t=1; t<=h && missing; t++) {
      const P = sums[h].sort((a,b)=>a-b), Q = sums[h-t].sort((a,b)=>a-b)
      let left = 0, right = 0
      for (const u of P) {
        if (!missing) break
        if (u < t*lo) continue
        while (left < Q.length && Q[left] <= u-t*hi) left++
        while (right < Q.length && Q[right] <= u-t*lo) right++
        for (let j=left; j<right; j++) {
          const v = u-Q[j]
          if (v%t) continue
          const k = v/t-lo
          if (!hit[k]) { hit[k]=1; missing-- }
        }
      }
    }
    assert.equal(missing,0,'unexplained candidate '+(lo+hit.indexOf(0)))
    total += hi-lo
    for (let j=1;j<=h;j++) for (const z of sums[j-1]) sums[j].push(z+hi)
  }
  return total
}

function binom(n,k) {
  let x=1n
  for(let i=1;i<=k;i++) x=x*BigInt(n-i+1)/BigInt(i)
  return x
}

function plus([p,q],[a,b]) { return [p*b+q*a,q*b] }
function mass(A) { return A.reduce((s,x)=>plus(s,[1n,BigInt(x+1)]),[0n,1n]) }
let total=0
for(const [h,A,B,N] of data) {
  checkSet(h,A)
  checkSet(h,B)
  total+=checkSkipped(h,A)
  assert(N>=A.length && A.length>=h)
  const d=binom(h,Math.floor(h/2))
  const [p,q]=plus(plus(mass(A),[BigInt(N-A.length),BigInt(A.at(-1)+2)]),
                    [BigInt(h*h),BigInt(h-1)*d*binom(N,h-1)])
  const [a,b]=mass(B)
  const upper=(p*10n**9n+q-1n)/q, lower=a*10n**9n/b
  assert(upper<lower)
  console.log(h,upper,lower)
}
console.log('Skipped integers checked',total)
