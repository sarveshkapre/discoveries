'use strict';
// Arithmetic from the archived November experiment. The outer replay compares its exact results.
function build(m, perm, extra, special=[[0,0],[1,1]]) {
 const N=8*m, k=Math.log2(N), h=k-3, n=2*N, nodes=[], seen=new Map(), T=-1,F=-2;
 function gate(o,u,v) {
  if(u===v)return u;
  if(o===0){if(u===F||v===F)return F;if(u===T)return v;if(v===T)return u}
  else {if(u===T||v===T)return T;if(u===F)return v;if(v===F)return u}
  if(u>v)[u,v]=[v,u];let key=o+','+u+','+v;
  if(!seen.has(key)){seen.set(key,n+nodes.length);nodes.push([o,u,v])}return seen.get(key)
 }
 const AND=(a,b)=>gate(0,a,b),OR=(a,b)=>gate(1,a,b);
 function join(xs,f,unit){if(!xs.length)return unit;while(xs.length>1){let ys=[];for(let i=0;i<xs.length;i+=2)ys.push(i+1<xs.length?f(xs[i],xs[i+1]):xs[i]);xs=ys}return xs[0]}
 const any=xs=>join(xs,OR,F),all=xs=>join(xs,AND,T);
 const seq=(n,f)=>Array.from({length:n},(_,i)=>f(i));
 function digit(v){let ans=[];while(v.length>=2){ans.push([any(v.filter((_,i)=>!(i%2))),any(v.filter((_,i)=>i%2))]);v=seq(v.length/2,i=>OR(v[2*i],v[2*i+1]))}return ans}
 function encode(start){let b=1<<Math.floor(k/2),a=N/b;return [...digit(seq(b,j=>any(seq(a,i=>start+i*b+j)))), ...digit(seq(a,i=>any(seq(b,j=>start+i*b+j))))]}
 const R=encode(0),C=encode(N);
 const grp=(B,i)=>all(seq(3,j=>B[h+j][i>>j&1]));
 const groups=[seq(8,i=>grp(R,i)),seq(8,i=>grp(C,i))];
 const active=(i,j)=>AND(groups[0][i],groups[1][j]);
 let normal=[];for(let i=0;i<8;i++)for(let d=0;d<5;d++){let j=(i+d)%8;if(!special.some(([x,y])=>i===x&&j===y))normal.push(active(i,j))}
 function plus(x,delta){let carry=[F,T],bits=[];for(let j=0;j<h;j++){let a=x[j];if(!delta|| j<Math.log2(Math.abs(delta))){bits.push(a);continue}
    let b=carry;bits.push([OR(AND(a[0],b[0]),AND(a[1],b[1])),OR(AND(a[1],b[0]),AND(a[0],b[1]))]);
    carry=delta>0?[OR(a[0],b[0]),AND(a[1],b[1])]:[OR(a[1],b[0]),AND(a[0],b[1])];
  }return bits}
 const eq=x=>all(seq(h,j=>OR(AND(x[j][0],C[j][0]),AND(x[j][1],C[j][1]))));
 const eqDelta=d=>eq(plus(R,d)), normalize=i=>((i%m)+m)%m;
 let first=[];for(let d=-2;d<=2;d++){let indices=seq(m,i=>i).filter(i=>perm[i]-i===d);if(indices.length)first.push(AND(any(indices.map(i=>special[0][0]*m+i)),eqDelta(d)))}
 const firstOut=AND(any(first),groups[1][special[0][1]]);
 const secondOut=any(seq(m,i=>AND(special[1][0]*m+i,N+special[1][1]*m+extra[i])));
 const out=any([AND(any(normal),eqDelta(0)),firstOut,secondOut]);
 if(out<0)throw Error('constant output');
 const needed=new Uint8Array(nodes.length);needed[out-n]=1;for(let i=nodes.length-1;i>=0;i--)if(needed[i])for(const v of nodes[i].slice(1))if(v>=n)needed[v-n]=1;
 return {N,n,nodes,out,needed,count:needed.reduce((x,y)=>x+y,0),truth:(r,c)=>{let i=Math.floor(r/m),j=Math.floor(c/m),a=r%m,b=c%m;if((j-i+8)%8>=5)return false;if(i===special[0][0]&&j===special[0][1])return perm[a]===b;if(i===special[1][0]&&j===special[1][1])return extra[a]===b;return a===b}}
}
function band(p){
 const m=p.length, moved=Array(m).fill(-1);let off=0;
 for(let x=0;x<m;x++){if(moved[x]>=0)continue;let cycle=[x];for(let y=p[x];y!==x;y=p[y])cycle.push(y);
 let path=[];for(let j=0;j<cycle.length;j+=2)path.push(j);for(let j=cycle.length-1-(cycle.length%2);j>0;j-=2)path.push(j);
 cycle.forEach((v,j)=>moved[v]=off+path[j]);off+=cycle.length}
 const conjugate=q=>{let z=Array(m);for(let j=0;j<m;j++)z[moved[j]]=moved[q[j]];return z};
 return {p:conjugate(p),conjugate,move:moved}
}
function shuffle(n,seed){let a=Array.from({length:n},(_,i)=>i);for(let i=n-1;i>0;i--){seed=(Math.imul(seed,1664525)+1013904223)>>>0;const j=seed%(i+1);[a[i],a[j]]=[a[j],a[i]]}return a}
function check(B, pairs){let count=0;for(let i=0;i<pairs.length;i+=32){let jmax=Math.min(32,pairs.length-i);let w=new Uint32Array(B.n+B.nodes.length),want=0;for(let j=0;j<jmax;j++){const [r,c]=pairs[i+j];w[r]|=1<<j;w[B.N+c]|=1<<j;if(B.truth(r,c))want|=1<<j}for(let j=0;j<B.nodes.length;j++){if(!B.needed[j])continue;const [op,u,v]=B.nodes[j];if(u<0||v<0||u>=B.n+j||v>=B.n+j)throw Error('malformed gate');w[B.n+j]=op?(w[u]|w[v]):(w[u]&w[v])}if((want>>>0)!==w[B.out])throw Error('circuit disagreement');count+=jmax}return count}

function relabelingChecks() {

function inv(p){let z=[];p.forEach((w,v)=>z[w]=v);return z}
function comp(a,b){return b.map(x=>a[x])}
function allperm(a){if(a.length<2)return [a];return a.flatMap(v=>allperm(a.filter(x=>x!==v)).map(s=>[v,...s]))}
let checked=0,instances=0;const m=4, ps=allperm([0,1,2,3]);for(const p of ps){const sorted=band(p);for(const b of ps){const q=sorted.conjugate(b),B=build(m,sorted.p,q);let pairs=[];for(let i=0;i<B.N;i++)for(let j=0;j<B.N;j++)pairs.push([i,j]);checked+=check(B,pairs);instances++}}
let observationCount=0, checkedObs=0, cases=0;
for(const m of [4,8,16])for(let test=1;test<=20;test++){
 const E=[];for(let i=0;i<8;i++)for(let d=0;d<5;d++)E.push([i,8+(i+d)%8]);
 const order=shuffle(40,test*6581),roots=Array.from({length:16},(_,i)=>i);
 const root=i=>roots[i]===i?i:root(roots[i]);let trees=[],chords=[];
 for(const e of order){let [i,j]=E[e];if(root(i)!==root(j)){roots[root(i)]=root(j);trees.push(e)}else chords.push(e)}
 chords=chords.slice(0,2);const obs=[...trees,...chords];if(trees.length!==15)throw Error('disconnected');
 const pi=new Map(obs.map(e=>[e,shuffle(m,1001*(e+1)+8951*test)]));
 let coords=Array(16);coords[0]=Array.from({length:m},(_,i)=>i);
 for(let k=0;k<16;k++)for(const e of trees){const [i,j]=E[e],p=pi.get(e);if(coords[i]&&!coords[j])coords[j]=comp(coords[i],inv(p));if(coords[j]&&!coords[i])coords[i]=comp(coords[j],p)}
 const normal=e=>{let [i,j]=E[e];return comp(coords[j],comp(pi.get(e),inv(coords[i])))};
 const S=band(normal(chords[0]));coords=coords.map(c=>comp(S.move,c));
 const first=normal(chords[0]),second=normal(chords[1]),spec=chords.map(e=>[E[e][0],E[e][1]-8]);
 if(first.some((v,i)=>Math.abs(i-v)>2))throw Error('bad bandwidth');
 for(const e of trees)if(normal(e).some((v,i)=>v!==i))throw Error('tree did not normalize');
 const B=build(m,first,second,spec);let pairs=[];
 for(const e of obs){const [i,j]=E[e];for(let a=0;a<m;a++)for(let b=0;b<m;b++){const r=i*m+coords[i][a],c=(j-8)*m+coords[j][b];if(B.truth(r,c)!==(pi.get(e)[a]===b))throw Error('changed observed block');pairs.push([r,c])}}
 checkedObs+=check(B,pairs);observationCount+=obs.length;cases++
}
const m0=2048, s=band(shuffle(m0,721)), b=s.conjugate(shuffle(m0,12007)), big=build(m0,s.p,b);let pairs=[];
for(let j=0;j<8;j++)for(let i=0;i<m0;i++){
 let r=j*m0+i;for(let d=0;d<5;d++){const g=(j+d)%8,expected=(g===0&&j===0)?s.p[i]:(g===1&&j===1)?b[i]:i;pairs.push([r,g*m0+expected],[r,g*m0+(expected+1)%m0]);}
}
return {permutationPairs:instances,labelledCells:checked,randomBasePatterns:cases,obsBlocks:observationCount,gaugedCells:checkedObs,at16384:big.count,allEdges:5*big.N,bigChecks:check(big,pairs),bound:4*16384+3*2048+4*256+52*11+124};
}

function completeBoard() {

const m=2048, orig=shuffle(m,721), extra=shuffle(m,12007), rel=band(orig), B=build(m,rel.p,rel.conjugate(extra));
const N=B.N,all=(1n<<BigInt(N))-1n,nw=B.n+B.nodes.length,fan=Array.from({length:nw},()=>[]),base=Array(nw).fill(0n);
for(let i=0;i<N;i++)base[N+i]=1n<<BigInt(i);
for(let i=0;i<B.nodes.length;i++){if(!B.needed[i])continue;let [op,l,r]=B.nodes[i],v=B.n+i;fan[l].push(v);fan[r].push(v);base[v]=op?(base[l]|base[r]):(base[l]&base[r]);}
if(base[B.out]!==0n)throw Error('spontaneous output');
let st=new Int32Array(nw),pending=new Int32Array(nw),vals=Array(nw),updates=0;
for(let group=0;group<8;group++)for(let sheet=0;sheet<m;sheet++){
 let row=group*m+rel.move[sheet],gen=row+1,queue=[row];vals[row]=all;st[row]=gen;pending[row]=gen;
 for(let q=0;q<queue.length;q++){
  let v=queue[q];pending[v]=0;
  if(v>=B.n){let [op,l,r]=B.nodes[v-B.n];let a=st[l]===gen?vals[l]:base[l],b=st[r]===gen?vals[r]:base[r];
   let z=op?(a|b):(a&b);if(z===(st[v]===gen?vals[v]:base[v]))continue;vals[v]=z;st[v]=gen;updates++}
  for(let w of fan[v])if(pending[w]!==gen){pending[w]=gen;queue.push(w)}
 }
 let want=0n;for(let delta=0;delta<5;delta++){let j=(group+delta)%8;let target=delta===0&&group===0?orig[sheet]:delta===0&&group===1?extra[sheet]:sheet;want|=1n<<BigInt(j*m+rel.move[target]);}
 if((st[B.out]===gen?vals[B.out]:base[B.out])!==want)throw Error('full-row mismatch '+row)
}
return {N,gates:B.count,cells:N*N,edges:5*N,nonedges:N*N-5*N,updates};
}

const small = relabelingChecks();
const board = completeBoard();
const expected = {
    permutationPairs: 576, labelledCells: 589824, randomBasePatterns: 60,
    obsBlocks: 1020, gaugedCells: 114240, at16384: 73189, allEdges: 81920,
    bigChecks: 163840, bound: 73400,
};
for (const [key,value] of Object.entries(expected)) {
    if (small[key] !== value) throw new Error("unexpected " + key);
}
for (const [key,value] of Object.entries({N:16384, gates:73189, cells:268435456, edges:81920, nonedges:268353536})) {
    if (board[key] !== value) throw new Error("unexpected " + key);
}
console.log(JSON.stringify({small, board}, null, 2));
