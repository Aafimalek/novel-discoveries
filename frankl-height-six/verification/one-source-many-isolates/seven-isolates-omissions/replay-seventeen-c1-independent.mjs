// Independent replay of the C1 (both slices tall) exclusion at budget 17.
// Exact rational arithmetic with BigInt; all (p,q) enumerated explicitly; M_L by
// brute force over every slice size; small tall-slice maxima by raw enumeration.
const gcd=(x,y)=>{x=x<0n?-x:x;y=y<0n?-y:y;while(y){[x,y]=[y,x%y]}return x};
class Q{constructor(n,d=1n){n=BigInt(n);d=BigInt(d);if(d<0n){n=-n;d=-d}const g=gcd(n,d)||1n;this.n=n/g;this.d=d/g}
 add(o){return new Q(this.n*o.d+o.n*this.d,this.d*o.d)} sub(o){return new Q(this.n*o.d-o.n*this.d,this.d*o.d)}
 mul(o){return new Q(this.n*o.n,this.d*o.d)} div(o){return new Q(this.n*o.d,this.d*o.n)}
 cmp(o){const x=this.n*o.d-o.n*this.d;return x<0n?-1:x>0n?1:0} toNum(){return Number(this.n)/Number(this.d)}}
const q=(n,d=1)=>new Q(n,d); const max=(...a)=>a.reduce((x,y)=>x.cmp(y)>=0?x:y); const Z=q(0);
// ---- raw enumeration of intersection-closed families with empty set, no 4-chain ----
function rawBest(np,nc,theta){ // ground bits 0..np-1 are Pi, rest core
  const n=np+nc, N=1<<n, piMask=(1<<np)-1;
  const pc=x=>{let c=0;while(x){c+=x&1;x>>=1}return c};
  const subs=[];for(let s=1;s<N;s++) if(pc(s&piMask)<=1) subs.push(s);
  let best=0; const m=subs.length;
  // depth-first over subsets of subs (m<=15 for n<=4)
  for(let mask=0;mask<(1<<m);mask++){
    const fam=[0];for(let i=0;i<m;i++) if(mask>>i&1) fam.push(subs[i]);
    const S=new Set(fam);let ok=true;
    for(let i=0;i<fam.length&&ok;i++)for(let j=i+1;j<fam.length;j++) if(!S.has(fam[i]&fam[j])){ok=false;break}
    if(!ok) continue;
    // longest chain (count of sets) via DP on sorted by popcount
    const f=[...fam].sort((x,y)=>pc(x)-pc(y));const h=new Map();let H=0;
    for(const x of f){let v=1;for(const y of f){if(y!==x&&(y&x)===y&&h.has(y))v=Math.max(v,h.get(y)+1)}h.set(x,v);H=Math.max(H,v)}
    if(H>3) continue;
    let cost=0;for(const x of fam) cost+=Math.max(0,2*pc(x)-theta);
    if(cost>best) best=cost;
  }
  return best;
}
function Ns(n){return [0,1,2,3,4,2,3][n]}
function Phi(n){
  const sm = n>=7 ? max(q((n+4)**2,8),q(6*(n+2))) : q(Ns(n)*(n+4)**2,8);
  const lg = n<4 ? Z : q(8*n).add(q(8*n*n,n-1));
  return q(Math.max(0,2-n)+2*(n+2)).add(sm).add(lg); }
function psi(c){return c===0?q(2):c===1?q(4):q(c+2)}
let okSmall=true;
for(let n=0;n<=4;n++){const v=rawBest(0,n,n-2);const ph=Phi(n);console.log(`raw Gamma*(${n},${n-2}) = ${v}  Phi=${ph.toNum().toFixed(2)}`);if(q(v).cmp(ph)>0)okSmall=false}
for(let c=0;c<=3;c++)for(let p=0;p+c<=4;p++){const v=rawBest(p,c,c);const bd=q(rawBest(0,c,c-2)).add(q(p).mul(psi(c)));console.log(`projection p=${p} c=${c}: ${v} <= ${bd.toNum()}`);if(q(v).cmp(bd)>0)okSmall=false}
// ---- final inequality, all (p,q) ----
const b=q(3),beta=q(5);
function ML(A,B,L){let best=null;for(let k=0;k<=L;k++)for(let bb=1;bb<=k+1;bb++){const v=A.mul(q(bb)).add(B.mul(q(bb*(L-k)+k)).div(q(L)));if(best===null||v.cmp(best)>0)best=v}return best}
let worst=null,fails=0; const LMAX=+process.argv[2]||60;
for(let L=5;L<=LMAX;L++){ const cacheP=new Map(),cacheQ=new Map();
 for(let c=0;c<=L;c++)for(let e=0;e<=1;e++){const s=L-c-e;if(s<0)continue;
  for(let p=0;p<=s;p++){const qq=s-p;
   const a=b.mul(q(4)).add(beta.mul(q(qq-p,L))).div(q(3)); const W=a.mul(q(3)).add(b.mul(q(4)));
   for(const lo of [W.sub(beta),a.add(b.mul(q(4))).sub(beta),a.mul(q(3)).add(b.mul(q(2))).sub(beta),b.mul(q(4)).sub(a).sub(beta),a.mul(q(3)).sub(beta),a.add(b.mul(q(2))).sub(beta)]) if(lo.cmp(Z)<0){console.log('negative low term',L,c,e,p);fails++}
   const P=beta.mul(q(111)).sub(a.mul(q(11))).add(b.mul(q(18)));
   const BI=W.add(beta).mul(q(L+1)).sub(beta.mul(q(2)));
   const Ap=b.mul(q(4)).sub(a).sub(beta); const kp=Ap.n+'/'+Ap.d;
   if(!cacheP.has(kp)) cacheP.set(kp,ML(Ap,beta.mul(q(2)),L));
   const exc=max(beta.mul(q(2)),b.mul(q(4)).sub(a).add(beta),max(Z,cacheP.get(kp)).sub(Ap));
   const T0p=exc.mul(q(2)).add(beta.mul(q(2)));
   const AQ=a.mul(q(3)).sub(b.mul(q(2))).sub(beta); const kq=AQ.n+'/'+AQ.d;
   if(!cacheQ.has(kq)) cacheQ.set(kq,ML(AQ,beta.mul(q(2)),L));
   const Jt=max(Z,cacheQ.get(kq)).mul(q(3)).add(max(Z,a.mul(q(3)).sub(b.mul(q(2))).add(beta)));
   const tall=beta.div(q(L)).mul(Phi(c).mul(q(2)).add(q((1-e)*s).mul(psi(c))));
   const m=P.add(BI).sub(beta.mul(q(2))).sub(T0p).sub(Jt).sub(tall);
   if(m.cmp(Z)<=0){fails++;console.log('FAIL',L,c,e,p,qq,m.toNum())}
   if(worst===null||m.cmp(worst[0])<0) worst=[m,L,c,e,p,qq];
  }}
}

// ---- analytic tail ingredients, checked numerically and at the endpoints ----
function g(A,B){const k=A.add(B).div(B.mul(q(2)));if(k.cmp(Z)<=0)return Z;if(k.cmp(q(1))>=0)return A;return A.add(B).mul(A.add(B)).div(B.mul(q(4)))}
const absq=x=>x.cmp(Z)<0?Z.sub(x):x;
let tailOk=true;
// (i) M_L(A,B) <= L g(A,B) + |A| + B on a grid of A and L
for(let L=5;L<=60;L++)for(let An=-40;An<=40;An++){const A=q(An,3),B=beta.mul(q(2));if(ML(A,B,L).cmp(q(L).mul(g(A,B)).add(absq(A)).add(B))>0){tailOk=false;console.log('ML tail bound fails',L,An)}}
// (ii) 2 Phi(c) + (L-c)(c+3) <= L^2/3 + 50 L + 324
for(let L=5;L<=1500;L++)for(let c=0;c<=L;c+=1){const lhs=Phi(c).mul(q(2)).add(q((L-c)*(c+3)));const rhs=q(L*L,3).add(q(50*L+324));if(lhs.cmp(rhs)>0){tailOk=false;console.log('tall tail bound fails',L,c);break}}
// (iii) coefficients at the endpoints a = 7/3, 17/3 (margin concave in a)
for(const a of [q(7,3),q(17,3)]){const W=a.mul(q(3)).add(b.mul(q(4)));const Ap=b.mul(q(4)).sub(a).sub(beta);const AQ=a.mul(q(3)).sub(b.mul(q(2))).sub(beta);const B=beta.mul(q(2));
 const coef=W.add(beta).sub(g(Ap,B).mul(q(2))).sub(g(AQ,B).mul(q(3))).sub(beta.div(q(3)));
 const cst=beta.mul(q(111)).sub(a.mul(q(11))).add(b.mul(q(18))).add(W).add(beta).sub(beta.mul(q(6)))
   .sub(absq(Ap).mul(q(2)).add(beta.mul(q(4))).add(absq(b.mul(q(4)).sub(a).add(beta))).mul(q(2)))
   .sub(absq(AQ).add(beta.mul(q(2))).mul(q(3))).sub(absq(a.mul(q(3)).sub(b.mul(q(2))).add(beta))).sub(beta.mul(q(50)));
 const at=coef.mul(q(LMAX+1)).add(cst).sub(beta.mul(q(324)).div(q(LMAX+1)));
 console.log(`tail a=${a.toNum().toFixed(4)}: coef ${coef.toNum().toFixed(4)}, const ${cst.toNum().toFixed(3)}, bound at L=${LMAX+1}: ${at.toNum().toFixed(2)}`);
 if(coef.cmp(Z)<=0||cst.cmp(Z)<=0||at.cmp(Z)<=0) tailOk=false;}
if(!tailOk) fails++;
console.log(`final inequality: L=5..${LMAX}, all (c,e,p,q); min margin ${worst[0].toNum().toFixed(4)} at (L,c,e,p,q)=(${worst.slice(1)})`);
if(fails===0&&okSmall) console.log('INDEPENDENT C1 CHECK PASSED'); else {console.log('INDEPENDENT C1 CHECK FAILED');process.exit(1)}
