// Independent replay of seventeen-c2.md (C2, both slices tall, budget 17).
// Exact BigInt rationals; heights by explicit recursive chain search over sets;
// M_L maximised over every member count b; all union-closed instances re-derived.
const gcd=(x,y)=>{x=x<0n?-x:x;y=y<0n?-y:y;while(y){[x,y]=[y,x%y]}return x};
class Q{constructor(n,d=1n){n=BigInt(n);d=BigInt(d);if(d<0n){n=-n;d=-d}const g=gcd(n,d)||1n;this.n=n/g;this.d=d/g}
 add(o){return new Q(this.n*o.d+o.n*this.d,this.d*o.d)} sub(o){return new Q(this.n*o.d-o.n*this.d,this.d*o.d)}
 mul(o){return new Q(this.n*o.n,this.d*o.d)} div(o){return new Q(this.n*o.d,this.d*o.n)}
 cmp(o){const x=this.n*o.d-o.n*this.d;return x<0n?-1:x>0n?1:0} num(){return Number(this.n)/Number(this.d)}}
const q=(n,d=1)=>new Q(n,d),Z=q(0),mx=(a,b)=>a.cmp(b)>=0?a:b;
const pc=x=>{let c=0;for(;x;x&=x-1)c++;return c};
const w=[q(1),q(3,2),q(3,2),q(1),q(1),q(1),q(0)],beta=q(1);
const Wt=w.reduce((a,b)=>a.add(b),Z);
const cT=T=>{let s=Z;for(let i=0;i<7;i++)if(T>>i&1)s=s.add(w[i]);return s.mul(q(2)).sub(Wt)};
const T0=7,Qm=56,R=57,FULL=127;
const sub3=[Qm,1|8|16,1|8|32,1|16|32];
function* instances(){
  for(let code=0;code<81;code++){const sc=[code%3,(code/3|0)%3,(code/9|0)%3,(code/27|0)%3];
    for(const rp of sub3){const M=new Set([T0,R]);for(const j of [3,4,5,6])M.add(T0|1<<j);
      [3,4,5,6].forEach((j,k)=>{for(let x=0;x<3;x++)if(x!==sc[k])M.add((T0&~(1<<x))|1<<j)});
      for(const r of sub3)if(r!==rp)M.add(r);
      if(M.size!==17)throw 'size';
      const P=[];for(let x=0;x<128;x++)if(pc(x)>=3&&!M.has(x))P.push(x);
      let uc=true;for(const x of P){for(const y of P)if(M.has(x|y)){uc=false;break}if(!uc)break}
      if(uc)yield {sc,rp,M,P};}}}
// longest chain of present (rank>=3) traces starting at S (S counted iff present) going up through supersets
function makeH(M){const memo=new Map();
  const up=x=>{if(memo.has(x))return memo.get(x);let best=0;for(let y=0;y<128;y++)if(y!==x&&(y&x)===x&&pc(y)>=3&&!M.has(y))best=Math.max(best,up(y));const v=best+1;memo.set(x,v);return v};
  const above=S=>{let best=0;for(let y=0;y<128;y++)if(y!==S&&(y&S)===S&&pc(y)>=3&&!M.has(y))best=Math.max(best,up(y));return best};
  const full=S=>(pc(S)>=3&&!M.has(S))?1+above(S):above(S);
  return {above,full}}
function ML(A,B,L){let best=null;for(let k=0;k<=L;k++)for(let b=1;b<=k+1;b++){const v=A.mul(q(b)).add(B.mul(q(b*(L-k)+k)).div(q(L)));if(!best||v.cmp(best)>0)best=v}return best}
const LMAX=+process.argv[2]||40;let ok=true,worst=null,n=0,tailw=null;
for(const ins of instances()){n++;const {M}=ins;const H=makeH(M);
  if(H.full(T0)!==3||H.full(R)!==3){ok=false;console.log('tall height mismatch')}
  const allowed=T=>[T0,R].every(Ts=>(T&Ts)===T||H.full(Ts|T)<=2);
  let base=beta.mul(q(128));for(const T of M)base=base.sub(cT(T).add(beta));

  // tail: M_L(A,B) <= L g(A,B) + |A| + B, so the sum is >= coef*L + const for every L
  { const B=beta.mul(q(2));const g=A=>{const k=A.add(B).div(B.mul(q(2)));if(k.cmp(Z)<=0)return Z;if(k.cmp(q(1))>=0)return A;return A.add(B).mul(A.add(B)).div(B.mul(q(4)))};
    const ab=x=>x.cmp(Z)<0?Z.sub(x):x;
    let coef=cT(FULL).add(beta),cst=base.add(cT(FULL)).sub(beta);
    for(let T=0;T<127;T++){const low=pc(T)<3;
      if(!allowed(T)){ if(low) cst=cst.sub(mx(Z,cT(T).add(beta))); continue }
      const opts=low?[[H.above(T)+1,Z],[H.above(T),Z.sub(cT(T).add(beta))]]:[[H.full(T),Z]];
      let gm=Z,rm=Z;for(const [hh,gain] of opts){const Hh=6-hh;let gg=Z,r;
        if(Hh<=0)r=Z.sub(gain);else if(Hh===1)r=mx(Z,beta.sub(cT(T))).sub(gain);
        else if(Hh===2){const A=Z.sub(cT(T)).sub(beta);gg=g(A);r=ab(A).add(B).sub(gain)}else r=Z.sub(gain);
        gm=mx(gm,gg);rm=mx(rm,r)}
      coef=coef.sub(gm);cst=cst.sub(rm)}
    if(coef.cmp(Z)<=0||cst.cmp(Z)<=0){ok=false;console.log('tail fails',coef.num(),cst.num())}
    if(!tailw||coef.cmp(tailw[0])<0||(coef.cmp(tailw[0])===0&&cst.cmp(tailw[1])<0))tailw=[coef,cst]; }
  for(let L=5;L<=LMAX;L++){let tot=base.add(cT(FULL).add(beta).mul(q(L+1))).sub(beta.mul(q(2)));
    for(let T=0;T<127;T++){const low=pc(T)<3;let opts;
      if(!allowed(T)){ if(low) tot=tot.sub(mx(Z,cT(T).add(beta))); continue }
      opts=low?[[H.above(T)+1,Z],[H.above(T),Z.sub(cT(T).add(beta))]]:[[H.full(T),Z]];
      let wc=null;for(const [hh,gain] of opts){const Hh=6-hh;let cost;
        if(Hh<=0)cost=Z;else if(Hh===1)cost=mx(Z,beta.sub(cT(T)));else if(Hh===2)cost=mx(Z,ML(Z.sub(cT(T)).sub(beta),beta.mul(q(2)),L));
        else{if(cT(T).cmp(beta)<0){ok=false;console.log('tall negative',T)}cost=Z}
        const v=cost.sub(gain);if(!wc||v.cmp(wc)>0)wc=v}
      tot=tot.sub(wc)}
    if(!worst||tot.cmp(worst[0])<0)worst=[tot,L];if(tot.cmp(Z)<=0){ok=false;console.log('FAIL',ins.sc,ins.rp,L)}}}
console.log(`instances ${n}; L=5..${LMAX}; min weighted sum ${worst[0].num().toFixed(4)} at L=${worst[1]}`);
console.log(`tail: weakest coefficient ${tailw[0].num()} with constant ${tailw[1].num()} (positive constant: holds for all L)`);
console.log(ok?'INDEPENDENT C2 CHECK PASSED':'INDEPENDENT C2 CHECK FAILED');process.exit(ok?0:1);
