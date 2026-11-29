const makePrefixes=()=>{
const C=(n,k)=>{if(n<k||k<0)return 0;let a=1n;for(let i=1;i<=k;i++)a=a*BigInt(n-i+1)/BigInt(i);const x=Number(a);if(!Number.isSafeInteger(x))throw Error("binomial overflow");return x;};
const F=(N,l,j)=>C(N+1,j+2)-C(N-l+1,j+2);
const R=(n,a,l,j)=>C(n+1,j+3)-C(n-a+1,j+3)-C(n-l+1,j+3)+C(n-a-l+1,j+3);
const Rw=(n,a,l,j)=>{
 const G=(m,r)=>(m-r)*(C(m+1,r+1)-C(m-a+1,r+1))-(r+1)*(C(m+1,r+2)-C(m-a+1,r+2));
 return G(n,j+2)-G(n-l,j+2);
};
function pairStart(n,L,a,c){
 const l=L-1,m=c-a-1;
 return R(n,a,l,0)+C(n-l+1,2)-C(n-a-l+1,2)+F(m,l,0)+Math.max(0,m-l+1);
}
function tripleStart(n,L,a,b,c,cup){
 const S=L-2,T=Math.max(0,L-3),N=n-1-a,d=b-a,e=c-b-1,NN=N-d+1;
 const trunc=(l,j)=>F(N,l,j)-Math.min(l,d-1)*C(NN,j+1)-F(NN,Math.max(0,l-d+1),j);
 const H=l=>C(N+1,3)-C(N-d+2,3)-C(N-l+1,3)+C(N-d-l+2,3);
 if(cup)return R(n,a,S,1)+Rw(n,a,T,1)+H(S)+a*H(T)+F(e,S,0)+a*F(e,T,0);
 return R(n,a,S,1)+R(n,a,T,2)+trunc(S,1)+trunc(T,2)+e*Math.min(S,d)+(e*(n-b-2)-C(e,2))*Math.min(T,d);
}
function sideTotal(n,L){
 const S=L-2,T=Math.max(0,L-3),l=L-1;
 return R(n,n,l,0)+C(n-l+1,2)+R(n,n,S,1)+R(n,n,T,2);
}
function crossStart(n,k,A,B,a,c){
 let out=0;
 for(let s=Math.max(2,k+2-B);s<=Math.min(k,A);s++){
  const M=Math.max(s,k+2-s);
  out+=C(n-M+2,2)-C(n-M+2-a,2)+Math.max(0,c-a-M+1);
 }
 return out;
}
function counts(n,k,A,B){
 const totals=[0,sideTotal(n,A),sideTotal(n,B),crossStart(n,k,A,B,n,n),6*C(n,4)];
 return totals.map((_,i)=>totals.slice(0,i+1).reduce((a,b)=>a+b,0));
}
function crossClosed(n,k,A,B,a,c){
 const lo=Math.max(2,k+2-B),hi=Math.min(k,A),h=Math.floor((k+2)/2);
 const binSum=(r,j,u,v)=>u>v?0:C(r-u+1,j+1)-C(r-v,j+1);
 const span=(u,v)=>binSum(n+2,2,u,v)-binSum(n+2-a,2,u,v)+binSum(c-a+1,1,u,v);
 return span(k+2-Math.min(hi,h),k+2-lo)+span(Math.max(lo,h+1),hi);
}
function packetStart(n,q){
 let v=0,start=0;
 for(let i=0;i<4;i++){v+=C(n-start,4-i)-C(n-q[i],4-i);start=q[i]+1;}
 return 6*v;
}
return {C,F,R,Rw,pairStart,tripleStart,sideTotal,crossStart,crossClosed,packetStart,counts};
};
const funcs=makePrefixes();
const {C,pairStart,tripleStart,sideTotal,crossStart,crossClosed,packetStart,counts}=funcs;
let pairs=0,triples=0,crossPairs=0,quartets=0;
function audit(n,k,A,B){
 for(const [L,cup] of [[A,false],[B,true]]){
  let p=0,t=0;
  for(let a=0;a<n;a++)for(let c=a+1;c<n;c++){
   if(pairStart(n,L,a,c)!==p)throw Error("pair prefix");
   p+=Math.min(L,c-a+1)-1+Number(c-a+1>=L);pairs++;
  }
  for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++){
   if(tripleStart(n,L,a,b,c,cup)!==t)throw Error("triple prefix");
   const D=Math.min(L,cup?c-b+2:b-a+2),E=cup?a:n-1-c;
   t+=Math.max(0,D-2)+Math.max(0,Math.min(D,L-1)-2)*E;triples++;
  }
  if(sideTotal(n,L)!==p+t)throw Error("side total");
 }
 let x=0;
 for(let a=0;a<n;a++)for(let c=a+1;c<n;c++){
  if(crossStart(n,k,A,B,a,c)!==x||crossClosed(n,k,A,B,a,c)!==x)throw Error("cross prefix");
  x+=Math.max(0,Math.min(k,A,c-a+1)-Math.max(2,k+2-Math.min(B,c-a+1))+1);crossPairs++;
 }
 if(crossClosed(n,k,A,B,n,n)!==x)throw Error("cross total");
}
for(let n=3;n<=11;n++)for(let a=2;a<=6;a++)for(let b=2;b<=6;b++)for(let k=2;k<=7;k++)audit(n,k,a,b);
audit(32,7,7,6);
for(let n=3;n<=32;n++){
 let q=0;
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)for(let d=c+1;d<n;d++){
  if(packetStart(n,[a,b,c,d])!==q)throw Error("packet prefix");q+=6;quartets++;
 }
}
const result={pairs,triples,crossPairs,quartets,target:counts(32,7,7,6)};

console.log(result);

const {F,R,Rw}=funcs;
let scalar=0;
for(let n=0;n<=45;n++)for(let l=0;l<=46;l++)for(let j=0;j<=4;j++){
 const sum=(count,f)=>Array.from({length:count},(_,i)=>f(i)).reduce((a,b)=>a+b,0);
 if(F(n,l,j)!==sum(n,i=>Math.min(l,i+1)*C(n-i-1,j)))throw Error("convolution");
 const a=Math.floor(n/2);
 if(R(n,a,l,j)!==sum(a,i=>F(n-1-i,l,j))||Rw(n,a,l,j)!==sum(a,i=>i*F(n-1-i,l,j)))throw Error("coordinate prefix");
 scalar++;
}
console.log(JSON.stringify({scalar}));
