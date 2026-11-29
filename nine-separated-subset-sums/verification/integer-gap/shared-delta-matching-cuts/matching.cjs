function matchingCuts(adjacency, occupied, fixed, atomVariable) {
  const n=adjacency.length, all=(1n<<BigInt(n))-1n;
  const bit=i=>1n<<BigInt(i), lowest=m=>m&-m;
  const index=x=>x.toString(2).length-1;
  function* vertices(mask) {
    while(mask){const v=lowest(mask);yield index(v);mask^=v;}
  }
  const size=m=>[...vertices(m)].length;
  function neighbors(mask) {
    let out=0n;for(const v of vertices(mask))out|=adjacency[v];return out&all;
  }
  function components(mask) {
    const out=[];
    while(mask){
      let c=lowest(mask),next=c;
      while(next){next=neighbors(next)&mask&~c;c|=next;}
      out.push(c);mask&=~c;
    }
    return out;
  }
  const memo=new Map([[0n,0]]);
  function matchingNumber(mask) {
    if(memo.has(mask))return memo.get(mask);
    const cc=components(mask);
    let result=0;
    if(cc.length>1)result=cc.reduce((s,c)=>s+matchingNumber(c),0);
    else{
      let u=0,min=n+1;
      for(const v of vertices(mask)){
        const d=size(adjacency[v]&mask);if(d<min){u=v;min=d;}
      }
      const rest=mask^bit(u),max=Math.floor(size(mask)/2);
      result=matchingNumber(rest);
      if(result<max)for(const v of vertices(adjacency[u]&rest)){
        result=Math.max(result,1+matchingNumber(rest^bit(v)));
        if(result===max)break;
      }
    }
    memo.set(mask,result);
    return result;
  }
  if((fixed&occupied)!==fixed)throw Error("fixed slot absent");
  let T=0n,odd=components(occupied).filter(c=>size(c)%2===1);
  if(!odd.length){
    const nu=matchingNumber(occupied);
    if(2*nu===size(occupied))return null;
    let D=0n;
    for(const i of vertices(occupied))
      if(matchingNumber(occupied^bit(i))===nu)D|=bit(i);
    T=neighbors(D)&occupied&~D;
    odd=components(occupied&~T).filter(c=>size(c)%2===1);
    if(odd.length<=size(T))throw Error("did not find a valid barrier");
  }
  const U=odd.reduce((s,c)=>s|c,0n),V=neighbors(U)&~U;
  const left=[...vertices(U&~fixed)],right=[...vertices(V&~fixed)];
  const rhs=left.length+size(V&fixed);
  const q=odd.length;
  const gap=q-size(V&occupied);
  if(gap<=0)throw Error("cut does not separate");
  return {atomVariable,atomCoefficient:q,left,right,rhs,gap,
          odd:odd.map(c=>[...vertices(c)]),barrier:[...vertices(T)]};
}
function compatibilityGraph(boxes, twiceDelta) {
  const out=Array(boxes.length).fill(0n);
  for(let i=0;i<boxes.length;i++)for(let j=i+1;j<boxes.length;j++){
    const [a,b]=boxes[i],[c,d]=boxes[j];
    const compatible=[[a-d,b-c],[c-b,d-a],[a+c,b+d]]
      .some(([lo,hi])=>2*lo<=twiceDelta&&twiceDelta<=2*hi);
    if(compatible){out[i]|=1n<<BigInt(j);out[j]|=1n<<BigInt(i);}
  }
  return out;
}
const control=matchingCuts([14n,1n,1n,1n],15n,0n,0);
if(control.gap!==2||control.atomCoefficient!==3||control.rhs!==3||
   control.left.join(",")!=="1,2,3"||control.right.join(",")!=="0")throw Error("star control");

