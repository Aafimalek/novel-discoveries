/* tabucol.c -- TabuCol local search for k-colouring (Hertz & de Werra style).
   usage: tabucol GRAPH K MAXITER SEED [OUT]
   GRAPH: "p edge n m" then "e i j" lines (1-based).  Prints "conflicts c" progress;
   on success writes one colour (0..K-1) per line to OUT and exits 10, else exits 0. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static unsigned long long rs;
static unsigned rnd(void){ rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return (unsigned)(rs >> 11); }
int main(int argc, char **argv){
  if(argc < 5){ fprintf(stderr,"usage\n"); return 1; }
  FILE *f = fopen(argv[1],"r"); int K = atoi(argv[2]); long long maxit = atoll(argv[3]); rs = 88172645463325252ULL ^ (unsigned long long)atoll(argv[4])*2654435761ULL;
  int n=0,m=0; char line[256]; int *ei=0,*ej=0; int ec=0;
  while(fgets(line,sizeof line,f)){
    if(line[0]=='p'){ sscanf(line,"p edge %d %d",&n,&m); ei=malloc(sizeof(int)*m); ej=malloc(sizeof(int)*m);} 
    else if(line[0]=='e'){ int a,b; sscanf(line,"e %d %d",&a,&b); ei[ec]=a-1; ej[ec]=b-1; ec++; }
  }
  fclose(f); m=ec;
  int *deg=calloc(n,sizeof(int)); for(int e=0;e<m;e++){deg[ei[e]]++;deg[ej[e]]++;}
  int *off=malloc(sizeof(int)*(n+1)); off[0]=0; for(int v=0;v<n;v++) off[v+1]=off[v]+deg[v];
  int *adj=malloc(sizeof(int)*2*m); int *pos=calloc(n,sizeof(int));
  for(int e=0;e<m;e++){ adj[off[ei[e]]+pos[ei[e]]++]=ej[e]; adj[off[ej[e]]+pos[ej[e]]++]=ei[e]; }
  int *col=malloc(sizeof(int)*n); for(int v=0;v<n;v++) col[v]=rnd()%K;
  int *gam=calloc((size_t)n*K,sizeof(int)); /* gam[v*K+c] = #neighbours of v with colour c */
  for(int v=0;v<n;v++) for(int p=off[v];p<off[v+1];p++) gam[v*K+col[adj[p]]]++;
  long long *tabu=calloc((size_t)n*K,sizeof(long long));
  int conf=0; for(int e=0;e<m;e++) if(col[ei[e]]==col[ej[e]]) conf++;
  int best=conf; int *cand=malloc(sizeof(int)*2*n*K);
  for(long long it=0; it<maxit && conf>0; it++){
    int bd=1<<30, nc=0;
    for(int v=0;v<n;v++){ int cv=col[v]; if(gam[v*K+cv]==0) continue;
      for(int c=0;c<K;c++){ if(c==cv) continue; int d=gam[v*K+c]-gam[v*K+cv];
        int ist = tabu[(size_t)v*K+c] > it; if(ist && conf+d >= best) continue;
        if(d<bd){bd=d;nc=0;} if(d==bd){cand[2*nc]=v;cand[2*nc+1]=c;nc++;} } }
    if(nc==0) continue;
    int r=rnd()%nc; int v=cand[2*r], c=cand[2*r+1], cv=col[v];
    col[v]=c; conf+=bd;
    for(int p=off[v];p<off[v+1];p++){ int u=adj[p]; gam[u*K+cv]--; gam[u*K+c]++; }
    tabu[(size_t)v*K+cv] = it + 10 + (int)(0.6*conf) + rnd()%10;
    if(conf<best){ best=conf; }
    if((it & 0xFFFFF)==0) { fprintf(stderr,"it %lld conflicts %d best %d\n",it,conf,best); }
  }
  printf("conflicts %d best %d\n",conf,best);
  if(conf==0 && argc>5){ FILE *o=fopen(argv[5],"w"); for(int v=0;v<n;v++) fprintf(o,"%d\n",col[v]); fclose(o); return 10; }
  return conf==0 ? 10 : 0;
}
