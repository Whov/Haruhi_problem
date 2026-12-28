// lazy search with section types: j=1,2,3 pieces lost, X = pieces of deficit 2,1 then P-1 full ones
#include <bits/stdc++.h>
#include <omp.h>
#include <atomic>
using namespace std; typedef uint64_t u64; typedef int64_t i64; int n,m,P; u64 MASK,idp; i64 cn,q; int RL;
static inline u64 rotl(u64 r,int k){k%=m; if(!k) return r; return (r>>(4*k))|((r<<(4*(m-k)))&MASK);}
static inline u64 piece(u64 r,int d){u64 q=rotl(r,m-d-1); u64 q1=q&15,q2=(q>>4)&15; return (q>>8)|(q2<<(4*(m-2)))|(q1<<(4*(m-1)));}
static inline u64 canon(u64 r){int i=0; while((r>>(4*i))&15) i++; return rotl(r,i);}
static inline u64 H1(u64 x){x*=0x9E3779B97F4A7C15ull; return x^(x>>31);}
int NTY; const int GS=32; // types 0..NTY-2: lost t+1; NTY-1: X
static inline int tyof(int l){return l/GS;} static inline int gof(int l){return l%GS;} static inline bool isX(int l){return tyof(l)>=NTY-2;} static inline bool isY(int l){return tyof(l)==NTY-1;}
static inline int npc(int l){return isX(l)?P*gof(l)+P+(isY(l)?0:1):P*gof(l)+P-1-tyof(l);}
static inline int dfc(int l,int c){ if(isX(l)&&c>=P*gof(l)){int e=c-P*gof(l); if(isY(l))return e==0?3:0; return e==0?2:e==1?1:0;} return c%P==0?2:0; }
static inline i64 wt(int l){ return isY(l)?2*cn*gof(l)+3*cn-8*q:isX(l)?2*cn*gof(l)+3*cn-6*q:2*cn*(gof(l)+1)-2*q*(tyof(l)+1); }
struct Tab{ vector<u64> hk; vector<int> st; static const size_t M=(1<<17)-1; Tab():hk(M+1,~0ull){}
 bool ins(u64 k){ size_t h=H1(k)&M; while(hk[h]!=~0ull){ if(hk[h]==k) return false; h=(h+1)&M;} hk[h]=k; st.push_back(h); return true; }
 void pop(size_t to){ while(st.size()>to){ hk[st.back()]=~0ull; st.pop_back(); } } };
int NL; struct Node{int par,let,fail,lim,own; vector<int> ch; vector<char> dead,odead; int mu;}; vector<Node> A; vector<vector<int>> GO; vector<int> ord; vector<i64> G;
bool app(Tab&T,u64&r,int l){ bool ok=true; int np=npc(l); for(int c=0;c<np;c++){ ok&=T.ins(canon(r)); r=piece(r,dfc(l,c)); } return ok; }
void word(int u,vector<int>&w){ w.clear(); for(int x=u;x>0;x=A[x].par)w.push_back(A[x].let); reverse(w.begin(),w.end()); }
Tab T0;
int mk(int p,int l){ Node a; a.par=p;a.let=l;a.fail=0;a.ch.assign(NL,-1); a.mu=(p<0?0:A[p].mu+gof(l)+1); int id=A.size(); A.push_back(a); if(p>=0)A[p].ch[l]=id; vector<int> w; word(id,w); u64 r=idp; bool ok=true; for(int x:w) ok&=app(T0,r,x); if(!ok) A[id].own=-1; else { size_t b=T0.st.size(); u64 x=r; int c=0; vector<u64> rs; while(1){ if(c%P==0) rs.push_back(x); if(!T0.ins(canon(x)))break; x=piece(x,c%P==0?2:0);c++; } A[id].own=c; A[id].odead.assign(2*GS,0);
   for(int g=(int)rs.size()-1;g>=0;g--){ T0.pop(b+P*g); if(P*g>c) continue; u64 y=rs[g]; for(int s=0;s<2;s++){ y=rs[g]; bool k=true; int l=(NTY-2+s)*GS+g; size_t b2=T0.st.size(); for(int e=P*g;e<npc(l)&&k;e++){k=T0.ins(canon(y)); y=piece(y,dfc(l,e));} T0.pop(b2); A[id].odead[s*GS+g]=!k; } } }
 T0.pop(0); return id; }
void build(){ int N=A.size(); ord.resize(N); iota(ord.begin(),ord.end(),0); sort(ord.begin(),ord.end(),[](int a,int b){return A[a].mu<A[b].mu;}); GO.assign(N,vector<int>(NL,0));
 for(int u:ord){ auto&a=A[u]; if(u==0){a.lim=a.own; a.dead=a.odead; for(int t=0;t<NTY;t++){int b=0; for(int g=0;g<GS;g++){int l=t*GS+g; if(a.ch[l]>=0)b=a.ch[l]; GO[0][l]=b;}} continue;}
  if(a.par==0){ a.fail=gof(a.let)==0?0:GO[0][a.let-1]; } else a.fail=GO[A[a.par].fail][a.let];
  a.lim=min(a.own,A[a.fail].lim); a.dead=a.odead; for(int g=0;g<2*GS;g++)a.dead[g]|=A[a.fail].dead[g];
  for(int l=0;l<NL;l++) GO[u][l]=a.ch[l]>=0?a.ch[l]:GO[a.fail][l]; } }
template<class F> inline void letters(int u,F f){ int L=A[u].lim; for(int t=0;t<NTY-2;t++) for(int g=min(GS-1,(L-(P-1-t))/P);g>=0&&P*g+P-1-t<=L;g--) f(t*GS+g); for(int g=min(GS-1,(L-1)/P);g>=0;g--) if(L>=1){ if(!A[u].dead[g]) f((NTY-2)*GS+g); if(g>0&&!A[u].dead[GS+g]) f((NTY-1)*GS+g);} }
vector<vector<int>> Bst;
void value(int R,bool keep){ int N=A.size(); G.assign(N,0); vector<i64> G2(N); for(int u=0;u<N;u++)G[u]=2*cn*(A[u].lim/P); if(keep)Bst.assign(R+1,vector<int>(N,-1)); vector<vector<int>> LL(N); for(int u=0;u<N;u++) letters(u,[&](int l){LL[u].push_back(l);});
 for(int r=1;r<=R;r++){ 
  #pragma omp parallel for schedule(static) if(N>300)
  for(int u=0;u<N;u++){ i64 b=2*cn*(A[u].lim/P); int bl=-1; for(int l:LL[u]){ i64 x=wt(l)+G[GO[u][l]]; if(x>b){b=x;bl=l;} } G2[u]=b; if(keep)Bst[r][u]=bl; } swap(G,G2); } }
vector<atomic<char>>*need;
struct Job{vector<int> w; int u; i64 a,Gu; int d;};
struct Dfs:Tab{ long nodes=0,pieces=0,lim=1L<<60; int maxd=0,SD=1<<30; vector<int> path,loc; vector<Job> jobs; long cty[8]={0};
 struct Sv{int n,l,v;i64 b;};
 bool rec(int u,u64 r,i64 a,i64 Gu,int d){ if(d==SD){jobs.push_back({path,u,a,Gu,d});return true;} nodes++; if(nodes>lim)return false; maxd=max(maxd,d);
  int L=A[u].lim; Sv sv[400]; int ns=0; letters(u,[&](int l){ i64 b=a+wt(l); if(b+G[0]<=Gu){ return; } int v=GO[u][l]; if(b+G[v]<=Gu){ while(v){int f=A[v].fail; if(b+G[f]<=Gu)v=f; else break;} if(!(*need)[v].exchange(1))loc.push_back(v); return;} sv[ns++]={npc(l),l,v,b}; });
  bool endok=a+2*cn*(L/P)<=Gu; if(!ns&&endok)return true; int W=0; for(int i=0;i<ns;i++) W=max(W,isX(sv[i].l)?P*gof(sv[i].l):sv[i].n); if(!endok)W=L;
  size_t base=st.size(); static thread_local vector<array<pair<u64,size_t>,200>> E(5000); auto&en=E[d]; int c=0; u64 x=r; en[0]={x,base}; while(c<W){ if(!ins(canon(x)))break; x=piece(x,c%P==0?2:0); c++; en[c]={x,st.size()}; } pieces+=c;
  if(!endok&&a+2*cn*(c/P)>Gu){ pop(base); return false; }
  sort(sv,sv+ns,[](const Sv&p,const Sv&q){int a=isX(p.l)?P*gof(p.l):p.n,b=isX(q.l)?P*gof(q.l):q.n; return a>b;}); bool ok=true;
  for(int i=0;i<ns&&ok;i++){ int l=sv[i].l; int s=isX(l)?P*gof(l):sv[i].n; if(s>c)continue; pop(en[s].second); u64 y=en[s].first; if(isX(l)){ bool k=true; for(int e=s;e<npc(l)&&k;e++){k=ins(canon(y)); y=piece(y,dfc(l,e));} if(!k)continue; } cty[tyof(l)]++; path.push_back(l); ok=rec(sv[i].v,y,sv[i].b,Gu,d+1); path.pop_back(); }
  pop(base); return ok; } };
struct BB:Tab{ long nodes=0,lim; i64 cur; struct Sv{int n,l,v;i64 b;};
 bool rec(int u,u64 r,i64 a,int d){ nodes++; if(nodes>lim)return false; int L=A[u].lim; Sv sv[400]; int ns=0; letters(u,[&](int l){ i64 b=a+wt(l); int v=GO[u][l]; if(b+min(G[0],G[v])<=cur)return; sv[ns++]={npc(l),l,v,b}; });
  bool endok=a+2*cn*(L/P)<=cur; if(!ns&&endok)return true; int W=0; for(int i=0;i<ns;i++) W=max(W,isX(sv[i].l)?P*gof(sv[i].l):sv[i].n); if(!endok)W=L;
  size_t base=st.size(); static thread_local vector<array<pair<u64,size_t>,200>> E(5000); auto&en=E[d]; int c=0; u64 x=r; en[0]={x,base}; while(c<W){ if(!ins(canon(x)))break; x=piece(x,c%P==0?2:0); c++; en[c]={x,st.size()}; }
  cur=max(cur,a+2*cn*(c/P));
  sort(sv,sv+ns,[](const Sv&p,const Sv&q){return p.b+G[p.v]>q.b+G[q.v];}); 
  sort(sv,sv+ns,[](const Sv&p,const Sv&q){int a=isX(p.l)?P*gof(p.l):p.n,b=isX(q.l)?P*gof(q.l):q.n; return a>b;}); bool ok=true;
  for(int i=0;i<ns&&ok;i++){ int l=sv[i].l; if(sv[i].b+min(G[0],G[sv[i].v])<=cur)continue; int s=isX(l)?P*gof(l):sv[i].n; if(s>c)continue; pop(en[s].second); u64 y=en[s].first; if(isX(l)){ bool k=true; for(int e=s;e<npc(l)&&k;e++){k=ins(canon(y)); y=piece(y,dfc(l,e));} if(!k)continue; } ok=rec(sv[i].v,y,sv[i].b,d+1); }
  pop(base); return ok; } };
u64 SAMP=1;
int main(int ac,char**av){ n=atoi(av[1]); if(getenv("SAMP"))SAMP=atoi(getenv("SAMP")); m=n-1;P=n-3;MASK=(1ull<<(4*m))-1; for(int i=0;i<m;i++) idp|=(u64)i<<(4*i); NTY=atoi(av[2])+2; NL=NTY*GS; i64 c0=atoll(av[3]), ct=atoll(av[4]); q=atoll(av[5]); int R=atoi(av[6]); int Nmax=atoi(av[7]); long tl=atol(av[8]); double lower=ac>9?atof(av[9]):0;
 cn=c0; mk(-1,0); if(getenv("WF")){ ifstream f(getenv("WF")); string l; while(getline(f,l)){ istringstream z(l); vector<int> w; int x; while(z>>x)w.push_back(x); if(w.size()<2)continue; w.pop_back(); int u=0; for(int c:w){ c/=P; if(A[u].ch[c]<0){ mk(u,c); if(A.back().own<0){A[u].ch[c]=-1;A.pop_back();break;} } u=A[u].ch[c]; } } } build(); Nmax+=A.size(); double t0=omp_get_wtime(); int it=0; 
 for(;it<100000&&(int)A.size()<Nmax;it++){ value(R,true); int N0=A.size(); vector<pair<vector<int>,int>> add; set<int> starts={0}; // best paths from the root and from recent nodes
   for(int z=max(1,N0-6);z<N0;z++)starts.insert(z);
   vector<vector<int>> nw; for(int s:starts){ vector<int> w; word(s,w); int u=s; for(int r=R;r>0;r--){int l=Bst[r][u]; if(l<0)break; w.push_back(l); u=GO[u][l];} // first collision
     u64 r=idp; unordered_map<u64,pair<int,int>> seen; bool hit=false; for(size_t i=0;i<w.size()&&!hit;i++){ int np=npc(w[i]); for(int c=0;c<np;c++){ u64 k=canon(r); auto f=seen.find(k); if(f!=seen.end()){ auto [i1,c1]=f->second; hit=true; vector<int> v; if((int)i1<(int)i){ int l1=w[i1]; int g1=gof(l1)-min(gof(l1),c1/P); l1=tyof(l1)*GS+g1; v.push_back(l1); for(size_t j=i1+1;j<i;j++)v.push_back(w[j]); nw.push_back(v);} break; } seen[k]={(int)i,c}; r=piece(r,dfc(w[i],c)); } } }
   int added=0; for(auto&v:nw){ int u=0; for(int l:v){ if(A[u].ch[l]<0){ mk(u,l); added++; if(A.back().own<0){ // colliding word: give up on it
          A[u].ch[l]=-1; A.pop_back(); added--; break; } } u=A[u].ch[l]; } }
   build(); if(!added){ if(getenv("VB"))fprintf(stderr,"nothing to add: it=%d N=%zu G0=%.3f\n",it,A.size(),G[0]/(2.0*cn)); break;} }
 cn=ct; value(R,false); int N=A.size(); if(lower>0) G[0]=(i64)(lower*2*q);
 fprintf(stderr,"it=%d N=%d t=%.1f G0=%.3f losses b=%.3f\n",it,N,omp_get_wtime()-t0,G[0]/(2.0*q),(G[0]+2*cn)/(double)q);
 if(getenv("BB")){ long bl=atol(getenv("BB")); int passes=getenv("PASS")?atoi(getenv("PASS")):2; for(int p=0;p<passes;p++){ double t1=omp_get_wtime(); long bn=0; int un=0;
   vector<int> od(ord.rbegin(),ord.rend()); if(p&1) reverse(od.begin(),od.end());
   #pragma omp parallel for schedule(dynamic,1) reduction(+:bn,un)
   for(int i=0;i<N;i++){ int u=od[i]; if(u==0&&lower>0)continue; BB B; vector<int> w; word(u,w); u64 r=idp; for(int l:w)app(B,r,l); i64 step=q/8; i64 lo=-1; while(step>=q/64&&G[u]>0){ i64 t=G[u]-step; if(t<=lo||t<0){step/=2;continue;} B.cur=t; B.nodes=0; B.lim=bl; bool ok=B.rec(u,r,0,0); bn+=B.nodes; if(ok&&B.cur==t){G[u]=t; step*=2;} else { if(B.cur>t)lo=max(lo,B.cur-1); if(!ok)un++; step/=2; } } }
   for(int u:ord)if(u)G[u]=min(G[u],G[A[u].fail]);
   fprintf(stderr,"BB pass %d nodes %ld unfinished %d G0=%.3f t=%.1f\n",p,bn,un,G[0]/(2.0*q),omp_get_wtime()-t1); } }
 vector<atomic<char>> nd(N); for(auto&x:nd)x=0; nd[0]=1; need=&nd; vector<int> todo={0}; long tot=0,fail=0,pcs=0,done=0,njobs=0; long cty[8]={0}; int md=0; int SD=getenv("SD")?atoi(getenv("SD")):24; t0=omp_get_wtime(); atomic<bool> stop(false);
 while(!todo.empty()&&!stop){ vector<int> nx; vector<Job> all;
  #pragma omp parallel
  { Dfs D; D.SD=SD; auto hist=[&](int u){vector<int> w; word(u,w); u64 r=idp; for(int l:w)app(D,r,l); return r;}; long f=0;
   #pragma omp for schedule(dynamic,1)
   for(size_t i=0;i<todo.size();i++){ int u=todo[i]; u64 r=hist(u); size_t b=D.jobs.size(); D.path.clear(); if(!D.rec(u,r,0,G[u],0))f++; for(size_t z=b;z<D.jobs.size();z++)D.jobs[z].w.insert(D.jobs[z].w.begin(),u); D.pop(0);} 
   #pragma omp critical
   all.insert(all.end(),D.jobs.begin(),D.jobs.end());
   D.SD=1<<30;
   #pragma omp barrier
   #pragma omp for schedule(dynamic,1)
   for(size_t i=0;i<all.size();i++){ if(stop)continue; if(H1(i*7919+13)%SAMP)continue; auto&J=all[i]; u64 r=hist(J.w[0]); for(size_t j=1;j<J.w.size();j++)app(D,r,J.w[j]); D.lim=D.nodes+tl; if(!D.rec(J.u,r,J.a,J.Gu,J.d))f++; D.pop(0); if(omp_get_wtime()-t0>atof(getenv("TM")?getenv("TM"):"60"))stop=true; }
   #pragma omp critical
   { nx.insert(nx.end(),D.loc.begin(),D.loc.end()); tot+=D.nodes; pcs+=D.pieces; fail+=f; md=max(md,D.maxd); for(int i=0;i<8;i++)cty[i]+=D.cty[i]; } }
  njobs+=all.size(); done+=todo.size(); todo.swap(nx); }
 printf("est pieces %.3g ",(double)pcs*SAMP); printf("%s c=%ld/%ld N=%d needed=%ld total=%ld pieces=%ld jobs=%ld fail=%ld maxd=%d types",stop?"TIMEOUT":"ok",(long)cn,(long)q,N,done,tot,pcs,njobs,fail,md); for(int i=0;i<NTY;i++)printf(" %ld",cty[i]); printf(" t=%.1f\n",omp_get_wtime()-t0);
 if(getenv("CTX")&&!stop){ ofstream o(getenv("CTX")); for(int u=0;u<N;u++)if(nd[u]){ vector<int> w; word(u,w); o<<G[u]; for(int l:w)o<<" "<<l; o<<"\n"; } }
}
