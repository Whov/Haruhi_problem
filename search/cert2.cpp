// incremental search (raise-only potentials, online automaton). usage: inc n cn q out [in]
#include <bits/stdc++.h>
#include <omp.h>
using namespace std; typedef uint64_t u64; typedef int64_t i64; typedef int32_t i32; typedef uint32_t u32; typedef uint8_t u8; typedef uint16_t u16;
int n,m,P; u64 MASK;
static inline u64 rotl(u64 r,int k){k%=m; if(!k) return r; return (r>>(4*k))|((r<<(4*(m-k)))&MASK);}
static inline u64 piece(u64 r,int d){u64 q=rotl(r,m-d-1); u64 q1=q&15,q2=(q>>4)&15; return (q>>8)|(q2<<(4*(m-2)))|(q1<<(4*(m-1)));}
static inline u64 canon(u64 r){int i=0; while((r>>(4*i))&15) i++; return rotl(r,i);}
static inline u64 H1(u64 x){x*=0x9E3779B97F4A7C15ull; return x^(x>>31);}
struct Node{ i32 par,fail,fch,fnx,fpv; i32 len; u64 mask; u16 own,lim; u8 g,pol; u8 inq,pad; };
const int KT=12, KD=12; struct Tg{i32 t[KT],d[KD];}; vector<Tg> TG; bool rootdirty=false; vector<i32> tdirty; // targets for g=gtop..gtop-KT+1
vector<i32> Hh; // 48 bytes
vector<Node> A; vector<i32> tab; u64 tms; size_t N=0;
int RL; i64 cn,q; int rootb[128]; i64 Hmax=0; int GM;
static inline int child(int p,int g){ if(!(A[p].mask>>g&1)) return -1; u64 i=H1(((u64)p<<7)|g)&tms; while(1){int v=tab[i]; if(A[v].par==p&&A[v].g==g) return v; i=(i+1)&tms;} }
static inline int go(int v,int g){ while(v){ if(A[v].mask>>g&1) return child(v,g); v=A[v].fail; } return rootb[g]; }
void tput(int v){ if(N*10>tab.size()*6){ size_t s=tab.size()*2; tab.assign(s,-1); tms=s-1; for(size_t i=1;i<N;i++) if((int)i!=v){u64 j=H1(((u64)A[i].par<<7)|A[i].g)&tms; while(tab[j]>=0)j=(j+1)&tms; tab[j]=i;} } u64 j=H1(((u64)A[v].par<<7)|A[v].g)&tms; while(tab[j]>=0)j=(j+1)&tms; tab[j]=v; }
static inline i32 T(int u){return cn*((A[u].lim+P-1)/P);} static inline i64 wt(int g){return g<32?cn*(g+1)-q:cn*(g-31)-2*q;} static inline int PL(int g){return g<32?P*g+P-1:P*(g-32)+P-2;}
static inline int gtop(int lim){return (lim+1)/P-1;} static inline int gtop2(int lim){return (lim+2)/P-1;}
void unlinkf(int v){int f=A[v].fail; if(A[v].fpv>=0)A[A[v].fpv].fnx=A[v].fnx; else A[f].fch=A[v].fnx; if(A[v].fnx>=0)A[A[v].fnx].fpv=A[v].fpv;}
void linkf(int v,int f){A[v].fail=f;A[v].fnx=A[f].fch;A[v].fpv=-1; if(A[f].fch>=0)A[A[f].fch].fpv=v; A[f].fch=v;}
vector<i32> stk; long travN=0;
void lower(int u,int l){ // lim[u]=min(..,l) propagate
 size_t b=stk.size(); if(A[u].lim<=l) return; A[u].lim=l; tdirty.push_back(u); stk.push_back(u); while(stk.size()>b){int x=stk.back();stk.pop_back(); travN++; for(int c=A[x].fch;c>=0;c=A[c].fnx) if(A[c].lim>l){tdirty.push_back(c);A[c].lim=l;stk.push_back(c);} } }
static inline void settg(int u,int g,int v){if(g<32){int i=gtop(A[u].lim)-g; if(i>=0&&i<KT) TG[u].t[i]=v;}else{int i=gtop2(A[u].lim)-(g-32); if(i>=0&&i<KD) TG[u].d[i]=v;}}
int newnode(int p,int g){ int v=N; if(A.size()<=N){ size_t ns=max<size_t>(1024,A.size()*3/2); A.resize(ns); TG.resize(ns); Hh.resize(ns); } N++; Node&a=A[v]; a={p,0,-1,-1,-1,A[p].len+g%32+1,0,65535,0,(u8)g,255,0,0};
 int x; if(p==0) x=g%32>0?rootb[g-1]:0; else x=go(A[p].fail,g); linkf(v,x); 
 if(p==0){ rootdirty=true; // move fail children of x whose last letter >= g
   for(int g2=g;g2<(g<32?32:64);g2++) if(rootb[g2]==x) rootb[g2]=v; else break;
   for(int w=A[x].fch;w>=0;){int nw=A[w].fnx; if(w!=v&&A[w].g>=g&&(A[w].g<32)==(g<32)){unlinkf(w);linkf(w,v);} w=nw;}
 } else { size_t b=stk.size(); for(int c=A[p].fch;c>=0;c=A[c].fnx)stk.push_back(c); while(stk.size()>b){int u=stk.back();stk.pop_back(); travN++; int w=child(u,g); if(w>=0){ unlinkf(w);linkf(w,v);} else {settg(u,g,v); for(int c=A[u].fch;c>=0;c=A[c].fnx)stk.push_back(c);} } settg(p,g,v); }
 A[p].mask|=1ull<<g; tput(v); A[v].lim=A[x].lim; tdirty.push_back(v); return v; }
void filltg(int u){int gt=gtop(A[u].lim); for(int i=0;i<KT;i++) TG[u].t[i]=gt-i>=0?go(u,gt-i):0; gt=gtop2(A[u].lim); for(int i=0;i<KD;i++) TG[u].d[i]=gt-i>=0?go(u,32+gt-i):0;}
void filllist(vector<i32>*l){ // in order of length; use the targets of the failure state
 vector<i32> o; size_t M=l?l->size():N; int ml=0; for(size_t i=0;i<M;i++) ml=max(ml,A[l?(*l)[i]:i].len); vector<i32> c(ml+2,0); o.resize(M); for(size_t i=0;i<M;i++)c[A[l?(*l)[i]:i].len+1]++; for(int i=1;i<=ml+1;i++)c[i]+=c[i-1]; for(size_t i=0;i<M;i++){int u=l?(*l)[i]:i; o[c[A[u].len]++]=u;}
 for(size_t i=0;i<M;i++){int u=o[i]; if(!u){filltg(0);continue;} int f=A[u].fail; int gt=gtop(A[u].lim),gf=gtop(A[f].lim); for(int j=0;j<KT;j++){int g=gt-j; if(g<0){TG[u].t[j]=0;continue;} if(A[u].mask>>g&1) TG[u].t[j]=child(u,g); else {int jf=gf-g; TG[u].t[j]=(jf>=0&&jf<KT)?TG[f].t[jf]:go(f,g);} } gt=gtop2(A[u].lim),gf=gtop2(A[f].lim); for(int j=0;j<KD;j++){int g=gt-j; if(g<0){TG[u].d[j]=0;continue;} if(A[u].mask>>(g+32)&1) TG[u].d[j]=child(u,g+32); else {int jf=gf-g; TG[u].d[j]=(jf>=0&&jf<KD)?TG[f].d[jf]:go(f,g+32);} } } }
static inline int tgt(int u,int g){if(g>=32){int i=gtop2(A[u].lim)-(g-32); return i<KD?TG[u].d[i]:go(u,g);} int i=gtop(A[u].lim)-g; return i<KT?TG[u].t[i]:go(u,g);}
u64 idp; long cntw=0; vector<i32> nx; vector<u8> polo; vector<char> frz,color;
bool addword(const vector<int>&w,int k){ int u=0; for(int g:w){int x=child(u,g); if(x<0)x=newnode(u,g); u=x;} if(A[u].own>k){A[u].own=k; lower(u,k); cntw++; return true;} return false; }
// The certificate as words with stretches (see GapCert.lean). Output, one block per word:
// W i st len / letters / V / s / lim / own witness i1 j1 j2 / pieces: m fi fj via nt (g ti tj)*
static u64 walkP(u64 r,int d){return piece(r,d);}
void emitcert(const char*fn){
 vector<vector<i32>> ch(N); for(size_t i=1;i<N;i++) ch[A[i].par].push_back(i);
 vector<char> dead(N,0); vector<i32> ord; ord.push_back(0); vector<int> dep(N,0); long nd=0;
 for(size_t i=0;i<ord.size();i++){int u=ord[i]; vector<i32> c2; for(int c:ch[u]){ if(PL(A[c].g)>A[u].lim){nd++;continue;} c2.push_back(c); dep[c]=dep[u]+1; ord.push_back(c);} ch[u]=c2; }
 for(size_t u=0;u<N;u++) dead[u]=1; for(int u:ord) dead[u]=0;
 fprintf(stderr,"disallowed children %ld, alive %zu of %zu\n",nd,ord.size(),N);
 vector<int> sz(N,1); for(size_t i=ord.size()-1;i>0;i--) sz[A[ord[i]].par]+=sz[ord[i]];
 vector<i32> mc(N,-1);
 for(int u:ord) if(u){ int f=A[u].fail; int b=-1; if(f&&mc[f]>=0){ for(int c:ch[u]) if(A[c].g==A[mc[f]].g) b=c; } if(b<0) for(int c:ch[u]) if(b<0||sz[c]>sz[b]) b=c; mc[u]=b; }
 // words
 struct Wd{int top,end,st,len;}; vector<Wd> W; vector<i32> ci(N,-1),single(N,-1);
 for(int u:ord) if(u&&A[u].own<65535&&!ch[u].empty()){ single[u]=W.size(); W.push_back({u,u,dep[u],dep[u]}); }
 long badleaf=0;
 for(int u:ord) if(u&&(A[u].par==0||mc[A[u].par]!=u)){ int e=u; while(mc[e]>=0) e=mc[e]; int id=W.size(); W.push_back({u,e,dep[u],dep[e]}); for(int x=u;;x=mc[x]){ci[x]=id; if(x==e)break;} if(A[e].own==65535)badleaf++; }
 i64 V0=2*cn, bnn=2*((i64)Hh[0]+cn); auto V=[&](int u){return u?bnn-2*(i64)Hh[u]:V0;}; auto w2=[&](int g){return 2*wt(g);}; auto lets=[&](int lim){vector<int> r; for(int g=gtop(lim);g>=0;g--)r.push_back(g); for(int g=gtop2(lim);g>=0;g--)r.push_back(g+32); return r;};
 vector<i64> S(N,0); vector<char> viaS(N,0);
 vector<i32> o2; for(int u:ord) if(u) o2.push_back(u); stable_sort(o2.begin(),o2.end(),[&](int a,int b){return A[a].len<A[b].len;});
 auto cap=[&](int u){return bnn-2*cn*(A[u].lim/P);};
 long nvia=0,nexp=0,bad=0;
 for(int u:o2){ int f=A[u].fail; i64 best=-1; int c=mc[u]>=0?A[mc[u]].g:-1;
   if(f&&A[u].lim<=A[f].lim){ i64 s1=S[f]; int cf=mc[f]>=0?A[mc[f]].g:-1; if(cf>=0&&cf!=c&&PL(cf)<=A[u].lim){ i64 y=V(mc[f])-w2(cf); s1=min(s1,y);} if(s1<=cap(u)&&s1>=V(u)) best=s1; }
   if(best>=0){S[u]=best;viaS[u]=1;nvia++;} else { nexp++; i64 s=cap(u); for(int g:lets(A[u].lim)) if(g!=c){ int t=go(u,g); s=min(s,V(t)-w2(g)); } S[u]=s; if(s<V(u)){bad++; if(bad<10)fprintf(stderr,"bad u=%d V=%ld s=%ld lim=%d\n",u,(long)V(u),(long)s,A[u].lim);} } if(single[u]>=0&&PL(c)<=A[u].lim) S[u]=min(S[u],V(mc[u])-w2(c)); }
 FILE*F=fopen(fn,"w"); fprintf(F,"%d %ld %ld %ld %d %zu\n",n,(long)cn,(long)bnn,(long)q,RL,W.size());
 auto stt=[&](int x,int&i,int&j){ if(!x){i=0;j=0;} else {i=ci[x];j=dep[x];} };
 { vector<array<int,3>> l; for(int g:lets(RL)){ if(V0+w2(g)<=V0) continue; int t=go(0,g); int i,j; stt(t,i,j); if(V0+w2(g)>V(t)) fprintf(stderr,"root edge bad %d\n",g); l.push_back({g,i,j}); } fprintf(F,"%zu",l.size()); for(auto&x:l)fprintf(F," %d %d %d",x[0],x[1],x[2]); fprintf(F,"\n"); }
 long np=0,nt=0,stepbad=0,sumlen=0,nstates=0,nstretch=0;
 for(size_t i=0;i<W.size();i++){ auto&w=W[i]; vector<int> path; for(int x=w.end;x;x=A[x].par) path.push_back(x); reverse(path.begin(),path.end()); // path[j-1] = state j
   fprintf(F,"%d %d\n",w.st,w.len); for(int x:path)fprintf(F,"%d ",A[x].g); fprintf(F,"\n"); sumlen+=w.len;
   for(int j=w.st;j<=w.len;j++)fprintf(F,"%ld ",(long)V(path[j-1])); fprintf(F,"\n");
   for(int j=w.st;j<=w.len;j++)fprintf(F,"%ld ",(long)S[path[j-1]]); fprintf(F,"\n");
   for(int j=w.st;j<=w.len;j++)fprintf(F,"%d ",A[path[j-1]].lim); fprintf(F,"\n");
   for(int j=w.st;j<w.len;j++){ if(V(path[j-1])+w2(A[path[j]].g)>V(path[j])) stepbad++; } nstates+=w.len-w.st+1;
   { // witness
     int L=A[w.end].lim; u64 r=idp; for(int x:path){int cc=PL(A[x].g); for(int c=1;c<=cc;c++) r=walkP(r,(c-1)%P==0?2:0);} for(int c=1;c<=L;c++) r=walkP(r,(c-1)%P==0?2:0);
     // blocks of the piece: advance by j: rotate first k-1 letters
     auto blk=[&](u64 e,int j){ return e; }; (void)blk; fprintf(F,"%d %llx\n",L,(unsigned long long)r); }
   string out; int cnt=0; for(int j=w.st;j<=w.len;){ int u=path[j-1]; int fi,fj; bool sg=(int)i==single[u]; bool dup=!sg&&single[u]>=0; if(dup){fi=single[u];fj=dep[u];} else stt(A[u].fail,fi,fj);
     int m=0; // extend
     int x=u,f=A[u].fail; if(!dup&&f&&!sg){ while(j+m<w.len){ int c=mc[x]; if(!(mc[f]>=0&&A[mc[f]].g==A[c].g&&S[x]==S[f]&&A[x].lim==A[f].lim&&A[c].fail==mc[f]&&single[c]<0)) break; x=c;f=mc[f];m++; } }
     // last state x with f
     int cx=(int)i==single[x]?-1:(mc[x]>=0&&j+m<w.len?A[mc[x]].g:-1); bool via; int cf=-1; vector<array<int,3>> l;
     if(dup){ via=true; cf=-1; } // same word, no next letter; must cover all by via except nothing
     else { via=f&&S[x]<=S[f]&&A[x].lim<=A[f].lim; cf=f&&mc[f]>=0?A[mc[f]].g:-1; }
     for(int g:lets(A[x].lim)){ if(g==cx) continue; if(S[x]+w2(g)<=V0) continue; if(via&&g!=cf) continue; int t=go(x,g); if(S[x]+w2(g)>V(t)){fprintf(stderr,"edge bad word %zu j %d g %d\n",i,j+m,g);} int ti,tj; stt(t,ti,tj); l.push_back({g,ti,tj}); }
     char bf[100]; sprintf(bf," %d %d %d %d %zu",m,fi,fj,(int)via,l.size()); out+=bf; for(auto&y:l){sprintf(bf," %d %d %d",y[0],y[1],y[2]);out+=bf;} nt+=l.size(); np++; cnt++; nstretch+=m; j+=m+1; }
   fprintf(F,"%d%s\n",cnt,out.c_str()); }
 fclose(F); fprintf(stderr,"words %zu states %ld sumlen %ld via %ld explicit %ld bad %ld badleaf %ld stepbad %ld | stretches %ld repeated states %ld targets %ld\n",W.size(),nstates,sumlen,nvia,nexp,bad,badleaf,stepbad,np,nstretch,nt);
}
int main(int a,char**b){ n=atoi(b[1]);m=n-1;P=n-3;MASK=(1ull<<(4*m))-1; cn=atoll(b[2]);q=atoll(b[3]); const char*out=b[4]; const char*in=a>5?b[5]:0; double tmax=getenv("TMAX")?atof(getenv("TMAX")):1e9; double pr=getenv("PR")?atof(getenv("PR")):10; int INMAX=getenv("INMAX")?atoi(getenv("INMAX")):40; double CF=getenv("CF")?atof(getenv("CF")):0.01;
 auto T0=chrono::steady_clock::now(); auto now=[&]{return chrono::duration<double>(chrono::steady_clock::now()-T0).count();};
 for(int i=0;i<m;i++) idp|=(u64)i<<(4*i);
 {unordered_set<u64>s; u64 r=idp;int t=0; while(1){u64 k=canon(r); if(s.count(k))break; s.insert(k);t++; r=piece(r,(t-1)%P==0?2:0);} RL=t;} GM=gtop(RL); if(GM>=31){puts("GM");return 1;}
 tab.assign(1<<20,-1); tms=tab.size()-1; A.resize(1024); TG.resize(1024); Hh.resize(1024); N=1; A[0]={-1,0,-1,-1,-1,0,0,(u16)RL,(u16)RL,0,255,0,0}; for(int i=0;i<128;i++)rootb[i]=0; rootdirty=true;
 if(in){ifstream f(in);string l;while(getline(f,l)){istringstream s(l);vector<int>w;int x;while(s>>x)w.push_back(x);if(w.size()<2)continue;int k=w.back();w.pop_back();bool ok=true;for(int&c:w){if(c%P==P-1)c=c/P; else if(c%P==P-2)c=32+c/P; else ok=false;} if(ok)addword(w,k);} fprintf(stderr,"loaded N=%zu t=%.1f\n",N,now());}
 auto save=[&](const char*fn){FILE*f=fopen(fn,"w"); vector<int>w; for(size_t i=1;i<N;i++) if(A[i].own<65535){w.clear();for(int x=i;x>0;x=A[x].par)w.push_back(PL(A[x].g));for(int j=w.size()-1;j>=0;j--)fprintf(f,"%d ",w[j]);fprintf(f,"%d\n",A[i].own);} fclose(f);};
 double lastp=0,lasts=now(); size_t oldN=0; bool dirty=true; vector<vector<int>> cyc; int inner=0; vector<i32> sk; long flushes=0; double tE=0,tI=0,tF=0,tR=0;
 int NT=omp_get_max_threads(); struct Scr{vector<u64> hk; vector<i32> hs,hp; int st=0; vector<pair<int,int>> pl; Scr():hk(1<<20),hs(1<<20,0),hp(1<<20){}}; vector<Scr> scr(NT);
 for(long rd=1;;rd++){ double t0=now();
  if(dirty){ if(rootdirty){
     filllist(nullptr);
    } else {
     filllist(&tdirty); }
   rootdirty=false; tdirty.clear(); nx.resize(N); frz.assign(N,0);
   for(size_t u=oldN;u<N;u++) A[u].pol=255;
   // new nodes: copy policy of fail (walk to an old one)
   for(size_t u=oldN;u<N;u++){int f=A[u].fail; while(f>=(int)oldN&&f>0) f=A[f].fail; A[u].pol=A[f].pol;}
   #pragma omp parallel for schedule(static)
   for(size_t u=0;u<N;u++){ int p=A[u].pol; if(p!=255&&PL(p)>A[u].lim) A[u].pol=p=255; nx[u]=p==255?-1:tgt(u,p); }
   polo.resize(N); for(size_t u=0;u<N;u++) polo[u]=A[u].pol; oldN=N; dirty=false; cyc.clear(); inner=0; }
  double t1=now(); tR+=t1-t0;
  color.assign(N,0); int neg=0;
  for(size_t s=0;s<N;s++) if(!color[s]){ sk.clear(); int x=s; while(1){ while(x>=0&&!color[x]){color[x]=1; sk.push_back(x); x=nx[x];} if(!(x>=0&&color[x]==1)) break;
     i64 tot=0; int y=x; vector<int> cw; int z=-1; do{tot+=wt(A[y].pol); cw.push_back(A[y].pol); if(z<0&&A[y].pol!=polo[y]) z=y; y=nx[y];}while(y!=x);
     if(tot>0) cyc.push_back(cw); else neg++;
     if(z<0){z=x;A[z].pol=255;nx[z]=-1;polo[z]=255;} else {A[z].pol=polo[z]; nx[z]=A[z].pol==255?-1:tgt(z,A[z].pol);} frz[z]=1; while(sk.back()!=z){color[sk.back()]=0;sk.pop_back();} x=nx[z]; }
    while(!sk.empty()){int z=sk.back();sk.pop_back(); i32 t=T(z); if(nx[z]<0)Hh[z]=t; else {i64 h=wt(A[z].pol)+Hh[nx[z]]; if(h<t){Hh[z]=t;nx[z]=-1;A[z].pol=255;} else Hh[z]=h;} color[z]=2;} }
  inner++; double t2=now(); tE+=t2-t1;
  Hmax=0; 
  { i32 hm=0;
  #pragma omp parallel for reduction(max:hm)
  for(size_t u=0;u<N;u++) hm=max(hm,Hh[u]); Hmax=hm; }
  long imp=0; bool fl=!cyc.empty()&&(inner>=INMAX||cyc.size()>=max(20.0,CF*N));
  if(!fl){
   #pragma omp parallel for schedule(dynamic,4096) reduction(+:imp)
   for(size_t u=0;u<N;u++){ polo[u]=A[u].pol; if(frz[u]) continue; i64 h=Hh[u]; int bg=-1,bv=0,gt=gtop(A[u].lim); for(int g=gt;g>=0;g--){ i64 w=wt(g); if(w+Hmax<=h)break; int v=gt-g<KT?TG[u].t[gt-g]:go(u,g); i64 x=w+Hh[v]; if(x>h){h=x;bg=g;bv=v;} } gt=gtop2(A[u].lim); for(int g=gt;g>=0;g--){ i64 w=wt(g+32); if(w+Hmax<=h)break; int v=gt-g<KD?TG[u].d[gt-g]:go(u,g+32); i64 x=w+Hh[v]; if(x>h){h=x;bg=g+32;bv=v;} } if(bg>=0){A[u].pol=bg;nx[u]=bv;imp++;} }
   if(imp==0&&!cyc.empty()) fl=true; }
  double t3=now(); tI+=t3-t2; int added=0,noword=0; size_t C=cyc.size(), C0=C;
  if(fl){ flushes++; { set<vector<int>> sc; for(auto&cw:cyc){ int L=cw.size(),b=0; for(int i=1;i<L;i++){ int j=0; while(j<L&&cw[(i+j)%L]==cw[(b+j)%L])j++; if(j<L&&cw[(i+j)%L]<cw[(b+j)%L])b=i; } rotate(cw.begin(),cw.begin()+b,cw.end()); int p=1; for(;p<=L/2;p++) if(L%p==0){ bool ok=true; for(int i=p;i<L&&ok;i++) ok=cw[i]==cw[i-p]; if(ok){cw.resize(p);break;} } sc.insert(cw);} cyc.assign(sc.begin(),sc.end()); C=cyc.size(); } vector<pair<vector<int>,int>> res(C);
   #pragma omp parallel for schedule(dynamic,4)
   for(size_t ci=0;ci<C;ci++){ auto&S=scr[omp_get_thread_num()]; auto&cw=cyc[ci]; int L=cw.size(); S.st++; S.pl.clear(); int lasta=-1; int pi1=-1,ps1=-1,pi=-1; vector<int> bw; int bk=0; long bc=1L<<60; int fa=-1; u64 r=idp; bool stop=false;
    for(int i=0;!stop&&i<L*20000;i++){ if(fa>=0&&i>fa+min(L,20)) break; int cc=PL(cw[i%L]); for(int c=1;c<=cc;c++){ if(S.pl.size()>600000){stop=true;break;} u64 k=canon(r); size_t h=H1(k)&1048575; while(S.hs[h]==S.st&&S.hk[h]!=k)h=(h+1)&1048575;
     if(S.hs[h]==S.st&&S.hp[h]>lasta){ lasta=S.hp[h]; auto [i1,c1]=S.pl[S.hp[h]]; if(!(i1==pi1&&(c1-1)/P==ps1&&i==pi)){ pi1=i1;ps1=(c1-1)/P;pi=i; vector<int> ww; ww.push_back(cw[i1%L]-(c1-1)/P); for(int j=i1+1;j<i;j++)ww.push_back(cw[j%L]); int u=0,nw=0; for(int g2:ww){ if(u>=0)u=child(u,g2); if(u<0)nw++; } if(!(u>=0&&A[u].own<=c-1)){ if(fa<0)fa=i; long cost=nw*1000L+ww.size(); if(cost<bc){bc=cost;bw=ww;bk=c-1;} } } }
     S.hs[h]=S.st;S.hk[h]=k;S.hp[h]=S.pl.size();S.pl.push_back({i,c}); r=piece(r,(c-1)%P==0?2:0);} }
    res[ci]={bw,bk}; }
   for(auto&p:res) if(p.first.empty())noword++; else added+=addword(p.first,p.second); dirty=true; }
  double t4=now(); tF+=t4-t3;
  if(t4-lastp>pr||noword){lastp=t4; fprintf(stderr,"t=%.0f rd=%ld N=%zu words=%ld fl=%ld cyc=%zu/%zu added=%d now=%d neg=%d imp=%ld Hroot=%.3f Hmax=%.3f  tR=%.1f tE=%.1f tI=%.1f tF=%.1f\n",t4,rd,N,cntw,flushes,C,C0,added,noword,neg,imp,Hh[0]/(double)cn,Hmax/(double)cn,tR,tE,tI,tF);}
  if(!fl&&imp==0&&cyc.empty()){ printf("DONE n=%d c=%ld/%ld=%.7f lam=%.6f N=%zu words=%ld Hroot=%.4f b=%.4f rounds=%ld t=%.1f\n",n,cn,q,cn/(double)q,q/(double)cn,N,cntw,Hh[0]/(double)cn,2.0*(Hh[0]+cn)/q,rd,t4); save(out); emitcert((string(out)+".cert").c_str()); return 0; }
  if(t4-lasts>120){lasts=t4;save((string(out)+".part").c_str());}
  if(t4>tmax){save((string(out)+".part").c_str());return 1;}
 }
}
