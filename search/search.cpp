// Search for the gap words of a certificate with slope cn/q for n symbols.
// usage: search n cn q out.txt [in.txt]     (in.txt: the words of a lower slope)
// environment: PR = seconds between progress lines, TMAX = time limit (the words so far go to out.txt.part), CF = share
// of positive loops (per state) at which words are added, INMAX = most rounds before words are added, MW and MC: up to MW
// words per loop once at most MC loops are left (this makes the end of the search much faster)
// A line of a word file is c1 c2 ... cr l. Each ci = (n-3) g + n - 4 is the number of pieces of g perfect sections and a
// short one; l is how many pieces of perfect sections may follow without visiting a rotation class twice.
// States: nodes of the tree of gap words, with failure links kept up to date as words are added. Potentials: policy
// iteration on the best gain that can still follow a node. Every loop with positive gain gives a new word.
#include <bits/stdc++.h>
#include <omp.h>
using namespace std; typedef uint64_t u64; typedef int64_t i64; typedef int32_t i32; typedef uint32_t u32; typedef uint8_t u8; typedef uint16_t u16;
int n,m,P; u64 MASK;
static inline u64 rotl(u64 r,int k){k%=m; if(!k) return r; return (r>>(4*k))|((r<<(4*(m-k)))&MASK);}
static inline u64 piece(u64 r,int d){u64 q=rotl(r,m-d-1); u64 q1=q&15,q2=(q>>4)&15; return (q>>8)|(q2<<(4*(m-2)))|(q1<<(4*(m-1)));}
static inline u64 canon(u64 r){int i=0; while((r>>(4*i))&15) i++; return rotl(r,i);}
static inline u64 H1(u64 x){x*=0x9E3779B97F4A7C15ull; return x^(x>>31);}
struct Node{ i32 par,fail,fch,fnx,fpv; i32 len; u64 mask; u16 own,lim; u8 g,pol; u8 inq,pad; };
const int KT=18; struct Tg{i32 t[KT];}; vector<Tg> TG; bool rootdirty=false; vector<i32> tdirty; // targets for g=gtop..gtop-KT+1
vector<i32> Hh; // 48 bytes
vector<Node> A; vector<i32> tab; u64 tms; size_t N=0;
int RL; i64 cn,q; int rootb[128]; i64 Hmax=0; int GM;
static inline int child(int p,int g){ if(!(A[p].mask>>g&1)) return -1; u64 i=H1(((u64)p<<7)|g)&tms; while(1){int v=tab[i]; if(A[v].par==p&&A[v].g==g) return v; i=(i+1)&tms;} }
static inline int go(int v,int g){ while(v){ if(A[v].mask>>g&1) return child(v,g); v=A[v].fail; } return rootb[g]; }
void tput(int v){ if(N*10>tab.size()*6){ size_t s=tab.size()*2; tab.assign(s,-1); tms=s-1; for(size_t i=1;i<N;i++) if((int)i!=v){u64 j=H1(((u64)A[i].par<<7)|A[i].g)&tms; while(tab[j]>=0)j=(j+1)&tms; tab[j]=i;} } u64 j=H1(((u64)A[v].par<<7)|A[v].g)&tms; while(tab[j]>=0)j=(j+1)&tms; tab[j]=v; }
static inline i32 T(int u){return cn*((A[u].lim+P-1)/P);} static inline i64 wt(int g){return cn*(g+1)-q;}
static inline int gtop(int lim){return (lim+1)/P-1;} // largest g with P*g+P-1<=lim
void unlinkf(int v){int f=A[v].fail; if(A[v].fpv>=0)A[A[v].fpv].fnx=A[v].fnx; else A[f].fch=A[v].fnx; if(A[v].fnx>=0)A[A[v].fnx].fpv=A[v].fpv;}
void linkf(int v,int f){A[v].fail=f;A[v].fnx=A[f].fch;A[v].fpv=-1; if(A[f].fch>=0)A[A[f].fch].fpv=v; A[f].fch=v;}
vector<i32> stk; long travN=0;
void lower(int u,int l){ // lim[u]=min(..,l) propagate
 size_t b=stk.size(); if(A[u].lim<=l) return; A[u].lim=l; tdirty.push_back(u); stk.push_back(u); while(stk.size()>b){int x=stk.back();stk.pop_back(); travN++; for(int c=A[x].fch;c>=0;c=A[c].fnx) if(A[c].lim>l){tdirty.push_back(c);A[c].lim=l;stk.push_back(c);} } }
static inline void settg(int u,int g,int v){int i=gtop(A[u].lim)-g; if(i>=0&&i<KT) TG[u].t[i]=v;}
int newnode(int p,int g){ int v=N; if(A.size()<=N){ size_t ns=max<size_t>(1024,A.size()*3/2); A.resize(ns); TG.resize(ns); Hh.resize(ns); } N++; Node&a=A[v]; a={p,0,-1,-1,-1,A[p].len+g+1,0,65535,0,(u8)g,255,0,0};
 int x; if(p==0) x=g>0?rootb[g-1]:0; else x=go(A[p].fail,g); linkf(v,x); 
 if(p==0){ rootdirty=true; // move fail children of x whose last letter >= g
   for(int g2=g;g2<128;g2++) if(rootb[g2]==x) rootb[g2]=v; else break;
   for(int w=A[x].fch;w>=0;){int nw=A[w].fnx; if(w!=v&&A[w].g>=g&&(x!=0||true)){unlinkf(w);linkf(w,v);} w=nw;}
 } else { size_t b=stk.size(); for(int c=A[p].fch;c>=0;c=A[c].fnx)stk.push_back(c); while(stk.size()>b){int u=stk.back();stk.pop_back(); travN++; int w=child(u,g); if(w>=0){ unlinkf(w);linkf(w,v);} else {settg(u,g,v); for(int c=A[u].fch;c>=0;c=A[c].fnx)stk.push_back(c);} } settg(p,g,v); }
 A[p].mask|=1ull<<g; tput(v); A[v].lim=A[x].lim; tdirty.push_back(v); return v; }
void filltg(int u){int gt=gtop(A[u].lim); for(int i=0;i<KT;i++) TG[u].t[i]=gt-i>=0?go(u,gt-i):0;}
void filllist(vector<i32>*l){ // in order of length; use the targets of the failure state
 vector<i32> o; size_t M=l?l->size():N; int ml=0; for(size_t i=0;i<M;i++) ml=max(ml,A[l?(*l)[i]:i].len); vector<i32> c(ml+2,0); o.resize(M); for(size_t i=0;i<M;i++)c[A[l?(*l)[i]:i].len+1]++; for(int i=1;i<=ml+1;i++)c[i]+=c[i-1]; for(size_t i=0;i<M;i++){int u=l?(*l)[i]:i; o[c[A[u].len]++]=u;}
 for(size_t i=0;i<M;i++){int u=o[i]; if(!u){filltg(0);continue;} int f=A[u].fail; int gt=gtop(A[u].lim),gf=gtop(A[f].lim); for(int j=0;j<KT;j++){int g=gt-j; if(g<0){TG[u].t[j]=0;continue;} if(A[u].mask>>g&1) TG[u].t[j]=child(u,g); else {int jf=gf-g; TG[u].t[j]=(jf>=0&&jf<KT)?TG[f].t[jf]:go(f,g);} } } }
static inline int tgt(int u,int g){int i=gtop(A[u].lim)-g; return i<KT?TG[u].t[i]:go(u,g);}
u64 idp; long cntw=0; vector<i32> nx; vector<u8> polo; vector<char> frz,color;
bool addword(const vector<int>&w,int k){ int u=0; for(int g:w){int x=child(u,g); if(x<0)x=newnode(u,g); u=x;} if(A[u].own>k){A[u].own=k; lower(u,k); cntw++; return true;} return false; }
int main(int a,char**b){ n=atoi(b[1]);m=n-1;P=n-3;MASK=(1ull<<(4*m))-1; cn=atoll(b[2]);q=atoll(b[3]); const char*out=b[4]; const char*in=a>5?b[5]:0; double tmax=getenv("TMAX")?atof(getenv("TMAX")):1e9; double pr=getenv("PR")?atof(getenv("PR")):10; int INMAX=getenv("INMAX")?atoi(getenv("INMAX")):40; int MW=getenv("MW")?atoi(getenv("MW")):8; int MC=getenv("MC")?atoi(getenv("MC")):300; double CFM=getenv("CFM")?atof(getenv("CFM")):3; double CF=getenv("CF")?atof(getenv("CF")):0.01;
 auto T0=chrono::steady_clock::now(); auto now=[&]{return chrono::duration<double>(chrono::steady_clock::now()-T0).count();};
 for(int i=0;i<m;i++) idp|=(u64)i<<(4*i);
 {unordered_set<u64>s; u64 r=idp;int t=0; while(1){u64 k=canon(r); if(s.count(k))break; s.insert(k);t++; r=piece(r,(t-1)%P==0?2:0);} RL=t;} GM=gtop(RL); if(GM>=64){puts("GM");return 1;}
 tab.assign(1<<20,-1); tms=tab.size()-1; A.resize(1024); TG.resize(1024); Hh.resize(1024); N=1; A[0]={-1,0,-1,-1,-1,0,0,(u16)RL,(u16)RL,0,255,0,0}; for(int i=0;i<128;i++)rootb[i]=0; rootdirty=true;
 if(in){ifstream f(in);string l;while(getline(f,l)){istringstream s(l);vector<int>w;int x;while(s>>x)w.push_back(x);if(w.size()<2)continue;int k=w.back();w.pop_back();bool ok=true;for(int&c:w){if(c%P!=P-1)ok=false;c=c/P;} if(ok)addword(w,k);} fprintf(stderr,"loaded N=%zu t=%.1f\n",N,now());}
 auto save=[&](const char*fn){FILE*f=fopen(fn,"w"); vector<int>w; for(size_t i=1;i<N;i++) if(A[i].own<65535){w.clear();for(int x=i;x>0;x=A[x].par)w.push_back(P*A[x].g+P-1);for(int j=w.size()-1;j>=0;j--)fprintf(f,"%d ",w[j]);fprintf(f,"%d\n",A[i].own);} fclose(f);};
 double lastp=0,lasts=now(); size_t oldN=0; bool dirty=true; vector<vector<int>> cyc; int inner=0; vector<i32> sk; long flushes=0; double tE=0,tI=0,tF=0,tR=0;
 int NT=omp_get_max_threads(); struct Scr{vector<u64> hk; vector<i32> hs,hp; int st=0; vector<pair<int,int>> pl; Scr():hk(1<<16),hs(1<<16,0),hp(1<<16){}}; vector<Scr> scr(NT);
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
   for(size_t u=0;u<N;u++){ int p=A[u].pol; if(p!=255&&P*p+P-1>A[u].lim) A[u].pol=p=255; nx[u]=p==255?-1:tgt(u,p); }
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
   for(size_t u=0;u<N;u++){ polo[u]=A[u].pol; if(frz[u]) continue; i64 h=Hh[u]; int bg=-1,bv=0,gt=gtop(A[u].lim); for(int g=gt;g>=0;g--){ i64 w=wt(g); if(w+Hmax<=h)break; int v=gt-g<KT?TG[u].t[gt-g]:go(u,g); i64 x=w+Hh[v]; if(x>h){h=x;bg=g;bv=v;} } if(bg>=0){A[u].pol=bg;nx[u]=bv;imp++;} }
   if(imp==0&&!cyc.empty()) fl=true; }
  double t3=now(); tI+=t3-t2; int added=0,noword=0; size_t C=cyc.size(), C0=C;
  if(fl){ flushes++; { set<vector<int>> sc; for(auto&cw:cyc){ int L=cw.size(),b=0; for(int i=1;i<L;i++){ int j=0; while(j<L&&cw[(i+j)%L]==cw[(b+j)%L])j++; if(j<L&&cw[(i+j)%L]<cw[(b+j)%L])b=i; } rotate(cw.begin(),cw.begin()+b,cw.end()); int p=1; for(;p<=L/2;p++) if(L%p==0){ bool ok=true; for(int i=p;i<L&&ok;i++) ok=cw[i]==cw[i-p]; if(ok){cw.resize(p);break;} } sc.insert(cw);} cyc.assign(sc.begin(),sc.end()); C=cyc.size(); } vector<vector<pair<vector<int>,int>>> res(C); int mw=C<=MC?MW:1;
   #pragma omp parallel for schedule(dynamic,4)
   for(size_t ci=0;ci<C;ci++){ auto&S=scr[omp_get_thread_num()]; auto&cw=cyc[ci]; int L=cw.size(); S.st++; S.pl.clear(); int lasta=-1; int pi1=-1,ps1=-1,pi=-1; vector<int> bw; int bk=0; vector<pair<long,pair<vector<int>,int>>> cand; long bc=1L<<60; int fa=-1; u64 r=idp; bool stop=false;
    for(int i=0;!stop&&i<L*500;i++){ if(fa>=0&&i>fa+(mw>1?min(L,200):min(L,20))) break; int cc=P*cw[i%L]+P-1; for(int c=1;c<=cc;c++){ if(S.pl.size()>45000){stop=true;break;} u64 k=canon(r); size_t h=H1(k)&65535; while(S.hs[h]==S.st&&S.hk[h]!=k)h=(h+1)&65535;
     if(S.hs[h]==S.st&&S.hp[h]>lasta){ lasta=S.hp[h]; auto [i1,c1]=S.pl[S.hp[h]]; if(!(i1==pi1&&(c1-1)/P==ps1&&i==pi)){ pi1=i1;ps1=(c1-1)/P;pi=i; vector<int> ww; ww.push_back(cw[i1%L]-(c1-1)/P); for(int j=i1+1;j<i;j++)ww.push_back(cw[j%L]); int u=0,nw=0; for(int g2:ww){ if(u>=0)u=child(u,g2); if(u<0)nw++; } if(!(u>=0&&A[u].own<=c-1)){ if(fa<0)fa=i; long cost=nw*1000L+ww.size(); if(mw>1) cand.push_back({cost,{ww,c-1}}); if(cost<bc){bc=cost;bw=ww;bk=c-1;} } } }
     S.hs[h]=S.st;S.hk[h]=k;S.hp[h]=S.pl.size();S.pl.push_back({i,c}); r=piece(r,(c-1)%P==0?2:0);} }
    if(mw>1){ sort(cand.begin(),cand.end()); for(size_t z=0;z<cand.size()&&(int)z<mw&&cand[z].first<=bc*CFM+2000;z++) res[ci].push_back(cand[z].second);} else if(!bw.empty()) res[ci].push_back({bw,bk}); }
   for(auto&v:res) if(v.empty())noword++; else for(auto&p:v) added+=addword(p.first,p.second); dirty=true; }
  double t4=now(); tF+=t4-t3;
  if(t4-lastp>pr||noword){lastp=t4; fprintf(stderr,"t=%.0f rd=%ld N=%zu words=%ld fl=%ld cyc=%zu/%zu added=%d now=%d neg=%d imp=%ld Hroot=%.3f Hmax=%.3f  tR=%.1f tE=%.1f tI=%.1f tF=%.1f\n",t4,rd,N,cntw,flushes,C,C0,added,noword,neg,imp,Hh[0]/(double)cn,Hmax/(double)cn,tR,tE,tI,tF);}
  if(!fl&&imp==0&&cyc.empty()){ printf("DONE n=%d c=%ld/%ld=%.7f lam=%.6f N=%zu words=%ld Hroot=%.4f b=%.4f rounds=%ld t=%.1f\n",n,cn,q,cn/(double)q,q/(double)cn,N,cntw,Hh[0]/(double)cn,2.0*(Hh[0]+cn)/q,rd,t4); save(out); return 0; }
  if(t4-lasts>120){lasts=t4;save((string(out)+".part").c_str());}
  if(t4>tmax){save((string(out)+".part").c_str());return 1;}
 }
}
