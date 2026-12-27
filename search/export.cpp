// CEGAR over macro alphabet for superpermutation chain windows.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64; typedef long long ll; typedef array<int8_t,16> P;
int k,D; ll q,cn,A; double maxsec=600; int maxPerRound=60;
struct Let{int m,d,t;ll w;}; vector<Let> al; int NA; int idOf[16][8][5];
// ---- geometry
static inline P w3(const P&y,int t){P v;for(int i=0;i<k-3;i++)v[i]=y[i+3];int a=y[0],b=y[1],c=y[2];int x[3];
 switch(t){case 0:x[0]=a;x[1]=c;x[2]=b;break;case 1:x[0]=b;x[1]=a;x[2]=c;break;case 2:x[0]=b;x[1]=c;x[2]=a;break;case 3:x[0]=c;x[1]=a;x[2]=b;break;default:x[0]=c;x[1]=b;x[2]=a;}
 v[k-3]=x[0];v[k-2]=x[1];v[k-1]=x[2];return v;}
static inline u64 canon(const P&u){int z=0;while(u[z])z++;u64 r=0;for(int i=0;i<k;i++){int j=z+i;if(j>=k)j-=k;r=r<<4|u[j];}return r;}
static inline P idp(){P u;u.fill(0);for(int i=0;i<k;i++)u[i]=i;return u;}
// block r of piece with entry u: rotate first k-1 by r
static inline P adv(const P&u,int r){P v;v.fill(0);for(int i=0;i<k-1;i++){int j=i+r;if(j>=k-1)j-=k-1;v[i]=u[j];}v[k-1]=u[k-1];return v;}
static inline P exitOf(const P&u){P v;v.fill(0);v[0]=u[k-1];for(int i=0;i<k-1;i++)v[i+1]=u[i];return v;}
static inline P nextEntry(const P&u,int d,int t){return w3(exitOf(adv(u,k-2-d)),t);}
struct Pc{int d,t;};
struct HM{vector<u64>K;vector<ll>V;u64 mask;size_t cnt;HM(){init(1<<16);}void init(size_t n){K.assign(n,~0ULL);V.assign(n,0);mask=n-1;cnt=0;}
 ll* get(u64 x){u64 h=(x*0x9E3779B97F4A7C15ULL)>>20&mask;while(K[h]!=~0ULL){if(K[h]==x)return &V[h];h=(h+1)&mask;}return nullptr;}
 void put(u64 x,ll v){if(cnt*2>mask){vector<u64>k2=K;vector<ll>v2=V;init((mask+1)*4);for(size_t i=0;i<k2.size();i++)if(k2[i]!=~0ULL)put(k2[i],v2[i]);}
  u64 h=(x*0x9E3779B97F4A7C15ULL)>>20&mask;while(K[h]!=~0ULL&&K[h]!=x)h=(h+1)&mask;if(K[h]==~0ULL){K[h]=x;cnt++;}V[h]=v;}};
// find shortest collision in piece stream; returns i,ri (block offset in piece i), j, rj ; stream = pieces list
struct Col{ll i;int ri;ll j;int rj;bool ok;};
Col findCol(const vector<Pc>&s,ll extraAfter){HM h;P u=idp();Col best{0,0,0,0,false};ll stop=s.size();
 for(ll j=0;j<(ll)s.size()&&j<stop;j++){int L=k-1-s[j].d;P b=u;for(int r=0;r<L;r++){if(r)b=adv(u,r);u64 c=canon(b);ll*p=h.get(c);if(p){ll i=*p/16;int ri=*p%16;if(!best.ok){best={i,ri,j,r,true};stop=min(stop,j+extraAfter);}else if(j-i<best.j-best.i)best={i,ri,j,r,true};}h.put(c,j*16+r);}
  u=nextEntry(u,s[j].d,s[j].t);}
 return best;}
void expand(int a,vector<Pc>&o){for(int i=0;i<al[a].m;i++)o.push_back({0,4});o.push_back({al[a].d,al[a].t});}
bool collides(const vector<Pc>&s,bool withNext){ // includes entry of next piece
 set<u64> h;P u=idp();for(auto&x:s){int L=k-1-x.d;for(int r=0;r<L;r++)if(!h.insert(canon(adv(u,r))).second)return true;u=nextEntry(u,x.d,x.t);}
 return withNext&&h.count(canon(u));}
vector<vector<char>> forb2;
// packed: nibble i (from top) = symbol; u stored as u64 with first symbol at highest of k nibbles
static inline u64 pk(const P&u){u64 r=0;for(int i=0;i<k;i++)r=r<<4|u[i];return r;}
static inline u64 canonp(u64 r){ u64 x=r; u64 nz=x|x>>1|x>>2|x>>3; nz&=0x1111111111111111ULL; u64 z=~nz&(0x1111111111111111ULL>>(64-4*k)); int b=__builtin_ctzll(z); // zero nibble at bit b
 int sh=4*k-4-b; if(!sh)return r; u64 M=k==16?~0ULL:((1ULL<<(4*k))-1); return ((r<<sh)|(r>>(4*k-sh)))&M;}
static inline u64 advp(u64 u){u64 lo=u&15;u64 y=u>>4;int bits=4*(k-1);u64 M=(1ULL<<bits)-1;y=((y<<4)|(y>>(bits-4)))&M;return y<<4|lo;}
static inline u64 advpr(u64 u,int r){if(!r)return u;u64 lo=u&15;u64 y=u>>4;int bits=4*(k-1);u64 M=(1ULL<<bits)-1;y=((y<<(4*r))|(y>>(bits-4*r)))&M;return y<<4|lo;}
static inline u64 nextp(u64 u,int d,int t){u=advpr(u,k-2-d);u64 e=(u>>4)|((u&15)<<(4*k-4));u64 a=e>>(4*k-4)&15,b=e>>(4*k-8)&15,c=e>>(4*k-12)&15;u64 base=(e&((1ULL<<(4*k-12))-1))<<12;
 switch(t){case 0:return base|a<<8|c<<4|b;case 1:return base|b<<8|a<<4|c;case 2:return base|b<<8|c<<4|a;case 3:return base|c<<8|a<<4|b;default:return base|c<<8|b<<4|a;}}
// all minimal collisions in periodic stream of period n1; returns up to maxc shortest, distinct starting mod n1
vector<Col> findCols(const vector<Pc>&one,int maxc){ll n1=one.size();HM h;h.init(1<<18);u64 u=pk(idp());vector<Col> R;ll stop=200*n1+100000;bool found=false;ll lastI=-1; // minimal: strictly increasing i
 for(ll j=0;j<stop;j++){const Pc&x=one[j%n1];int L=k-1-x.d;u64 b=u;Col best{-1,0,0,0,false};for(int r=0;r<L;r++){if(r)b=advp(b);u64 c=canonp(b);ll*p=h.get(c);if(p){ll i=*p/16;int ri=*p%16;if(i>best.i||(i==best.i&&0))best={i,ri,j,r,true};}h.put(c,j*16+r);}
  if(best.ok&&best.i>lastI){lastI=best.i;R.push_back(best);if(!found){found=true;stop=min(stop,j+n1+(best.j-best.i)+5);}}
  u=nextp(u,x.d,x.t);}
 sort(R.begin(),R.end(),[](const Col&a,const Col&b){return a.j-a.i<b.j-b.i;});
 vector<Col> o;set<ll> seen;for(auto&c:R){if(seen.count(c.i%n1))continue;seen.insert(c.i%n1);o.push_back(c);if((int)o.size()>=maxc)break;}return o;}
// ---- forbidden words: prefix macro letters + end condition (p, dmax): next letter (m>p) or (m==p&&d<=dmax) dead; p=-1: dead at arrival
struct Forb{vector<int> w;int p,dmax;bool operator<(const Forb&o)const{return tie(w,p,dmax)<tie(o.w,o.p,o.dmax);}};
set<Forb> F;
// ---- automaton (flat)
#include <ext/pb_ds/assoc_container.hpp>
struct EH{vector<u64>K;vector<int>V;u64 mask=0;size_t cnt=0;void init(size_t n){K.assign(n,~0ULL);V.assign(n,0);mask=n-1;cnt=0;}
 int get(u64 x)const{u64 h=(x*0x9E3779B97F4A7C15ULL)>>20&mask;while(K[h]!=~0ULL){if(K[h]==x)return V[h];h=(h+1)&mask;}return -1;}
 void put(u64 x,int v){if(cnt*2>mask){vector<u64>k2;k2.swap(K);vector<int>v2;v2.swap(V);init((mask+1)*2);for(size_t i=0;i<k2.size();i++)if(k2[i]!=~0ULL)put(k2[i],v2[i]);}
  u64 h=(x*0x9E3779B97F4A7C15ULL)>>20&mask;while(K[h]!=~0ULL)h=(h+1)&mask;K[h]=x;V[h]=v;cnt++;}};
EH ed; vector<int> par,sym,fail_,dep,fch,nsib;unordered_map<int,vector<pair<int,int>>> cond;vector<char> deadN;
int V;vector<int> order_;vector<ll> ovS;vector<int> ovAv,ovVv;
vector<Forb> newF; bool incr=false; vector<ll> psi;
void build(){ if(!incr){ed.init(1<<20);par={-1};sym={-1};dep={0};fch={-1};nsib={-1};cond.clear();deadN.assign(1,0);newF.assign(F.begin(),F.end());psi.clear();}
 auto child=[&](int u,int a){int v=ed.get((u64)u*NA+a);if(v>=0)return v;v=par.size();ed.put((u64)u*NA+a,v);par.push_back(u);sym.push_back(a);dep.push_back(dep[u]+1);fch.push_back(-1);nsib.push_back(fch[u]);fch[u]=v;deadN.push_back(0);return v;};
 for(int a=0;a<NA;a++)child(0,a);
 for(auto&f:newF){int u=0;for(int a:f.w)u=child(u,a);if(f.p<0)deadN[u]=1;else cond[u].push_back({f.p,f.dmax});}newF.clear();
 V=par.size();order_.clear();order_.reserve(V);order_.push_back(0);for(size_t i=0;i<order_.size();i++){int u=order_[i];for(int c=fch[u];c>=0;c=nsib[c])order_.push_back(c);}
 fail_.assign(V,0);ovS.assign(2*(size_t)V,0);ovAv.clear();ovVv.clear();
 vector<int> val(NA);
 for(int u:order_){ if(u&&par[u]!=0){int p=fail_[par[u]],a=sym[u];while(1){int c=ed.get((u64)p*NA+a);if(c>=0){fail_[u]=c;break;}if(!p){fail_[u]=0;break;}p=fail_[p];}}
  if(u&&deadN[fail_[u]])deadN[u]=1;
  if(u==0)continue;
  int fu=fail_[u];auto it=cond.find(u);
  size_t st=ovAv.size();
  if(fch[u]<0&&it==cond.end()&&fu){ovS[2*u]=ovS[2*fu];ovS[2*u+1]=ovS[2*fu+1];continue;} // share
  fill(val.begin(),val.end(),-2);
  if(fu)for(ll i=ovS[2*fu];i<ovS[2*fu+1];i++)val[ovAv[i]]=ovVv[i];
  if(it!=cond.end())for(auto&c:it->second)for(int a=0;a<NA;a++)if(al[a].m>c.first||(al[a].m==c.first&&al[a].d<=c.second))val[a]=-1;
  for(int c=fch[u];c>=0;c=nsib[c])if(val[sym[c]]!=-1)val[sym[c]]=c;
  for(int a=0;a<NA;a++)if(val[a]!=-2&&!forb2[sym[u]][a]){ovAv.push_back(a);ovVv.push_back(val[a]);}
  ovS[2*u]=st;ovS[2*u+1]=ovAv.size();
 }
 for(size_t i=0;i<ovVv.size();i++)if(ovVv[i]>=0&&deadN[ovVv[i]])ovVv[i]=-1;
}
static inline int nextF(int f,int m,int d){if(f==1&&(m>=1||d==0))return -1;int fm=m>=1?0:f;if(d==0)return 0;if(d==1)return fm==2?2:1;return 2;}
const ll NI=LLONG_MIN/4;
vector<int> pU,pA; bool DOM=true; ll nprop=0;
bool solve(vector<vector<int>>&cycles,ll&sweeps){
 psi.resize((size_t)V*3,NI);pU.assign((size_t)V*3,-1);pA.assign((size_t)V*3,-1);psi[1]=max(psi[1],0LL);set<pair<int,int>> ban;cycles.clear();sweeps=0;nprop=0;
 ll resetNeg=A*(D+1);vector<int> d1(NA);for(int a=0;a<NA;a++)d1[a]=ed.get(a);
 vector<vector<int>> ok(NA);for(int s=0;s<NA;s++)for(int a=0;a<NA;a++)if(!forb2[s][a])ok[s].push_back(a);
 static vector<array<int,3>> nfT;nfT.resize(NA);for(int a=0;a<NA;a++)for(int f=0;f<3;f++)nfT[a][f]=nextF(f,al[a].m,al[a].d);
 vector<char> dirty((size_t)V*3,1);vector<int> touched;
 auto relax=[&](int src,int a,int v,int nf,ll val){size_t x=(size_t)v*3+nf;if(val>psi[x]){psi[x]=val;pU[x]=src;pA[x]=a;dirty[x]=1;touched.push_back(x);}};
 vector<int> mark((size_t)V*3,0);int id=0;ll lastc=0;ll nextchk=2;
 vector<int> mk(NA,0);int mkid=0;
 while(1){sweeps++;touched.clear();bool any=false;
  for(int u:order_){ if(u&&deadN[u])continue;for(int f=0;f<3;f++){size_t x=(size_t)u*3+f;if(!dirty[x])continue;dirty[x]=0;ll p=psi[x];if(p<=NI)continue;
    if(u==0){for(int a=0;a<NA;a++){int nf=nfT[a][f];if(nf>=0)relax(x,a,d1[a],nf,p+al[a].w);}continue;}
    if(DOM&&fail_[u]&&psi[(size_t)fail_[u]*3+f]>=p)continue;
    any=true;nprop++;mkid++;bool B=!ban.empty();
    for(ll i=ovS[2*u];i<ovS[2*u+1];i++){int a=ovAv[i];mk[a]=mkid;int v=ovVv[i];if(v<0)continue;int nf=nfT[a][f];if(nf>=0&&(!B||!ban.count({(int)x,a})))relax(x,a,v,nf,p+al[a].w);}
    for(int a:ok[sym[u]])if(mk[a]!=mkid){int nf=nfT[a][f];if(nf>=0&&(!B||!ban.count({(int)x,a})))relax(x,a,d1[a],nf,p+al[a].w);}
    int rr=(f==1||(al[sym[u]].d==0))?1:k-2;relax(x,-2,0,2,p+2*q*rr-resetNeg);}}
  if(touched.empty()){return cycles.empty();}
  if(sweeps>=nextchk){nextchk=sweeps+max(1LL,(sweeps-lastc)/6);
   int base=id;
   for(int s:touched){if(mark[s]>base||pU[s]<0)continue;id++;int x=s;while(x>=0&&mark[x]<=base){mark[x]=id;x=pU[x];}
     if(x>=0&&mark[x]==id){vector<int> w;int y=x;int bs=-1,bn=-1;do{w.push_back(pA[y]);int z=pU[y];if(bs<0||dep[z/3]>dep[bs/3]){bs=z;bn=y;}y=z;}while(y!=x);reverse(w.begin(),w.end());cycles.push_back(w);ban.insert({bs,pA[bn]});pU[bn]=-1;lastc=sweeps;}}
   if((int)cycles.size()>=maxPerRound||(cycles.size()&&sweeps>lastc+20))return false;}
 }}
int revT[5]={1,0,2,3,4};
int addPieces(const vector<Pc>&s,int D1,int D2,int mEnc,bool allm){ // pieces s[0..L-1], s[0].d arbitrary<=D1 ; last piece deficit<=D2
 // build macro; s.back().t ignored
 int added=0;int L=s.size();vector<int> w;int i=0;int m=0;while(i<L-1&&s[i].d==0&&s[i].t==4){m++;i++;}
 int need=m; bool firstIsZero=m>0; 
 vector<int> firsts; int fd=-1,ft=-1; int start=i;
 if(i>=L-1){ // whole thing inside one letter run: handled by alphabet
   return 0;}
 fd=s[i].d;ft=s[i].t;i++;
 vector<int> rest;m=0;int p=-1;for(;i<L-1;i++){if(s[i].d==0&&s[i].t==4)m++;else{int id=idOf[m][s[i].d][s[i].t];if(id<0)return 0;rest.push_back(id);m=0;}}
 p=m;
 // end cond: letter m>p or (m==p, d<=D2). if D2==k-2 (entry block) and p==0 => dead at arrival
 vector<int> ms;if(mEnc>=need)ms.push_back(mEnc);for(int x=max(need,k-5);x<=k-4;x++)if(x!=mEnc)ms.push_back(x);
 if(ms.empty())ms.push_back(need);
 for(int x:ms){int id=idOf[x][fd][ft];if(id<0)continue;Forb f;f.w.push_back(id);f.w.insert(f.w.end(),rest.begin(),rest.end());
   if(p==0&&D2>=k-2){f.p=-1;f.dmax=0;}else{f.p=p;f.dmax=D2>=k-2?99:D2;}
   if(f.w.size()+(f.p>=0)<=2&&0)continue; if(F.insert(f).second){added++;newF.push_back(f);}}
 return added;}
#include <thread>
#include <atomic>
int main(int argc,char**argv){k=atoi(argv[1]);D=atoi(argv[2]);double target=atof(argv[3]),step=argc>4?atof(argv[4]):0,endc=argc>5?atof(argv[5]):target;maxsec=argc>6?atof(argv[6]):600;string save=argc>7?argv[7]:"";
 q=getenv("Q")?atoll(getenv("Q")):1000000;
 memset(idOf,-1,sizeof idOf);for(int m=0;m<=k-3;m++)for(int d=0;d<=D;d++)for(int t=0;t<5;t++){if(d==0&&t==4)continue;vector<Pc> s;for(int i=0;i<m;i++)s.push_back({0,4});s.push_back({d,t});if(collides(s,true))continue;idOf[m][d][t]=al.size();al.push_back({m,d,t,0});}
 NA=al.size();forb2.assign(NA,vector<char>(NA,0));int nf=0;for(int a=0;a<NA;a++)for(int b=0;b<NA;b++){vector<Pc>s;expand(a,s);expand(b,s);if(collides(s,true))forb2[a][b]=1,nf++;}
 fprintf(stderr,"k=%d D=%d alphabet %d forb2 %d of %d\n",k,D,NA,nf,NA*NA);
 if(save.size()){ifstream in(save);string line;while(getline(in,line)){stringstream ss(line);Forb f;int n;ss>>f.p>>f.dmax>>n;while(n--){int m,d,t;ss>>m>>d>>t;f.w.push_back(idOf[m][d][t]);}F.insert(f);if(f.w[0]==idOf[k-5][2][4]){f.w[0]=idOf[k-4][2][4];F.insert(f);}}fprintf(stderr,"loaded %zu\n",F.size());}
 auto T0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-T0).count();};
 for(double c=target;c<=endc+1e-12;c+=step){cn=(ll)ceil(c*q);A=q*(k-3)-cn;for(auto&x:al)x.w=2*q*(x.m+1)-A*x.d;
  int round=0;if(!incr)psi.clear();while(1){round++;double t0=el();build();{int md=getenv("LOOSE")?atoi(getenv("LOOSE")):9;vector<char> inner(NA,0);for(int u=1;u<V;u++)if(par[u])inner[sym[u]]=1;for(size_t i=0;i<ovVv.size();i++){int a=ovAv[i];if(ovVv[i]<0&&!inner[a]&&(md<0?!(al[a].d==-md):al[a].d>=md))ovVv[i]=ed.get(a);}}double t1=el();incr=true;vector<vector<int>> cy;ll sw;bool ok=solve(cy,sw);double t2=el();fprintf(stderr,"r%d V=%d build %.1f solve %.1f prop %lld sweeps %lld cyc %zu maxpsi %.2f\n",round,V,t1-t0,t2-t1,nprop,sw,cy.size(),(double)*max_element(psi.begin(),psi.end())/q);
   if(!ok){puts("NOT CERTIFIED");return 1;}
   {psi.assign((size_t)V*3,NI);solve(cy,sw);ll bn=0;fprintf(stderr,"cold solve sweeps %lld t %.1f\n",sw,el());
    // chain max
    for(int u:order_)if(u&&!deadN[u]&&fail_[u])for(int f=0;f<3;f++)psi[u*3ll+f]=max(psi[u*3ll+f],psi[fail_[u]*3ll+f]);
    vector<array<ll,3>> mx(NA,{NI,NI,NI});ll mn=0;for(int u:order_)if(!deadN[u])for(int f=0;f<3;f++){ll p=psi[u*3ll+f];if(p<=NI)continue;mn=min(mn,p);if(u)mx[sym[u]][f]=max(mx[sym[u]][f],p);
      bn=max(bn,p+2*q+2*q*(k-4)-(f==2?1:2)*A);if(!(f==1||(u&&al[sym[u]].d==0)))bn=max(bn,p+2*q*(k-2)+2*q*(k-4)-2*A);}
    vector<int> d1(NA);for(int a=0;a<NA;a++)d1[a]=ed.get(a);
    vector<vector<int>> O(NA);vector<vector<char>> isO(NA,vector<char>(NA,0));for(int s=0;s<NA;s++)for(int a=0;a<NA;a++)if(!forb2[s][a]){bool g=true;for(int f=0;f<3;f++){int nf=nextF(f,al[a].m,al[a].d);if(nf<0||mx[s][f]<=NI)continue;if(mx[s][f]+al[a].w>psi[d1[a]*3ll+nf])g=false;}if(!g){O[s].push_back(a);isO[s][a]=1;}}
    for(int s=0;s<NA;s++)if(O[s].size()){fprintf(stderr,"O (%d,%d,%d):",al[s].m,al[s].d,al[s].t);for(int a:O[s])fprintf(stderr," (%d,%d,%d)",al[a].m,al[a].d,al[a].t);fputs("\n",stderr);}
    // needed pairs (g,a)
    set<int> act;for(auto&v:O)for(int a:v)act.insert(a);vector<int> acts(act.begin(),act.end());int L=acts.size();vector<char> used((size_t)V*L,0),dm((size_t)V*L,0);vector<int> top((size_t)V*L,-1);
    for(int u:order_){if(!u)continue;for(int z=0;z<L;z++){int a=acts[z];size_t x=(size_t)u*L+z;if(fail_[u]&&top[(size_t)fail_[u]*L+z]>=0){top[x]=top[(size_t)fail_[u]*L+z];}
       else{bool dd=false;auto it=cond.find(u);if(it!=cond.end())for(auto&c:it->second)if(al[a].m>c.first||(al[a].m==c.first&&al[a].d<=c.second))dd=true;int ch=ed.get((u64)u*NA+a);if(ch>=0&&deadN[ch])dd=true;if(dd)top[x]=u;}}}
    ll dedges=0,dhops=0;for(int u:order_)if(u&&!deadN[u])for(int z=0;z<L;z++)if(isO[sym[u]][acts[z]]){int g=top[(size_t)u*L+z];if(g>=0){used[(size_t)g*L+z]=1;dedges++;dhops+=dep[g];}}
    // output
    auto pref=[&](int u){vector<int> w;while(u){w.push_back(sym[u]);u=par[u];}reverse(w.begin(),w.end());return w;};
    vector<pair<vector<int>,vector<int>>> out;for(int u:order_){vector<int> e;for(int z=0;z<L;z++)if(used[(size_t)u*L+z])e.push_back(acts[z]);if(e.size())out.push_back({pref(u),e});}
    sort(out.begin(),out.end());ll tot=0,nw=0;
    ofstream o(save+".words");o<<k<<' '<<D<<' '<<q<<' '<<cn<<' '<<bn<<'\n'<<NA<<'\n';for(auto&x:al)o<<x.m<<' '<<x.d<<' '<<x.t<<'\n';o<<out.size()<<'\n';ofstream o2;if(getenv("CHK"))o2.open(save+".chk");ofstream b(save+".bin",ios::binary);auto B=[&](ll x){assert(x>=0&&x<256);b.put((char)x);};auto B3=[&](ll x){B(x>>14);B(x>>7&127);B(x&127);};B3(out.size());
    for(auto&pr:out){auto&w=pr.first;tot+=w.size();vector<Pc> s;for(int a:w)expand(a,s);unordered_map<u64,pair<int,int>> h;u64 u=pk(idp());int n0=al[w[0]].m+1;ll pos=0;
      for(auto&x:s){if(pos<n0)for(int r=0;r<k-1-x.d;r++)h[canonp(advpr(u,r))]={(int)pos,r};u=nextp(u,x.d,x.t);pos++;}
      o<<w.size()<<' '<<pr.second.size();B3(w.size());B(pr.second.size());
      for(int a:pr.second){nw++;vector<Pc> e;expand(a,e);u64 v=u;ll ps=pos;int W[4]={-1,0,0,0};for(auto&x:e){for(int r=0;r<k-1-x.d&&W[0]<0;r++){auto it=h.find(canonp(advpr(v,r)));if(it!=h.end()){W[0]=it->second.first;W[1]=it->second.second;W[2]=ps;W[3]=r;}}v=nextp(v,x.d,x.t);ps++;}
        if(W[0]<0){auto it=h.find(canonp(v));if(it!=h.end()){W[0]=it->second.first;W[1]=it->second.second;W[2]=ps;W[3]=0;}}
        if(W[0]<0){fprintf(stderr,"NO WITNESS\n");return 1;}
        B(a);B(W[0]);B(W[1]);B(W[2]-pos);B(W[3]);o<<' '<<a<<' '<<W[0]<<' '<<W[1]<<' '<<W[2]<<' '<<W[3];
        o2<<"-1 0 "<<w.size()+1;for(int b:w)o2<<' '<<al[b].m<<' '<<al[b].d<<' '<<al[b].t;o2<<' '<<al[a].m<<' '<<al[a].d<<' '<<al[a].t<<'\n';}
      for(int a:w)B(a);for(int a:w)o<<' '<<a;o<<'\n';}
    ll live=0;for(int u:order_)live+=!deadN[u];
    printf("k=%d cn=%lld q=%lld bn=%lld live=%lld prefixes=%zu words=%lld letters=%lld active=%d deadedges=%lld deadhops=%lld minpsi/q=%.2f t=%.1f\n",k,cn,q,bn,live,out.size(),nw,tot,L,dedges,dhops,(double)mn/q,el());return 0;}
   int added=0,resets=0;size_t mc=0;sort(cy.begin(),cy.end(),[](auto&x,auto&y){return x.size()<y.size();});
   int used=0;vector<vector<int>> ws;for(auto&w:cy){bool rs=false;for(int a:w)if(a==-2)rs=true;if(rs){resets++;continue;}ws.push_back(w);}
   vector<vector<Col>> cs(ws.size());vector<vector<Pc>> ones(ws.size());static int NT=getenv("NT")?atoi(getenv("NT")):1;static int MC=getenv("MC")?atoi(getenv("MC")):2;
   {atomic<int> nx{0};vector<thread> th;auto job=[&]{while(1){int z=nx++;if(z>=(int)ws.size())break;for(int a:ws[z])expand(a,ones[z]);cs[z]=findCols(ones[z],MC);}};for(int i=0;i<NT;i++)th.emplace_back(job);for(auto&t:th)t.join();}
   for(size_t z=0;z<ws.size();z++){mc=max(mc,ws[z].size());auto&one=ones[z];ll n1=one.size();if(cs[z].empty())fprintf(stderr,"NO COLLISION %zu\n",ws[z].size());
    for(auto&b:cs[z]){auto S=[&](ll x)->const Pc&{return one[((x%n1)+n1)%n1];};
     int menc;{ll e=b.i;while(S(e).d==0&&S(e).t==4)e++;ll st=e;while(S(st-1).d==0&&S(st-1).t==4)st--;menc=e-st;}
     vector<Pc> f;for(ll x=b.i;x<=b.j;x++)f.push_back(S(x));
     int L=k-1-f[0].d;int e=L-1-b.ri;int D1=k-2-e;int D2=k-2-b.rj;
     added+=addPieces(f,D1,D2,menc,false);
     vector<Pc> g;int n=f.size();for(int x=n-1;x>=0;x--){Pc y;y.d=f[x].d;y.t=x>0?revT[f[x-1].t]:4;g.push_back(y);}
     static int RV=getenv("RV")?atoi(getenv("RV")):1; if(RV)added+=addPieces(g,D2,D1,-1,true);
    }}
   if(getenv("VERB")&&(1))fprintf(stderr,"c=%.6f round %d V=%d F=%zu cycles=%zu(resets %d) added=%d maxcyc=%zu sweeps=%lld t=%.0f\n",c,round,V,F.size(),cy.size(),resets,added,mc,sw,el());
   if(!added){fprintf(stderr,"stuck\n");return 1;}
   if(el()>maxsec){fprintf(stderr,"time V=%d F=%zu maxcyc=%zu\n",V,F.size(),mc);return 0;}
  }
  if(step<=0)break;}
}
