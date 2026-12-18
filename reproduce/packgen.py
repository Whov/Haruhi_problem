import pathlib,sys,json
sys.path.insert(0,'d')
import chart as gen
p=pathlib.Path("b")
old=json.load(open('d/old17.json'));new=json.load(open('d/new17.json')); fs=['E'*old['R']]+[x['pattern'] for x in old['cert']+new['cuts']]
S,G=gen.graph(fs);a,b=new['r'];B=new['excess'];ok,P=gen.verify(G,a,b);assert ok and max(P)==B
N=len(S);shift=-min(P);assert P[0]==0
enc=lambda w:list(map("EXYO".index,w))
liststr=lambda arr: "["+",".join(map(str,arr))+"]"
def arr(ls):return "#["+",".join(ls)+"]"
q=p/'graph569';q.mkdir(exist_ok=True)
def key(word):
 ans=0
 for z in enc(word):ans=4*ans+z
 return ans
def edge(i,z):
 row=dict((z,t) for t,c,z in G[i])
 if z in row:return row[z]
 d=S[i]+z
 return N+next(j for j,w in enumerate(fs) if d.endswith(w))
bucket=24
def nrow(i):
 return f"⟨{len(S[i])},{key(S[i])},{P[i]+shift}⟩"
M=(N+bucket-1)//bucket
defs=""
for j in range(M):
 k=j*bucket
 ns=arr(nrow(i) for i in range(k,min(k+bucket,N)))
 es=liststr([edge(i,z) for i in range(k,min(k+bucket,N)) for z in "EXYO"])
 defs+=f"def nodes{j} : Array Packed569.Node := {ns}\ndef edges{j} : Array Nat := #{es}\n"
def pick(i,j,kind):
 if i==j:
  k=i*bucket
  return (
   f"(nodes{i}[s-{k}]?.getD ⟨0,0,0⟩)" if kind=='n' else
   f"edges{i}[4*(s-{k})+z.val]!"
  )
 k=(i+j)//2
 return f"if s < {(k+1)*bucket} then ({pick(i,k,kind)}) else ({pick(k+1,j,kind)})"
defs+=f"def nodes (s : Nat) : Packed569.Node := {pick(0,M-1,'n')}\n"
defs+=f"def edges (s : Nat) (z : Tile) : Nat := {pick(0,M-1,'e')}\n"
(q/'Data.lean').write_text(f'''import Packed569
namespace Price558.G569
set_option maxHeartbeats 120000000
set_option maxRecDepth 100000
{defs}def cert : Packed569.Cert where
  a := {a}
  b := {b}
  cap := {B}
  init := {shift}
  size := {N}
  nodes := nodes
  edges := edges
  forbidden := {liststr(liststr(enc(w)) for w in fs)}
  block := [{','.join(f"({len(w)},{key(w)})" for w in fs)}]
def rowAt (i : Nat) (z : Tile) : Bool :=
  if i < cert.size then Packed569.ok cert i z else true
def capAt (i : Nat) : Bool :=
  decide ((Packed569.get cert i).pot ≤ cert.cap+cert.init)
theorem sizeEq : cert.size = {N} := by rfl
end Price558.G569
''')
[f.unlink() for f in q.glob("P*.lean")]
page=48;K=(N+page-1)//page
for j in range(K):
 (q/f'P{j}.lean').write_text(f'''import graph569.Data
namespace Price558.G569
set_option maxHeartbeats 150000000
set_option maxRecDepth 100000
theorem page{j} : ∀ (x : Fin {page}) (z : Tile), rowAt ({page*j}+x.val) z = true := by decide +kernel
theorem cpage{j} : ∀ (x : Fin {page}), capAt ({page*j}+x.val) = true := by decide +kernel
end Price558.G569
''')
def cases(i,j,indent,var,cap):
 s=' '*indent
 if i==j:
  idx=f'{i*page}'
  line=f'have h := {"cpage" if cap else "page"}{i} ⟨s - {idx}, by omega⟩'+('' if cap else ' z')
  end='simpa only [capAt, he, decide_eq_true_eq, Packed569.capAt] using h' if cap else 'simpa only [rowAt, he, if_pos hs] using h'
  return f'{s}{line}\n{s}have he : {idx}+(s-{idx})=s := by omega\n{s}{end}\n'
 k=(i+j)//2;t=f'{(k+1)*page}'
 l=cases(i,k,indent+2,var,cap);r=cases(k+1,j,indent+2,var,cap)
 return f'{s}by_cases hk{k} : s < {t}\n{s}· '+l.lstrip()+f'{s}· '+r.lstrip()
(p/'Graph569.lean').write_text(''.join(f'import graph569.P{j}\n' for j in range(K))+'''namespace Price558.G569
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
theorem allRows (s : Nat) (hs : s < cert.size) (z : Tile) : Packed569.ok cert s z = true := by
  have hh := hs
  rw [sizeEq] at hh
'''+cases(0,K-1,2,'z',False)+'''theorem capOk (s : Nat) (hs : s < cert.size) : Packed569.capAt cert s := by
  have hh := hs
  rw [sizeEq] at hh
'''+cases(0,K-1,2,'s',True)+f'''theorem bound (xs : List Tile) (h : ∀ w ∈ cert.forbidden, ¬ w <:+: xs) :
    {a}*xs.length ≤ {b}*losses xs+{B} :=
  Packed569.sound cert (by decide) ⟨by rfl,by rfl,by rfl⟩ (by decide +kernel) allRows capOk xs h
#print axioms bound
end Price558.G569
''')
print(N,shift,K,len((q/'Data.lean').read_bytes()))
