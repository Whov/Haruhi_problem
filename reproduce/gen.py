import json,pathlib
b=pathlib.Path("b")
G=[0,16,14,15,2,1]+[i-3 for i in range(6,17)]
def R(i):return i if i<=1 else 16 if i==2 else i-1
def runs(t):return [(53-(t==1),True),(3-(t==2),True)]
def raw(rs,i):
 for k,v in rs[::-1]:
  if v:i=G[R(i)]
  for _ in range(k):i=G[i]
 return i
f=b/"Fast569.lean";s=f.read_text()
rows=[[raw(runs(t),i) for i in range(17)] for t in range(4)]
x="#["+",".join("#"+str(r) for r in rows)+"]"
if "def data :" not in s: s=s.replace("def tab (t",f"def data : Array (Array (Fin 17)) := {x}\ndef tab (t").replace("⟨raw 16 (tile 5 t.val) i.val % 17, Nat.mod_lt _ (by decide)⟩","data[t.val]![i.val]!")
f.write_text(s)
show=lambda rs:"["+",".join(f"({k},{str(v).lower()})" for k,v in rs)+"]"
for no,cut in enumerate(json.load(open("d/new17.json"))["cuts"]):
 ts=list(map("EXYO".index,cut['pattern']))
 rs=[p for t in ts for p in runs(t)]
 out=f"""import Fast569
namespace Chart558.Repeat569_{no}
open Fast569
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
def ts : List (Fin 4) := {ts}
def word : List Nat := ts.map Fin.val
def rs : List (Nat × Bool) := ts.flatMap (fun t => tile 5 t.val)
"""
 for j,key in enumerate(('first','second')):
  r,o,z,bit=cut[key]; pos=0
  for a,(k,v) in enumerate(rs):
   if r<pos+k+v:break
   pos+=k+v
  p=r-pos; assert bool(bit)==(p==k)
  cap=ts[:a//2]; remain=rs[a//2*2:a]; new=remain+[(p,False)]
  col=[raw(new, i) for i in range(17)]
  out+=f"""
def ts{j} : List (Fin 4) := {cap}
def head{j} : List (Nat × Bool) := ts{j}.flatMap (fun t => tile 5 t.val)
def pre{j} : List (Nat × Bool) := head{j} ++ {show(remain)}
def part{j} : List (Nat × Bool) := pre{j} ++ [({p},false)]
def last{j} : Nat × Bool := ({k},{str(v).lower()})
def post{j} : List (Nat × Bool) := {show(rs[a+1:])}
theorem shape{j} : rs = pre{j} ++ last{j} :: post{j} := by decide +kernel
theorem length{j} : {r} = count pre{j} + {p} := by decide +kernel
theorem pref{j} : (rs.flatMap expand).take {r} = part{j}.flatMap expand :=
  take_cert rs pre{j} post{j} last{j} {r} {p} shape{j} (by decide) length{j}
theorem bit{j} : (rs.flatMap expand)[{r}]? = some {str(bool(bit)).lower()} := by
  exact bit_cert rs pre{j} post{j} last{j} {r} {p} shape{j} length{j} (by decide)
def init{j} (i : Fin 17) : Fin 17 := (#({col}) : Array (Fin 17))[index 16 {o} {z} i.val]!
theorem initOK{j} : ∀ i : Fin 17, raw 16 {show(new)} (index 16 {o} {z} i.val) = (init{j} i).val := by decide +kernel
theorem eval{j} (i : Fin 17) : raw 16 part{j} (index 16 {o} {z} i.val) = (fast ts{j} (init{j} i)).val := by
  simp only [part{j},pre{j},List.append_assoc]
  change raw 16 (head{j} ++ {show(new)}) _ = _
  rw [raw_append,initOK{j}]
  exact fast_ok _ _
""".replace("#("+str(col)+")","#"+str(col))
 a,oa,sa,u=cut['first'];r,ob,sb,v=cut['second']
 bo=lambda a:str(bool(a)).lower()
 out+=f"""
theorem small_eq : ∀ i : Fin 17, (fast ts0 (init0 i)).val = (fast ts1 (init1 i)).val := by decide +kernel
theorem ord : rowCost 14 part0 + {oa} < rowCost 14 part1 + {ob} := by decide +kernel
theorem bare_ex : ¬ Clean 16 (rs.flatMap expand) :=
  excluded 16 _ {a} {r} {oa} {ob} {sa} {sb} {bo(u)} {bo(v)} part0 part1 pref0 pref1 bit0 bit1
      (by decide) (by decide) ord (fun i => (eval0 i).trans ((small_eq i).trans (eval1 i).symm))
theorem local_exclusion (last : Bool) : ¬ Clean 16 ((program 5 word last).flatMap expand) := by
  rw [render]
  apply fun h => bare_ex (clean_prefix _ _ _ h)
#print axioms local_exclusion
end Chart558.Repeat569_{no}
"""
 (b/f"Repeat569_{no}.lean").write_text(out)
