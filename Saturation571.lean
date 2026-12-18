import GapProof562
namespace Saturation571
open GapProof562
open Gap560 (NoDoubleHigh)

def tiles (x y : Nat) (k : Nat) : List Nat := (List.replicate k [x,y]).flatten
def words (a b u v : Nat) (k : Nat) : List Nat :=
  (List.replicate k ([u] ++ E a ++ [v] ++ E b)).flatten

theorem rest (k t : Nat) (r : Runs) : render r <:+: render (.more k t r) :=
  ⟨E k++[t],[],by simp [E,render,List.append_assoc]⟩

theorem shortTag (a b : Nat) (hab : a<b) (r : Runs) (k t : Nat)
    (ht : t=1 ∨ t=2) (av : Avoid d (a+1) (render (.more k t r))) :
    (k=b → head r=a → t=2) ∧ (k=a → head r=b → t=1) := by
  constructor
  · intro hk hr
    rcases ht with h | h
    · exact False.elim (av.2.1 (by simpa [X,h] using pair_hit k t r (a+1) a (by omega) (by omega)))
    · exact h
  · intro hk hr
    rcases ht with h | h
    · exact h
    · exact False.elim (av.2.2 (by simpa [Y,h] using pair_hit k t r a (a+1) (by omega) (by omega)))

theorem decodePrefix (a b u v : Nat) (tag : Nat → Nat → Nat → Prop)
    (ab : ∀ t, tag a b t → t=v) (ba : ∀ t, tag b a t → t=u) :
    ∀ q r tail, gaps r=b::tiles a b q++tail → good r →
    (∀ (k t : Nat) (s : Runs), good (.more k t s) → render (.more k t s) <:+: render r → tag k (head s) t) →
    E b ++ words a b u v q <+: render r := by
  intro q
  induction q with
  | zero =>
    intro r tail h _ _
    obtain ⟨xs,eq⟩ := head_gaps r
    rw [eq] at h
    have hh : head r=b := (List.cons.inj h).1
    obtain ⟨z,hz⟩ := head_prefix r
    exact ⟨z,by simpa [words,hh] using hz.symm⟩
  | succ q ih =>
    intro r tail h ok tags
    cases r with
    | last k => simp [gaps,tiles,List.replicate_succ] at h
    | more k t s =>
      cases s with
      | last j => simp [gaps,tiles,List.replicate_succ] at h
      | more j w s =>
        simp only [gaps,tiles,List.replicate_succ,List.flatten_cons,List.cons_append,
          List.nil_append,List.cons.injEq] at h
        obtain ⟨rfl,rfl,h⟩ := h
        obtain ⟨xs,eq⟩ := head_gaps s
        have hh : head s=k := (List.cons.inj (eq.symm.trans h)).1
        have ht : t=u := ba _ (tags _ _ _ ok List.infix_rfl)
        have hw : w=v := ab _ (by rw [←hh]; exact tags _ _ _ ok.2 (rest _ _ _))
        obtain ⟨z,hz⟩ := ih s tail h ok.2.2 (fun _ _ _ g f => tags _ _ _ g (f.trans ((rest _ _ _).trans (rest _ _ _))))
        refine ⟨z,?_⟩
        simp only [words,List.replicate_succ,List.flatten_cons,List.append_assoc]
        simp only [render]
        rw [←hz]
        simp [E,words,ht,hw,List.append_assoc]

theorem canTag (a b d : Nat) (hab : a<b) (r : Runs) (_ok : good r)
    (av : Avoid d (a+1) (render r)) :
    ∀ (k t : Nat) (s : Runs), good (.more k t s) →
      render (.more k t s) <:+: render r →
      (k=b → head s=a → t=2) ∧ (k=a → head s=b → t=1) :=
  fun k t s g f => shortTag a b hab s k t g.1 (avoid_factor av f)

theorem prefixAlt (a b d : Nat) (h : a<b) (q : Nat) (r : Runs) (z : List Nat)
    (gs : gaps r=b::tiles a b q++z) (ok : good r) (av : Avoid d (a+1) (render r)) :
    words a b 2 1 q <:+: render r := by
  obtain ⟨post,hp⟩ := decodePrefix a b 2 1
    (fun k j t => (k=b → j=a → t=2) ∧ (k=a → j=b → t=1))
    (fun _ ht => ht.2 rfl rfl) (fun _ ht => ht.1 rfl rfl) q r z gs ok (canTag a b d h r ok av)
  exact ⟨E b,post,by simpa [List.append_assoc] using hp⟩

theorem factorAlt (a b d : Nat) (h : a<b) (q : Nat) (r : Runs)
    (gs : (b::tiles a b q) <:+: gaps r) (ok : good r) (av : Avoid d (a+1) (render r)) :
    words a b 2 1 q <:+: render r := by
  obtain ⟨pre,z,eq⟩ := gs
  induction pre generalizing r with
  | nil =>
    exact prefixAlt a b d h q r z (by simpa using eq.symm) ok av
  | cons x pre ih =>
    cases r with
    | last k => simp [gaps] at eq
    | more k t s =>
      have hs : pre ++ (b::tiles a b q) ++ z=gaps s := (List.cons.inj eq).2
      have f := rest k t s
      exact (ih s ok.2 (avoid_factor av f) hs).trans f

theorem swing (a b q : Nat) : tiles b a (q+1)=b::tiles a b q++[a] := by
  induction q with
  | zero => rfl
  | succ q ih =>
    change b::a::tiles b a (q+1)=b::a::b::tiles a b q++[a]
    rw [ih]
    rfl

theorem fromTiles (a b d : Nat) (h : a<b) (q : Nat) (r : Runs)
    (gs : tiles a b (q+1) <:+: gaps r ∨ tiles b a (q+1) <:+: gaps r)
    (ok : good r) (av : Avoid d (a+1) (render r)) :
    words a b 2 1 q <:+: render r := by
  apply factorAlt a b d h q r _ ok av
  rcases gs with gs|gs
  · apply List.IsInfix.trans _ gs
    exact ⟨[a],[],by simp [tiles,List.replicate_succ]⟩
  · apply List.IsInfix.trans _ gs
    exact ⟨[],[a],by simp [swing]⟩

#print axioms fromTiles
end Saturation571
