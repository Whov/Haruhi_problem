import Portfolio558
namespace Chart558
theorem avoid_of_clean (g : Nat) (c : Price558.Cert)
    (ex : ∀ w ∈ c.forbidden, ∀ last, ¬ Clean (3*g+1) ((program g (w.map Fin.val) last).flatMap expand))
    (w : List Price558.Tile) (last : Bool)
    (h : Clean (3*g+1) ((program g (w.map Fin.val) last).flatMap expand)) :
    Price558.allowed c w := by
  intro mid hm hi
  obtain ⟨p,s,hs⟩ := hi
  have split : w.map Fin.val = p.map Fin.val ++ mid.map Fin.val ++ s.map Fin.val := by
    rw [←hs]
    simp [List.map_append]
  obtain ⟨bit,hbit⟩ := clean_factor (3*g+1) g _ _ _ _ last split h
  exact ex mid hm bit hbit

theorem density17 (w : List Price558.Tile) (last : Bool)
    (h : Clean 16 ((program 5 (w.map Fin.val) last).flatMap expand)) :
    7*w.length ≤ 202*Price558.losses w+217 :=
  Price558.G5.bound w (avoid_of_clean 5 _ Portfolio5.forbidden_excluded w last h)
theorem density20 (w : List Price558.Tile) (last : Bool)
    (h : Clean 19 ((program 6 (w.map Fin.val) last).flatMap expand)) :
    8*w.length ≤ 143*Price558.losses w+161 :=
  Price558.G6.bound w (avoid_of_clean 6 _ Portfolio6.forbidden_excluded w last h)
#print axioms density17
#print axioms density20
end Chart558
