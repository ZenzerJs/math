import ShanDenseResidueUpperSeven


namespace ShanDenseSemantics

theorem ambient_degree_le_six {H : List Mask} (htr : ∀ t ∈ H, triple t) (hl : Linear H)
    (hN : H.Nodup) (p : Label) : labelDegree H p ≤ 6 := by
  let E := H.filter (fun t => t.testBit p.val)
  have hE (t : Mask) (ht : t ∈ E) : t ∈ H ∧ bit t p := List.mem_filter.mp ht
  have hEn : E.Nodup := hN.filter _
  have hEl : Linear E := fun e he f hf hne => hl e (hE e he).1 f (hE f hf).1 hne
  have hEc : ∀ e ∈ E, bit e p := fun e he => (hE e he).2
  have hNleaf := starLeaves_nodup hEn hEl hEc
  have hLleaf := starLeaves_length (fun e he => htr e (hE e he).1) hEc
  have hp : p ∉ starLeaves p E := by
    intro hp
    obtain ⟨_,_,_,h⟩ := mem_starLeaves.mp hp
    exact h rfl
  have hn : (p::starLeaves p E).Nodup := List.nodup_cons.mpr ⟨hp,hNleaf⟩
  have hsub : p::starLeaves p E ⊆ List.finRange 14 := by
    intro i _
    exact List.mem_finRange i
  have hlen := hn.length_le_of_subset hsub
  rw [List.length_cons,hLleaf,List.length_finRange] at hlen
  change E.length ≤ 6
  omega

def degreeProfileCount (H : List Mask) (n : Nat) : Nat :=
  (List.finRange 14).countP (fun p => labelDegree H p == n)

private theorem profile_456_list {L : List Nat} (h : ∀ d ∈ L, 4 ≤ d ∧ d ≤ 6) :
    L.count 4 + L.count 5 + L.count 6 = L.length ∧
    4*L.count 4 + 5*L.count 5 + 6*L.count 6 = L.sum := by
  induction L with
  | nil => simp
  | cons d ds ih =>
      have hd := h d (by simp)
      obtain ⟨ha,hb⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
      have hh : d = 4 ∨ d = 5 ∨ d = 6 := by omega
      rcases hh with rfl | rfl | rfl <;> simp <;> omega

theorem ambient_degree_profile {H : List Mask} (htr : ∀ t ∈ H, triple t) (hl : Linear H)
    (hN : H.Nodup) (hMin : MinDegree H) :
    degreeProfileCount H 4 + degreeProfileCount H 5 + degreeProfileCount H 6 = 14 ∧
    4*degreeProfileCount H 4 + 5*degreeProfileCount H 5 + 6*degreeProfileCount H 6 = 3*H.length := by
  let L := (List.finRange 14).map (labelDegree H)
  have hL : ∀ d ∈ L, 4 ≤ d ∧ d ≤ 6 := by
    intro d hd
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hd
    exact ⟨hMin p,ambient_degree_le_six htr hl hN p⟩
  have hp := profile_456_list hL
  have hSum : L.sum = 3*H.length := by
    change ((List.finRange 14).map (labelDegree H)).sum = _
    rw [incidence_transpose]
    apply sum_map_constant_nat
    exact fun e he => (htr e he).2
  have hCount (d : Nat) : L.count d = degreeProfileCount H d := by
    simp [L,degreeProfileCount,List.count_eq_countP,List.countP_map,Function.comp_def]
  rw [hCount,hCount,hCount,hSum] at hp
  simpa [L] using hp

def disjointPairs (H : List Mask) : List (Mask × Mask) :=
  H.flatMap fun a => (H.filter (fun b => decide (a < b) && disjointB a b)).map (fun b => (a,b))

theorem mem_disjointPairs {H : List Mask} {a b : Mask} :
    (a,b) ∈ disjointPairs H ↔ a ∈ H ∧ b ∈ H ∧ a < b ∧ disjoint a b := by
  unfold disjointPairs
  constructor
  · intro h
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp h
    obtain ⟨y,hy,h⟩ := List.mem_map.mp h
    rcases Prod.mk.inj h with ⟨hx',hy'⟩
    subst x
    subst y
    obtain ⟨hy,hb⟩ := List.mem_filter.mp hy
    obtain ⟨hlt,hd⟩ := Bool.and_eq_true_iff.mp hb
    exact ⟨hx,hy,of_decide_eq_true hlt,disjointB_eq_true.mp hd⟩
  · rintro ⟨ha,hb,hab,hd⟩
    exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,
      List.mem_filter.mpr ⟨hb,Bool.and_eq_true_iff.mpr ⟨decide_eq_true hab,disjointB_eq_true.mpr hd⟩⟩,rfl⟩⟩

def remainderScore (H : List Mask) : Int :=
  ((disjointPairs H).map (fun p => ((residue H p.1 p.2).length : Int))).sum
    - 3*((disjointPairs H).length : Int)

theorem exists_large_residue_of_positive_score {H : List Mask}
    (hscore : 0 < remainderScore H) :
    ∃ a ∈ H, ∃ b ∈ H, disjoint a b ∧ 4 ≤ (residue H a b).length := by
  classical
  by_cases h : ∃ a ∈ H, ∃ b ∈ H, disjoint a b ∧ 4 ≤ (residue H a b).length
  · exact h
  exfalso
  let pairs := disjointPairs H
  have hBound (p : Mask × Mask) (hp : p ∈ pairs) : ((residue H p.1 p.2).length : Int) ≤ 3 := by
    rcases p with ⟨a,b⟩
    obtain ⟨ha,hb,_,hd⟩ := mem_disjointPairs.mp hp
    by_cases hn : 4 ≤ (residue H a b).length
    · exact False.elim (h ⟨a,ha,b,hb,hd,hn⟩)
    · change ((residue H a b).length : Int) ≤ 3
      omega
  have sumBound {α : Type} (L : List α) (f : α → Int)
      (hb : ∀ t ∈ L, f t ≤ 3) : (L.map f).sum ≤ 3*(L.length : Int) := by
    induction L with
    | nil => simp
    | cons x xs ih =>
      have hhead := hb x (by simp)
      have htail := ih (fun t ht => hb t (List.mem_cons_of_mem _ ht))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_succ]
      omega
  have hs := sumBound pairs (fun p => ((residue H p.1 p.2).length : Int)) hBound
  change 0 < ((pairs.map (fun p => ((residue H p.1 p.2).length : Int))).sum -
    3*(pairs.length : Int)) at hscore
  omega

def scaledMomentBase (m a b c : Nat) : Int :=
  let M : Int := m
  let A : Int := a
  let B : Int := b
  let C : Int := c
  let s₂ := 16*A+25*B+36*C
  let s₃ := 64*A+125*B+216*C
  let ds := 80*A+75*B+36*C
  let d := 20*A+15*B+6*C
  (M+10)*(M*(M+2)-s₂) - 2*(M+3)*s₂ + 2*s₃ + 18*M*M - 3*ds + 4*d - 24*(91-3*M)

theorem scaledBase_24 :
    ∀ a : Fin 7, scaledMomentBase 24 a.val (12-2*a.val) (2+a.val) =
       ([108,78,48,18,-12,-42,-72] : List Int)[a.val]! := by decide +kernel

theorem scaledBase_25 :
    ∀ a : Fin 5, scaledMomentBase 25 a.val (9-2*a.val) (5+a.val) =
       ([141,105,69,33,-3] : List Int)[a.val]! := by decide +kernel

theorem signed_scaled_moment_positive {m a b c E T : Nat}
    (hm : m = 24 ∨ m = 25) (hcount : a+b+c=14) (hdegs : 4*a+5*b+6*c=3*m)
    (h4 : a=4 → 8≤E) (h5 : a=5 → 22≤E+2*T) (h6 : a=6 → 40≤E+2*T) :
    0 < scaledMomentBase m a b c + 3*(E : Int)+6*(T : Int) := by
  rcases hm with rfl | rfl
  · have ha : a < 7 := by omega
    have hb : b = 12-2*a := by omega
    have hc : c = 2+a := by omega
    rw [hb,hc,scaledBase_24 ⟨a,ha⟩]
    change 0 < ([108,78,48,18,-12,-42,-72] : List Int)[a]! + 3*(E : Int)+6*(T : Int)
    have casesA : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
    rcases casesA with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp at h4 h5 h6 ⊢ <;> omega
  · have ha : a < 5 := by omega
    have hb : b = 9-2*a := by omega
    have hc : c = 5+a := by omega
    rw [hb,hc,scaledBase_25 ⟨a,ha⟩]
    change 0 < ([141,105,69,33,-3] : List Int)[a]! + 3*(E : Int)+6*(T : Int)
    have casesA : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 := by omega
    rcases casesA with rfl | rfl | rfl | rfl | rfl
    all_goals simp at h4 ⊢ <;> omega

#print axioms ambient_degree_profile
#print axioms exists_large_residue_of_positive_score
#print axioms signed_scaled_moment_positive
end ShanDenseSemantics
