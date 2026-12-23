import ShanDenseTriangleCorrections

namespace ShanDenseSemantics

def edgeDegreeSum (H : List Mask) (a : Mask) : Nat :=
  ((support a).map (labelDegree H)).sum

def degreeSquareSum (H : List Mask) : Nat :=
  ((List.finRange 14).map (fun p => (labelDegree H p)^2)).sum

def commonCount (a b : Mask) : Nat :=
  ((support a).filter (fun p => b.testBit p.val)).length

theorem commonCount_self {a : Mask} (ha : triple a) : commonCount a a = 3 := by
  unfold commonCount
  rw [List.filter_eq_self.mpr (fun p hp => mem_support.mp hp),ha.2]

theorem commonCount_of_disjoint {a b : Mask} (ha : triple a) (hd : disjoint a b) :
    commonCount a b = 0 := by
  unfold commonCount
  have he : (support a).filter (fun p => b.testBit p.val) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p hp
    obtain ⟨hpA,hpB⟩ := List.mem_filter.mp hp
    exact no_common_of_disjoint ha.1 hd (mem_support.mp hpA) hpB
  rw [he]
  rfl

theorem commonCount_of_linear_nondisjoint {a b : Mask} (ha : triple a)
    (hLin : oneCommon a b) (hd : ¬ disjoint a b) : commonCount a b = 1 := by
  let I := (support a).filter (fun p => b.testBit p.val)
  have hn : I.Nodup := ((List.nodup_finRange 14).filter _).filter _
  have hi (p : Label) (hp : p ∈ I) : bit a p ∧ bit b p := by
    obtain ⟨h₁,h₂⟩ := List.mem_filter.mp hp
    exact ⟨mem_support.mp h₁,h₂⟩
  have hu := nodup_length_le_one_of_equal hn (fun p hp q hq => hLin p q
    (hi p hp).1 (hi p hp).2 (hi q hq).1 (hi q hq).2)
  obtain ⟨p,hpA,hpB⟩ := common_label_of_not_disjoint ha.1 hd
  have hm : p ∈ I := List.mem_filter.mpr ⟨mem_support.mpr hpA,hpB⟩
  have hp : 0 < I.length := List.length_pos_of_mem hm
  change I.length = 1
  omega

theorem sum_map_nat_perm {α : Type} {A B : List α} (p : A.Perm B) (f : α → Nat) :
    (A.map f).sum = (B.map f).sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.map_cons,List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem edgeDegreeSum_eq_common {H : List Mask} {a : Mask} :
    edgeDegreeSum H a = (H.map (commonCount a)).sum := by
  unfold edgeDegreeSum
  rw [incidence_transpose]
  rfl

theorem sum_common_other {H E : List Mask} {a : Mask} (ha : triple a) (haH : a ∈ H)
    (hl : Linear H) (hEH : E ⊆ H) (hne : a ∉ E) :
    (E.map (commonCount a)).sum + E.countP (disjointB a) = E.length := by
  induction E with
  | nil => rfl
  | cons b E ih =>
      have hbH := hEH (by simp : b ∈ b :: E)
      have htail := ih (fun x hx => hEH (List.mem_cons_of_mem _ hx))
        (fun h => hne (List.mem_cons_of_mem _ h))
      have hab : a ≠ b := fun h => hne (by simp [h])
      cases hdis : disjointB a b with
      | true =>
          have hzero := commonCount_of_disjoint ha (disjointB_eq_true.mp hdis)
          simp only [List.map_cons,List.sum_cons,List.countP_cons,hdis,ite_true,hzero,Nat.zero_add,List.length_cons]
          omega
      | false =>
          have hnd : ¬ disjoint a b := fun hh => by
            have := disjointB_eq_true.mpr hh
            simp [hdis] at this
          have hone := commonCount_of_linear_nondisjoint ha (hl a haH b hbH hab) hnd
          simp only [List.map_cons,List.sum_cons,List.countP_cons,hdis,Bool.false_eq_true,
            ite_false,hone,List.length_cons]
          omega

theorem single_edge_disjoint_identity {H : List Mask} {a : Mask}
    (htr : ∀ t ∈ H, triple t) (hl : Linear H) (hN : H.Nodup) (ha : a ∈ H) :
    edgeDegreeSum H a + H.countP (disjointB a) = H.length + 2 := by
  let E := H.erase a
  have hperm : (a :: E).Perm H := (List.perm_cons_erase ha).symm
  have hnot : a ∉ E := by
    intro h
    exact ((hN.mem_erase_iff).mp h).1 rfl
  have htail := sum_common_other (htr a ha) ha hl (fun x hx => (hN.mem_erase_iff.mp hx).2) hnot
  have hD : disjointB a a = false := Bool.eq_false_iff.mpr (fun he =>
    not_disjoint_self (triple_nonzero (htr a ha)) (disjointB_eq_true.mp he))
  have hsum := sum_map_nat_perm hperm (commonCount a)
  have hcount := hperm.countP_eq (disjointB a)
  have hlen := hperm.length_eq
  rw [edgeDegreeSum_eq_common,← hsum,← hcount,← hlen]
  simp only [List.map_cons,List.sum_cons,commonCount_self (htr a ha),List.countP_cons,hD,
    Bool.false_eq_true,ite_false,List.length_cons]
  change (E.map (commonCount a)).sum + E.countP (disjointB a) = E.length at htail
  change 3 + (E.map (commonCount a)).sum + E.countP (disjointB a) = E.length + 1 + 2
  omega

#print axioms single_edge_disjoint_identity
end ShanDenseSemantics


namespace ShanDenseSemantics

theorem sum_map_add_nat_moment {α : Type} (L : List α) (f g : α → Nat) :
    (L.map (fun x => f x + g x)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.map_cons,List.sum_cons,ih]; omega

theorem sum_map_mul_nat_moment {α : Type} (L : List α) (f : α → Nat) (k : Nat) :
    (L.map (fun x => k*f x)).sum = k*(L.map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih,Nat.mul_add]

theorem sum_filter_if_nat_moment {α : Type} (L : List α) (c : α → Bool) (f : α → Nat) :
    ((L.filter c).map f).sum = (L.map (fun x => if c x then f x else 0)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => cases h : c a <;> simp [h,ih]

theorem sum_map_transpose_nat_moment {α β : Type} (A : List α) (B : List β) (f : α → β → Nat) :
    (A.map (fun a => (B.map (f a)).sum)).sum =
      (B.map (fun b => (A.map (fun a => f a b)).sum)).sum := by
  induction A with
  | nil =>
      simp only [List.map_nil,List.sum_nil]
      induction B with
      | nil => rfl
      | cons b bs ih => simpa using ih
  | cons a A ih =>
      simp only [List.map_cons,List.sum_cons]
      rw [ih, sum_map_add_nat_moment]

theorem sum_weighted_bools {α : Type} (L : List α) (c : α → Bool) (k : Nat) :
    (L.map (fun x => if c x then k else 0)).sum = k*L.countP c := by
  induction L with
  | nil => simp
  | cons a L ih => cases h : c a <;> simp [h,ih,Nat.mul_add,Nat.add_comm]

theorem sum_edgeDegreeSum_eq_squares (H : List Mask) :
    (H.map (edgeDegreeSum H)).sum = degreeSquareSum H := by
  change (H.map (fun a => ((support a).map (labelDegree H)).sum)).sum = _
  simp only [support,sum_filter_if_nat_moment]
  rw [sum_map_transpose_nat_moment]
  unfold degreeSquareSum
  congr 1
  apply List.map_congr_left
  intro p _
  rw [sum_weighted_bools]
  simp [labelDegree,List.countP_eq_length_filter,Nat.pow_succ]

theorem sum_ordered_disjoint_eq_double (H : List Mask)
    (htr : ∀ t ∈ H, triple t) :
    (H.map (fun a => H.countP (disjointB a))).sum = 2*(disjointPairs H).length := by
  let f : Mask → Mask → Bool := fun a b => decide (a < b) && disjointB a b
  let g : Mask → Mask → Bool := fun a b => decide (b < a) && disjointB a b
  have hsum (a : Mask) (ha : a ∈ H) :
      H.countP (disjointB a) = H.countP (f a) + H.countP (g a) := by
    have hh (L : List Mask) (hL : L ⊆ H) :
        L.countP (disjointB a) = L.countP (f a) + L.countP (g a) := by
      induction L with
      | nil => rfl
      | cons b L ih =>
          have htail := ih (fun x hx => hL (List.mem_cons_of_mem _ hx))
          rcases Nat.lt_trichotomy a b with hab | rfl | hba
          · have hab' : a < b := hab
            have hba : ¬ b < a := Nat.not_lt_of_ge (Nat.le_of_lt hab')
            simp only [List.countP_cons]
            have hfa : f a b = disjointB a b := by simp [f,hab]
            have hga : g a b = false := by simp [g,hba]
            rw [hfa,hga]
            cases hd : disjointB a b <;> simp <;> omega
          · have hd : disjointB a a = false := Bool.eq_false_iff.mpr (fun he =>
              not_disjoint_self (triple_nonzero (htr a ha)) (disjointB_eq_true.mp he))
            simp [f,g,hd] at htail ⊢
            exact htail
          · have hba' : b < a := hba
            have hab : ¬ a < b := Nat.not_lt_of_ge (Nat.le_of_lt hba')
            simp only [List.countP_cons]
            have hfa : f a b = false := by simp [f,hab]
            have hga : g a b = disjointB a b := by simp [g,hba]
            rw [hfa,hga]
            cases hd : disjointB a b <;> simp <;> omega
    exact hh H (fun _ => id)
  have hf : (H.map (fun a => H.countP (f a))).sum = (disjointPairs H).length := by
    unfold disjointPairs
    simp [f,List.length_flatMap,List.countP_eq_length_filter]
  have hg : (H.map (fun a => H.countP (g a))).sum = (H.map (fun a => H.countP (f a))).sum := by
    rw [countP_transpose]
    have hfun : (fun b : Mask => H.countP (fun a => g a b)) = (fun a : Mask => H.countP (f a)) := by
      funext b
      congr 1
      funext a
      simp [f,g,disjointB,Nat.and_comm a b]
    rw [hfun]
  have hmaps : H.map (fun a => H.countP (disjointB a)) =
      H.map (fun a => H.countP (f a) + H.countP (g a)) :=
    List.map_congr_left hsum
  rw [hmaps,sum_map_add_nat_moment,hg,hf]
  omega

theorem actual_disjoint_pairs_moment {H : List Mask} (htr : ∀ t ∈ H, triple t)
    (hl : Linear H) (hN : H.Nodup) :
    2*(disjointPairs H).length + degreeSquareSum H = H.length*(H.length+2) := by
  have hH :
      H.map (fun a => edgeDegreeSum H a + H.countP (disjointB a)) =
      H.map (fun _ => H.length + 2) :=
    List.map_congr_left (fun a ha => single_edge_disjoint_identity htr hl hN ha)
  have hh := congrArg List.sum hH
  rw [sum_map_add_nat_moment,sum_edgeDegreeSum_eq_squares,sum_ordered_disjoint_eq_double H htr] at hh
  have hR : (H.map (fun _ => H.length + 2)).sum = (H.length+2)*H.length :=
    sum_map_constant_nat (fun _ _ => rfl)
  rw [hR,Nat.mul_comm (H.length+2) H.length] at hh
  omega

#print axioms sum_edgeDegreeSum_eq_squares
#print axioms actual_disjoint_pairs_moment
end ShanDenseSemantics
