import ShanDenseForceFourLedger


namespace ShanDenseSemantics

def pairUsedB (H : List Mask) (p q : Label) : Bool :=
  H.any (fun e => e.testBit p.val && e.testBit q.val)

theorem pairUsedB_eq_true {H : List Mask} {p q : Label} :
    pairUsedB H p q = true ↔ ∃ e ∈ H, bit e p ∧ bit e q := by
  simp [pairUsedB,bit,Bool.and_eq_true]

theorem pairUsedB_symm (H : List Mask) (p q : Label) :
    pairUsedB H p q = pairUsedB H q p := by
  simp [pairUsedB,Bool.and_comm]

def otherLabels (p : Label) : List Label := (List.finRange 14).erase p
def leaveNeighbors (H : List Mask) (p : Label) : List Label :=
  (otherLabels p).filter (fun q => !pairUsedB H p q)
def usedNeighbors (H : List Mask) (p : Label) : List Label :=
  (otherLabels p).filter (fun q => pairUsedB H p q)
def leaveDegree (H : List Mask) (p : Label) : Nat := (leaveNeighbors H p).length

theorem mem_otherLabels {p q : Label} : q ∈ otherLabels p ↔ q ≠ p := by
  unfold otherLabels
  rw [(List.nodup_finRange 14).mem_erase_iff]
  simp [List.mem_finRange]

theorem otherLabels_len (p : Label) : (otherLabels p).length = 13 := by
  unfold otherLabels
  rw [List.length_erase_of_mem (List.mem_finRange p),List.length_finRange]

theorem mem_leaveNeighbors {H : List Mask} {p q : Label} :
    q ∈ leaveNeighbors H p ↔ q ≠ p ∧ pairUsedB H p q = false := by
  simp [leaveNeighbors,List.mem_filter,mem_otherLabels]

theorem mem_usedNeighbors {H : List Mask} {p q : Label} :
    q ∈ usedNeighbors H p ↔ q ≠ p ∧ pairUsedB H p q = true := by
  simp [usedNeighbors,List.mem_filter,mem_otherLabels]

theorem leave_adj_symm {H : List Mask} {p q : Label} :
    q ∈ leaveNeighbors H p ↔ p ∈ leaveNeighbors H q := by
  simp [mem_leaveNeighbors, pairUsedB_symm H q p, ne_comm]

theorem usedNeighbors_degree {H : List Mask} (htr : ∀ t ∈ H, triple t)
    (hl : Linear H) (hN : H.Nodup) (p : Label) :
    (usedNeighbors H p).length = 2*labelDegree H p := by
  let E := H.filter (fun e => e.testBit p.val)
  have hE (t : Mask) (ht : t ∈ E) : t ∈ H ∧ bit t p := List.mem_filter.mp ht
  have hEn : E.Nodup := hN.filter _
  have hEl : Linear E := fun e he f hf hne => hl e (hE e he).1 f (hE f hf).1 hne
  have hEc : ∀ e ∈ E, bit e p := fun e he => (hE e he).2
  have hLeavesN := starLeaves_nodup hEn hEl hEc
  have hLeavesLen := starLeaves_length (fun e he => htr e (hE e he).1) hEc
  have hUsedN : (usedNeighbors H p).Nodup :=
    (((List.nodup_finRange 14).erase p).filter _)
  have hPerm : (usedNeighbors H p).Perm (starLeaves p E) := by
    apply (List.perm_ext_iff_of_nodup hUsedN hLeavesN).mpr
    intro q
    rw [mem_usedNeighbors,pairUsedB_eq_true,mem_starLeaves]
    constructor
    · rintro ⟨hne,e,he,hw,hq⟩
      exact ⟨e,List.mem_filter.mpr ⟨he,hw⟩,hq,hne⟩
    · rintro ⟨e,he,hq,hne⟩
      exact ⟨hne,e,(hE e he).1,(hE e he).2,hq⟩
  exact hPerm.length_eq.trans hLeavesLen

theorem leaveDegree_eq {H : List Mask} (htr : ∀ t ∈ H, triple t)
    (hl : Linear H) (hN : H.Nodup) (p : Label) :
    leaveDegree H p = 13-2*labelDegree H p := by
  have h := List.length_eq_countP_add_countP (pairUsedB H p) (l := otherLabels p)
  have hSum : (otherLabels p).length = (usedNeighbors H p).length + leaveDegree H p := by
    simpa [List.countP_eq_length_filter,usedNeighbors,leaveDegree,leaveNeighbors] using h
  rw [otherLabels_len, usedNeighbors_degree htr hl hN] at hSum
  omega

def higherLeave (H : List Mask) (p : Label) : List Label :=
  (leaveNeighbors H p).filter (fun q => decide (labelDegree H p < labelDegree H q))

def energyAt (H : List Mask) (p : Label) : Nat :=
  ((higherLeave H p).map (fun q => (labelDegree H q - labelDegree H p)^2)).sum

def leaveEnergy (H : List Mask) : Nat :=
  ((List.finRange 14).map (energyAt H)).sum

def leaveTriangles (H : List Mask) : Nat :=
  ((List.finRange 14).flatMap fun i =>
    (List.finRange 14).flatMap fun j =>
      (List.finRange 14).filter fun k =>
        decide (i.val < j.val ∧ j.val < k.val) &&
        (!pairUsedB H i j && !pairUsedB H i k && !pairUsedB H j k)).length

private theorem nat_sum_map_ge_constant {α : Type} {V : List α} {f : α → Nat} {k : Nat}
    (h : ∀ x ∈ V, k ≤ f x) : k*V.length ≤ (V.map f).sum := by
  induction V with
  | nil => simp
  | cons x xs ih =>
      have hHead := h x (by simp)
      have hTail := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.mul_succ]
      omega

private theorem nat_sum_map_mono_sublist {α : Type} {A B : List α} {f : α → Nat}
    (h : A.Sublist B) : (A.map f).sum ≤ (B.map f).sum := by
  induction h with
  | slnil => simp
  | cons a _ ih =>
      simp only [List.map_cons,List.sum_cons]
      omega
  | cons_cons a _ ih =>
      simp only [List.map_cons,List.sum_cons]
      omega

theorem leave_energy_a4 {H : List Mask} (htr : ∀ t ∈ H, triple t)
    (hl : Linear H) (hN : H.Nodup) (hMin : MinDegree H)
    (h4 : degreeProfileCount H 4 = 4) : 8 ≤ leaveEnergy H := by
  let low := (List.finRange 14).filter (fun p => labelDegree H p == 4)
  have hLowMem (p : Label) : p ∈ low ↔ labelDegree H p = 4 := by
    simp [low,List.mem_finRange]
  have hLowN : low.Nodup := (List.nodup_finRange 14).filter _
  have hLowLen : low.length = 4 := by
    simpa [degreeProfileCount, List.countP_eq_length_filter,low] using h4
  have hEach : ∀ p ∈ low, 2 ≤ energyAt H p := by
    intro p hp
    have hdp := (hLowMem p).mp hp
    let L := leaveNeighbors H p
    let same := L.filter (fun q => decide (labelDegree H q ≤ labelDegree H p))
    have hL5 : L.length = 5 := by
      change leaveDegree H p = 5
      rw [leaveDegree_eq htr hl hN,hdp]
    have hSameSub : same ⊆ low.erase p := by
      intro q hq
      obtain ⟨hqL,hqLe⟩ := List.mem_filter.mp hq
      have hne := (mem_leaveNeighbors.mp hqL).1
      have hdq₁ := hMin q
      change 4 ≤ labelDegree H q at hdq₁
      have hdq₂ : labelDegree H q ≤ labelDegree H p := of_decide_eq_true hqLe
      exact hLowN.mem_erase_iff.mpr ⟨hne,(hLowMem q).mpr (by omega)⟩
    have hSameN : same.Nodup := (((List.nodup_finRange 14).erase p).filter _).filter _
    have hSameLen := hSameN.length_le_of_subset hSameSub
    rw [List.length_erase_of_mem hp,hLowLen] at hSameLen
    have hSum := List.length_eq_countP_add_countP (fun q => decide (labelDegree H p < labelDegree H q)) (l:=L)
    have hParts : L.length = (higherLeave H p).length + same.length := by
      simpa [List.countP_eq_length_filter,higherLeave,same,L] using hSum
    have hHigh : 2 ≤ (higherLeave H p).length := by omega
    have hpSum : 1*(higherLeave H p).length ≤ energyAt H p := by
      unfold energyAt
      apply nat_sum_map_ge_constant
      intro q hq
      have hh : labelDegree H p < labelDegree H q :=
        of_decide_eq_true (List.mem_filter.mp hq).2
      exact Nat.pow_pos (by omega)
    omega
  have h1 := nat_sum_map_ge_constant hEach
  rw [hLowLen] at h1
  have h2 : (low.map (energyAt H)).sum ≤ leaveEnergy H := by
    exact nat_sum_map_mono_sublist List.filter_sublist
  omega

theorem force_four_of_verified_moment_and_corrections {H : List Mask}
    (hm : H.length = 24 ∨ H.length = 25) (htr : ∀ t ∈ H, triple t)
    (hl : Linear H) (hN : H.Nodup) (hMin : MinDegree H)
    (hMoment : 2*remainderScore H =
      scaledMomentBase H.length (degreeProfileCount H 4) (degreeProfileCount H 5)
        (degreeProfileCount H 6) + 3*(leaveEnergy H : Int)+6*(leaveTriangles H : Int))
    (h5 : degreeProfileCount H 4=5 → 22≤leaveEnergy H+2*leaveTriangles H)
    (h6 : degreeProfileCount H 4=6 → 40≤leaveEnergy H+2*leaveTriangles H) :
    ∃ a ∈ H, ∃ b ∈ H, disjoint a b ∧ 4 ≤ (residue H a b).length := by
  obtain ⟨hC,hD⟩ := ambient_degree_profile htr hl hN hMin
  have hP := signed_scaled_moment_positive hm hC hD (leave_energy_a4 htr hl hN hMin) h5 h6
  rw [← hMoment] at hP
  exact exists_large_residue_of_positive_score (by omega)

#print axioms usedNeighbors_degree
#print axioms leaveDegree_eq
#print axioms leave_energy_a4
#print axioms force_four_of_verified_moment_and_corrections
end ShanDenseSemantics
