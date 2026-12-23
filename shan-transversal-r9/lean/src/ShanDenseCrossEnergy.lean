import ShanDenseActualLeave


namespace ShanDenseSemantics

def degreeLabels (H : List Mask) (n : Nat) : List Label :=
  (List.finRange 14).filter (fun p => labelDegree H p == n)

theorem mem_degreeLabels {H : List Mask} {n : Nat} {p : Label} :
    p ∈ degreeLabels H n ↔ labelDegree H p = n := by
  simp [degreeLabels,List.mem_finRange]

theorem degreeLabels_len (H : List Mask) (n : Nat) :
    (degreeLabels H n).length = degreeProfileCount H n := by
  simp [degreeLabels,degreeProfileCount,List.countP_eq_length_filter]

def leaveAdjB (H : List Mask) (p q : Label) : Bool :=
  decide (q ≠ p) && !pairUsedB H p q

theorem leaveAdjB_true {H : List Mask} {p q : Label} :
    leaveAdjB H p q = true ↔ q ∈ leaveNeighbors H p := by
  simp [leaveAdjB,mem_leaveNeighbors,Bool.and_eq_true]

theorem leaveAdjB_comm (H : List Mask) (p q : Label) :
    leaveAdjB H p q = leaveAdjB H q p :=
  Bool.eq_iff_iff.mpr (leaveAdjB_true.trans (leave_adj_symm.trans leaveAdjB_true.symm))

def lowCrossCount (H : List Mask) : Nat :=
  ((degreeLabels H 4).map (fun p => (higherLeave H p).length)).sum

def lowMidCount (H : List Mask) : Nat :=
  ((degreeLabels H 4).map (fun p =>
    (degreeLabels H 5).countP (leaveAdjB H p))).sum

theorem countP_transpose {α β : Type} (A : List α) (B : List β) (p : α → β → Bool) :
    (A.map (fun a => B.countP (p a))).sum =
      (B.map (fun b => A.countP (fun a => p a b))).sum := by
  induction A with
  | nil =>
      induction B with
      | nil => rfl
      | cons b bs ih =>
          simp at ih
          simpa using ih
  | cons a as ih =>
      have aux (B : List β) :
          (B.map (fun b => (a::as).countP (fun x => p x b))).sum =
          (B.map (fun b => as.countP (fun x => p x b))).sum + B.countP (p a) := by
        induction B with
        | nil => rfl
        | cons b bs iB =>
            cases h : p a b <;>
              simp [iB,h] <;> omega
      simp only [List.map_cons,List.sum_cons]
      rw [ih,aux]
      omega

private theorem sum_upper {α : Type} {L : List α} {f : α → Nat} {n : Nat}
    (h : ∀ a ∈ L, f a ≤ n) : (L.map f).sum ≤ n*L.length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
      have hhead := h x (by simp)
      have htail := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
      omega

private theorem sum_mono_sublist {α : Type} {L K : List α}
    {f : α → Nat} (h : L.Sublist K) : (L.map f).sum ≤ (K.map f).sum := by
  induction h with
  | slnil => simp
  | cons a _ ih => simp only [List.map_cons,List.sum_cons]; omega
  | cons_cons a _ ih => simp only [List.map_cons,List.sum_cons]; omega

theorem lowMidCount_le {H : List Mask} (htr : ∀ t ∈ H, triple t) (hl : Linear H)
    (hN : H.Nodup) :
    lowMidCount H ≤ 3*degreeProfileCount H 5 := by
  unfold lowMidCount
  rw [countP_transpose, ← degreeLabels_len]
  apply sum_upper
  intro q hq
  have hq5 := mem_degreeLabels.mp hq
  rw [List.countP_eq_length_filter]
  have hSub : (List.filter (fun a => leaveAdjB H a q) (degreeLabels H 4)) ⊆
      leaveNeighbors H q := by
    intro p hp
    have hh := (List.mem_filter.mp hp).2
    rw [leaveAdjB_comm H p q] at hh
    exact leaveAdjB_true.mp hh
  have hDN : (degreeLabels H 4).Nodup := (List.nodup_finRange 14).filter _
  have hDN' : ((degreeLabels H 4).filter (fun a => leaveAdjB H a q)).Nodup := hDN.filter _
  have h := hDN'.length_le_of_subset hSub
  change _ ≤ leaveDegree H q at h
  rw [leaveDegree_eq htr hl hN,hq5] at h
  exact h

theorem higher_leave_partition {H : List Mask} {p : Label} (h4 : labelDegree H p = 4) :
    (higherLeave H p).countP (fun q => labelDegree H q == 5) =
      (degreeLabels H 5).countP (leaveAdjB H p) := by
  rw [List.countP_eq_length_filter,List.countP_eq_length_filter]
  have h1 : ((higherLeave H p).filter (fun q => labelDegree H q == 5)).Nodup :=
    (((((List.nodup_finRange 14).erase p).filter _).filter _).filter _)
  have h2 : ((degreeLabels H 5).filter (leaveAdjB H p)).Nodup :=
    ((List.nodup_finRange 14).filter _).filter _
  apply (List.perm_ext_iff_of_nodup h1 h2).mpr ?_ |>.length_eq
  intro q
  simp only [higherLeave,List.mem_filter,decide_eq_true_eq,beq_iff_eq,mem_degreeLabels,leaveAdjB_true]
  constructor
  · rintro ⟨⟨ha,_⟩,h5⟩
    exact ⟨h5,ha⟩
  · rintro ⟨h5,ha⟩
    exact ⟨⟨ha,by rw [h4,h5]; decide⟩,h5⟩

private theorem sum_energy_count {H : List Mask} {p : Label} {L : List Label}
    (h4 : labelDegree H p = 4)
    (h : ∀ q ∈ L, labelDegree H q = 5 ∨ labelDegree H q = 6) :
    (L.map (fun q => (labelDegree H q-labelDegree H p)^2)).sum +
      3 * L.countP (fun q => labelDegree H q == 5) = 4*L.length := by
  induction L with
  | nil => rfl
  | cons q qs ih =>
      have hq := h q (by simp)
      have ht := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
      rcases hq with hq | hq <;> simp [hq,h4] <;> simp [h4] at ht <;> omega

theorem energyAt_low_relation {H : List Mask} {p : Label} (hp : p ∈ degreeLabels H 4)
    (htr : ∀ t ∈ H, triple t) (hl : Linear H) (hN : H.Nodup) :
    energyAt H p + 3*(degreeLabels H 5).countP (leaveAdjB H p) =
      4*(higherLeave H p).length := by
  have h4 := mem_degreeLabels.mp hp
  have hQual : ∀ q ∈ higherLeave H p, labelDegree H q = 5 ∨ labelDegree H q = 6 := by
    intro q hq
    have hpq : labelDegree H p < labelDegree H q := of_decide_eq_true (List.mem_filter.mp hq).2
    have hq6 := ambient_degree_le_six htr hl hN q
    omega
  have h := sum_energy_count h4 hQual
  rw [higher_leave_partition h4] at h
  exact h

theorem low_energy_cross_lower {H : List Mask}
    (htr : ∀ t ∈ H, triple t) (hl : Linear H) (hN : H.Nodup) :
    4*lowCrossCount H ≤ leaveEnergy H + 9*degreeProfileCount H 5 := by
  let low := degreeLabels H 4
  let mid := degreeLabels H 5
  let countMid (p : Label) := mid.countP (leaveAdjB H p)
  let total (p : Label) := (higherLeave H p).length
  have hs (L : List Label) (hL : L ⊆ low) :
      (L.map (energyAt H)).sum + 3*(L.map countMid).sum = 4*(L.map total).sum := by
    induction L with
    | nil => rfl
    | cons p ps ih =>
        have hp : p ∈ low := hL (List.mem_cons_self ..)
        have he := energyAt_low_relation hp htr hl hN
        change energyAt H p + 3*countMid p = 4*total p at he
        have hz := ih (fun q hq => hL (List.mem_cons_of_mem _ hq))
        simp only [List.map_cons,List.sum_cons]
        omega
  have hLow := hs low (by intro p hp; exact hp)
  have hWhole : (low.map (energyAt H)).sum ≤ leaveEnergy H :=
    sum_mono_sublist List.filter_sublist
  have hMed := lowMidCount_le htr hl hN
  change (low.map countMid).sum ≤ 3*degreeProfileCount H 5 at hMed
  change 4*(low.map total).sum ≤ _ 
  omega

private theorem sum_lower {α : Type} {L : List α} {f : α → Nat} {n : Nat}
    (h : ∀ a ∈ L, n ≤ f a) : n*L.length ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
      have hhead := h x (by simp)
      have htail := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
      omega

theorem low_cross_at_least_five {H : List Mask} (htr : ∀ t ∈ H, triple t) (hl : Linear H)
    (hN : H.Nodup) (hMin : MinDegree H) (h5 : degreeProfileCount H 4 = 5) :
    5 ≤ lowCrossCount H := by
  let low := degreeLabels H 4
  have hLen : low.length = 5 := (degreeLabels_len H 4).trans h5
  have hLowN : low.Nodup := (List.nodup_finRange 14).filter _
  have hEach : ∀ p ∈ low, 1 ≤ (higherLeave H p).length := by
    intro p hp
    have hdp := mem_degreeLabels.mp hp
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
      exact hLowN.mem_erase_iff.mpr ⟨hne, mem_degreeLabels.mpr (by omega)⟩
    have hSameN : same.Nodup := (((List.nodup_finRange 14).erase p).filter _).filter _
    have hSameLen := hSameN.length_le_of_subset hSameSub
    rw [List.length_erase_of_mem hp,hLen] at hSameLen
    have hSum := List.length_eq_countP_add_countP (fun q => decide (labelDegree H p < labelDegree H q)) (l:=L)
    have hParts : L.length = (higherLeave H p).length + same.length := by
      simpa [List.countP_eq_length_filter,higherLeave,same,L] using hSum
    omega
  have hh : 1*low.length ≤ lowCrossCount H := by
    exact sum_lower hEach
  omega

theorem a5_of_triangle_loss {H : List Mask} (hm : H.length = 24) (h5 : degreeProfileCount H 4 = 5)
    (htr : ∀ t ∈ H, triple t) (hl : Linear H)
    (hN : H.Nodup) (hMin : MinDegree H)
    (hT : 35 ≤ 2*leaveTriangles H+3*lowCrossCount H) :
    22 ≤ leaveEnergy H+2*leaveTriangles H := by
  obtain ⟨hc,hde⟩ := ambient_degree_profile htr hl hN hMin
  have hmid : degreeProfileCount H 5 = 2 := by omega
  have hE := low_energy_cross_lower htr hl hN
  have hr := low_cross_at_least_five htr hl hN hMin h5
  omega

theorem a6_of_triangle_loss {H : List Mask} (hm : H.length = 24) (h6 : degreeProfileCount H 4 = 6)
    (htr : ∀ t ∈ H, triple t) (hl : Linear H)
    (hN : H.Nodup) (hMin : MinDegree H)
    (hT : 20 ≤ leaveTriangles H+2*lowCrossCount H) :
    40 ≤ leaveEnergy H+2*leaveTriangles H := by
  obtain ⟨hc,hde⟩ := ambient_degree_profile htr hl hN hMin
  have hmid : degreeProfileCount H 5 = 0 := by omega
  have hE := low_energy_cross_lower htr hl hN
  omega

#print axioms lowMidCount_le
#print axioms low_energy_cross_lower
#print axioms a5_of_triangle_loss
#print axioms a6_of_triangle_loss
end ShanDenseSemantics
