import ShanDenseLeaveEnergyTransport
import ShanDenseActualIntersectionIncidenceFactors
import ShanDenseUsedLeaveDegreeConsequences

namespace ShanDenseSemantics.ExactMoment.WeightedWedge

private def isum {α : Type} (L : List α) (f : α → Int) : Int :=
  (L.map f).sum

private theorem isum_add {α : Type} (L : List α) (f g : α → Int) :
    isum L (fun p => f p + g p) = isum L f + isum L g := by
  induction L with
  | nil => simp [isum]
  | cons x xs ih => simp only [isum, List.map_cons, List.sum_cons] at *; omega

private theorem isum_sub {α : Type} (L : List α) (f g : α → Int) :
    isum L (fun p => f p - g p) = isum L f - isum L g := by
  induction L with
  | nil => simp [isum]
  | cons x xs ih => simp only [isum, List.map_cons, List.sum_cons] at *; omega

private theorem isum_mul {α : Type} (L : List α) (t : Int) (f : α → Int) :
    isum L (fun p => t * f p) = t * isum L f := by
  induction L with
  | nil => simp [isum]
  | cons x xs ih =>
    simp only [isum, List.map_cons, List.sum_cons] at *
    rw [ih, Int.mul_add]

private theorem isum_swap {α β : Type} (A : List α) (B : List β) (f : α → β → Int) :
    isum A (fun p => isum B (f p)) = isum B (fun q => isum A (fun p => f p q)) := by
  induction A with
  | nil =>
    unfold isum
    induction B with
    | nil => rfl
    | cons x xs ih => simpa using ih
  | cons a A ih =>
    change isum B (f a) + isum A (fun p => isum B (f p)) =
      isum B (fun q => f a q + isum A (fun p => f p q))
    rw [isum_add,ih]

private theorem isum_filter {α : Type} (L : List α) (P : α → Bool) (f : α → Int) :
    isum (L.filter P) f = isum L (fun p => if P p then f p else 0) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    cases hx : P x <;> simp [isum,hx] at * <;> omega

private theorem isum_const {α : Type} (L : List α) (c : Int) :
    isum L (fun _ => c) = c * (L.length : Int) := by
  induction L with
  | nil => simp [isum]
  | cons x xs ih =>
    simp only [isum, List.map_cons, List.sum_cons, List.length_cons] at *
    rw [ih]
    grind

private theorem nat_sum_cast {α : Type} (L : List α) (f : α → Nat) :
    ((L.map f).sum : Int) = isum L (fun p => (f p : Int)) := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [isum] at *; omega

private abbrev labels14 := List.finRange 14
private abbrev d (H : List Mask) (p : Label) : Int := labelDegree H p
private def R (H : List Mask) (p q : Label) : Bool :=
  decide (q ∈ leaveNeighbors H p)

private theorem R_symm (H : List Mask) (p q : Label) : R H p q = R H q p := by
  apply Bool.eq_iff_iff.mpr
  simpa only [R, decide_eq_true_eq] using (@leave_adj_symm H p q)


private theorem isum_congr {α : Type} {L : List α} {f g : α → Int}
    (h : ∀ a ∈ L, f a = g a) : isum L f = isum L g := by
  exact congrArg List.sum (List.map_congr_left h)

private theorem isum_square {α : Type} (L : List α) (f : α → Int) :
    (isum L f)^2 = isum L (fun p => isum L (fun q => f p * f q)) := by
  simp only [isum_mul]
  have h : (fun p => f p * isum L f) = (fun p => isum L f * f p) := by funext p; exact Int.mul_comm _ _
  rw [h,isum_mul]
  grind

private theorem isum_single {α : Type} [DecidableEq α] {L : List α}
    (hN : L.Nodup) {p : α} (hp : p ∈ L) (c : Int) :
    isum L (fun q => if q = p then c else 0) = c := by
  have hf := isum_filter L (fun q => decide (q=p)) (fun _ => c)
  simp only [decide_eq_true_eq] at hf
  rw [← hf]
  have pr : (L.filter (fun q => decide (q=p))).Perm [p] := by
    apply (List.perm_ext_iff_of_nodup (hN.filter _) (by simp)).mpr
    intro q
    simp only [List.mem_filter,decide_eq_true_eq,List.mem_singleton]
    constructor
    · exact And.right
    · intro h
      subst q
      exact ⟨hp,rfl⟩
  rw [isum_const,pr.length_eq]
  simp

private theorem split_block_square {α : Type} [DecidableEq α] {L : List α}
    (hN : L.Nodup) (f : α → Int) :
    (isum L f)^2 = isum L (fun p => f p^2) +
      isum L (fun p => isum L (fun q => if q ≠ p then f p * f q else 0)) := by
  rw [isum_square, ← isum_add]
  apply isum_congr
  intro p hp
  have hs := isum_single hN hp (f p^2)
  calc
    isum L (fun q => f p * f q) =
        isum L (fun q => (if q = p then f p^2 else 0) +
          (if q ≠ p then f p * f q else 0)) := by
      apply isum_congr
      intro q _
      by_cases h : q = p
      · subst q; simp [Int.pow_succ]
      · simp [h]
    _ = _ := by rw [isum_add,hs]

private theorem block_square_as_labels (F : List Mask) (a : Mask) :
    (edgeDegreeSum F a : Int)^2 =
      isum labels14 (fun p => if a.testBit p.val then d F p^2 else 0) +
      isum labels14 (fun p => isum labels14 fun q =>
        if q ≠ p ∧ a.testBit p.val = true ∧ a.testBit q.val = true then d F p*d F q else 0) := by
  have h := split_block_square ((List.nodup_finRange 14).filter
    (fun p => a.testBit p.val)) (d F)
  change (isum (support a) (d F))^2 = _ at h
  have he : (edgeDegreeSum F a : Int) = isum (support a) (d F) :=
    nat_sum_cast (support a) (labelDegree F)
  rw [he,h]
  simp only [isum_filter]
  congr 1
  apply isum_congr
  intro p _
  cases hp : a.testBit p.val with
  | false =>
    simp only [Bool.false_eq_true, false_and, and_false]
    symm
    have hc := isum_const labels14 0
    simpa using hc
  | true =>
    simp only [true_and, ite_eq_left]
    apply isum_congr
    intro q _
    cases a.testBit q.val <;> simp


private def bothLabels (p q : Label) (a : Mask) : Bool :=
  a.testBit p.val && a.testBit q.val

private theorem pair_filter_count (F : List Mask) (hN : F.Nodup) (hl : Linear F)
    {p q : Label} (hpq : p ≠ q) :
    (F.filter (bothLabels p q)).length = if pairUsedB F p q then 1 else 0 := by
  cases hz : pairUsedB F p q with
  | true =>
    obtain ⟨a,ha,hpa,hqa⟩ := pairUsedB_eq_true.mp hz
    have hh : (F.filter (bothLabels p q)).Perm [a] := by
      apply (List.perm_ext_iff_of_nodup (hN.filter _) (by simp)).mpr
      intro b
      constructor
      · intro hb
        obtain ⟨hbf,hbb⟩ := List.mem_filter.mp hb
        simp only [bothLabels,Bool.and_eq_true] at hbb
        apply List.mem_singleton.mpr
        by_cases hba : b = a
        · exact hba
        · exact (hpq (hl b hbf a ha hba p q hbb.1 hpa hbb.2 hqa)).elim
      · intro hb
        have h := List.mem_singleton.mp hb
        subst b
        apply List.mem_filter.mpr
        exact ⟨ha, by simp only [bothLabels,Bool.and_eq_true]; exact ⟨hpa,hqa⟩⟩
    simpa using hh.length_eq
  | false =>
    have hh : F.filter (bothLabels p q) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a ha
      obtain ⟨haf,hab⟩ := List.mem_filter.mp ha
      simp only [bothLabels,Bool.and_eq_true] at hab
      have ht := pairUsedB_eq_true.mpr ⟨a,haf,hab.1,hab.2⟩
      rw [hz] at ht
      contradiction
    rw [hh]
    rfl

private def degreeCubeInt (F : List Mask) : Int := isum labels14 (fun p => d F p^3)
private def degreeSquareInt (F : List Mask) : Int := isum labels14 (fun p => d F p^2)

private theorem degreeSquareInt_eq (F : List Mask) :
    degreeSquareInt F = (degreeSquareSum F : Int) := by
  unfold degreeSquareInt degreeSquareSum
  rw [nat_sum_cast]
  apply isum_congr
  intro p _
  simp [Int.pow_succ, Nat.pow_succ]

private def usedProducts (F : List Mask) : Int :=
  isum labels14 (fun p => isum labels14 fun q =>
    if q ≠ p ∧ pairUsedB F p q = true then d F p * d F q else 0)

private theorem square_sum_blocks (F : List Mask) (hN : F.Nodup) (hl : Linear F) :
    isum F (fun a => (edgeDegreeSum F a : Int)^2) =
      degreeCubeInt F + usedProducts F := by
  have hsum := isum_congr (L := F)
    (f := fun a => (edgeDegreeSum F a : Int)^2)
    (g := fun a => isum labels14 (fun p => if a.testBit p.val then d F p^2 else 0) +
      isum labels14 (fun p => isum labels14 fun q =>
        if q ≠ p ∧ a.testBit p.val = true ∧ a.testBit q.val = true then d F p*d F q else 0))
    (fun a _ => block_square_as_labels F a)
  rw [hsum,isum_add,isum_swap F labels14,isum_swap F labels14]
  unfold degreeCubeInt usedProducts
  congr 1
  · apply isum_congr
    intro p _
    rw [← isum_filter,isum_const]
    change d F p^2 * (labelDegree F p : Int) = d F p^3
    grind
  · apply isum_congr
    intro p _
    rw [isum_swap F labels14]
    apply isum_congr
    intro q _
    by_cases hqp : q = p
    · subst q
      simp only [ne_eq,not_true_eq_false,false_and]
      simp [isum_const]
    · have hpq := Ne.symm hqp
      have hh : (fun a => if q ≠ p ∧ a.testBit p.val = true ∧ a.testBit q.val = true
          then d F p*d F q else 0) = (fun a => if bothLabels p q a then d F p*d F q else 0) := by
        funext a
        simp [bothLabels,hqp,Bool.and_eq_true]
      rw [hh,← isum_filter,isum_const,pair_filter_count F hN hl hpq]
      cases pairUsedB F p q <;> simp [hqp]

private theorem used_plus_leave (F : List Mask) :
    usedProducts F + orderedLeaveDegreeProducts F =
      (isum labels14 (d F))^2 - degreeSquareInt F := by
  have h := split_block_square (List.nodup_finRange 14) (d F)
  have he : usedProducts F + orderedLeaveDegreeProducts F =
      isum labels14 (fun p => isum labels14 fun q => if q ≠ p then d F p*d F q else 0) := by
    unfold usedProducts orderedLeaveDegreeProducts
    change isum labels14 (fun p => isum labels14 fun q =>
        if q ≠ p ∧ pairUsedB F p q = true then d F p*d F q else 0) +
        isum labels14 (fun p => isum labels14 fun q =>
          if R F p q then d F p*d F q else 0) = _
    rw [← isum_add]
    apply isum_congr
    intro p _
    rw [← isum_add]
    apply isum_congr
    intro q _
    by_cases hqp : q = p <;> cases hb : pairUsedB F p q <;>
      simp [R,mem_leaveNeighbors,hqp,hb]
  rw [he,h]
  unfold degreeSquareInt labels14
  omega

private theorem adjacent_plus_disjoint {F : List Mask} (hN : F.Nodup) {a : Mask}
    (ha : a ∈ F) (hta : triple a) :
    IncidenceMoment.intersectionDegree F a + F.countP (disjointB a) + 1 = F.length := by
  have hf : ∀ b : Mask, (intersectionEdgeB a b || disjointB a b) = decide (a ≠ b) := by
    intro b
    by_cases h : a = b
    · subst b
      have hd : disjointB a a = false := Bool.eq_false_iff.mpr (fun he =>
        not_disjoint_self (triple_nonzero hta) (disjointB_eq_true.mp he))
      simp [intersectionEdgeB,hd]
    · simp [intersectionEdgeB,h]
  have hs : ∀ L : List Mask,
      L.countP (intersectionEdgeB a) + L.countP (disjointB a) =
        L.countP (fun b => decide (a ≠ b)) := by
    intro L
    induction L with
    | nil => rfl
    | cons b L ih =>
      simp only [List.countP_cons,← hf b]
      have hj : (intersectionEdgeB a b && disjointB a b) = false := by
        cases h : disjointB a b <;> simp [intersectionEdgeB,h]
      cases hj1 : intersectionEdgeB a b <;> cases hj2 : disjointB a b <;>
        simp only [hj1,hj2,Bool.true_or,Bool.false_or,Bool.false_eq_true,ite_false,ite_true,
          Bool.true_and,Bool.false_and,Bool.true_eq_false] at * <;> omega
  have hc : F.countP (fun b => decide (a ≠ b)) = (F.erase a).length := by
    rw [List.countP_eq_length_filter,hN.erase_eq_filter]
    apply congrArg List.length
    apply List.filter_congr
    intro b _
    by_cases h : a=b <;> simp [h, ne_comm]
  unfold IncidenceMoment.intersectionDegree
  rw [hs,hc]
  have hh := List.length_erase_of_mem ha
  rw [hh]
  have hm := List.length_pos_of_mem ha
  omega

private theorem edge_degree_int {F : List Mask} (htr : ∀ e ∈ F, triple e)
    (hl : Linear F) (hN : F.Nodup) {a : Mask} (ha : a ∈ F) :
    (IncidenceMoment.intersectionDegree F a : Int) = (edgeDegreeSum F a : Int) - 3 := by
  have h := single_edge_disjoint_identity htr hl hN ha
  have h' := adjacent_plus_disjoint hN ha (htr a ha)
  omega

/-- Weighted wedge count from actual labels, with actual leave energy already eliminated. -/
theorem intersection_wedge_actual (F : List Mask) (htr : ∀ e ∈ F, triple e)
    (hl : Linear F) (hN : F.Nodup) :
    2*(intersectionTripleWedgeIncidences F : Int) =
      3*degreeCubeInt F + 9*(F.length : Int)^2 -
      21*(degreeSquareSum F : Int) + (leaveEnergy F : Int) + 12*(F.length : Int) := by
  let X := fun a => (edgeDegreeSum F a : Int)
  have hf := congrArg (fun n : Nat => (n : Int))
    (IncidenceMoment.intersectionTripleWedgeIncidences_double F hN)
  rw [Int.natCast_mul,nat_sum_cast] at hf
  have hpoly : (fun a => ((IncidenceMoment.intersectionDegree F a *
      (IncidenceMoment.intersectionDegree F a - 1) : Nat) : Int)) =
      (fun a => ((IncidenceMoment.intersectionDegree F a : Int)^2 -
        (IncidenceMoment.intersectionDegree F a : Int))) := by
    funext a
    cases IncidenceMoment.intersectionDegree F a with
    | zero => decide
    | succ n =>
      rw [Int.natCast_mul,Int.ofNat_sub (Nat.succ_le_succ (Nat.zero_le _))]
      grind
  rw [hpoly] at hf
  have hk : isum F (fun a => ((IncidenceMoment.intersectionDegree F a : Int)^2 -
      (IncidenceMoment.intersectionDegree F a : Int))) =
      isum F (fun a => X a^2 - 7 * X a + 12) := by
    apply isum_congr
    intro a ha
    rw [edge_degree_int htr hl hN ha]
    unfold X
    grind
  rw [hk,isum_add,isum_sub,isum_mul,isum_const] at hf
  have hs : isum F X = (degreeSquareSum F : Int) := by
    rw [← nat_sum_cast, sum_edgeDegreeSum_eq_squares]
  have ht : isum labels14 (d F) = 3 * (F.length : Int) := by
    rw [← nat_sum_cast]
    exact_mod_cast LabelComplement.actual_label_degree_sum F htr
  have hsum := square_sum_blocks F hN hl
  have hup := used_plus_leave F
  have he := orderedLeaveDegreeProducts_eq F htr hl hN
  change orderedLeaveDegreeProducts F =
    13*degreeSquareInt F - 2*degreeCubeInt F - (leaveEnergy F : Int) at he
  rw [degreeSquareInt_eq] at he hup
  rw [ht] at hup
  have hpow : (3 * (F.length : Int))^2 = 9*(F.length : Int)^2 := by grind
  rw [hpow] at hup
  change (isum F (fun a => X a^2)) = degreeCubeInt F + usedProducts F at hsum
  change 2 * (intersectionTripleWedgeIncidences F : Int) = _ at hf
  omega

/-- Transport to the exact graph incidence input of the signed moment splice. -/
theorem orderedIntersectionWedge_actual (F : List Mask) (htr : ∀ e ∈ F, triple e)
    (hl : Linear F) (hN : F.Nodup) :
    ((F.map (fun a => IncidenceMoment.intersectionDegree F a *
      (IncidenceMoment.intersectionDegree F a - 1))).sum : Int) =
      (((List.finRange 14).map (fun p => (labelDegree F p : Int)^3)).sum) +
      9*(F.length : Int)^2 - 8*(degreeSquareSum F : Int) -
      orderedLeaveDegreeProducts F + 12*(F.length : Int) := by
  have h := intersection_wedge_actual F htr hl hN
  have hcast := congrArg (fun n : Nat => (n : Int))
    (IncidenceMoment.intersectionTripleWedgeIncidences_double F hN)
  rw [Int.natCast_mul] at hcast
  change 2 * (intersectionTripleWedgeIncidences F : Int) = _ at hcast
  have he := orderedLeaveDegreeProducts_eq F htr hl hN
  change orderedLeaveDegreeProducts F =
    13*degreeSquareInt F - 2*degreeCubeInt F - (leaveEnergy F : Int) at he
  rw [degreeSquareInt_eq] at he
  change _ = degreeCubeInt F + _ - _ - _ + _
  omega

#print axioms orderedIntersectionWedge_actual

#print axioms intersection_wedge_actual
end ShanDenseSemantics.ExactMoment.WeightedWedge
