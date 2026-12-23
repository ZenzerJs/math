import ShanDenseActualLeave

namespace ShanDenseSemantics.ExactMoment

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

private def osum (H : List Mask) (f : Label → Label → Int) : Int :=
  isum labels14 fun p => isum labels14 fun q => if R H p q then f p q else 0

private theorem osum_row (H : List Mask) (f : Label → Label → Int) :
    osum H f = isum labels14 (fun p => isum (leaveNeighbors H p) (f p)) := by
  unfold osum
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  change isum labels14 (fun q => if R H p q then f p q else 0) =
    isum (leaveNeighbors H p) (f p)
  rw [← isum_filter]
  have heq : labels14.filter (R H p) = leaveNeighbors H p := by
    unfold R leaveNeighbors otherLabels
    rw [(List.nodup_finRange 14).erase_eq_filter]
    simp only [List.filter_filter]
    apply List.filter_congr
    intro q _
    by_cases h : q = p <;> simp [h]
  rw [heq]

private theorem osum_swap (H : List Mask) (f : Label → Label → Int) :
    osum H (fun p q => f q p) = osum H f := by
  unfold osum
  rw [isum_swap labels14 labels14 (fun p q => if R H p q then f q p else 0)]
  congr 1
  funext p
  congr 1
  funext q
  rw [R_symm H q p]

private theorem osum_add (H : List Mask) (f g : Label → Label → Int) :
    osum H (fun p q => f p q + g p q) = osum H f + osum H g := by
  unfold osum
  simp only [← isum_add]
  congr 1
  funext p
  congr 1
  funext q
  cases R H p q <;> simp

private theorem osum_sub (H : List Mask) (f g : Label → Label → Int) :
    osum H (fun p q => f p q - g p q) = osum H f - osum H g := by
  unfold osum
  simp only [← isum_sub]
  congr 1
  funext p
  congr 1
  funext q
  cases R H p q <;> simp

private theorem osum_mul (H : List Mask) (t : Int) (f : Label → Label → Int) :
    osum H (fun p q => t * f p q) = t * osum H f := by
  unfold osum
  simp only [← isum_mul]
  congr 1
  funext p
  congr 1
  funext q
  cases R H p q <;> simp

/-- Ordered sum of products on the actual leave; each unordered leave pair occurs twice. -/
def orderedLeaveDegreeProducts (H : List Mask) : Int := osum H (fun p q => d H p * d H q)

/-- The increasing-degree orientation of the leave measures exactly the energy,
using the existing natural-subtraction definition. -/
private theorem higher_energy (H : List Mask) :
    osum H (fun p q => if d H p < d H q then (d H q - d H p)^2 else 0) =
      (leaveEnergy H : Int) := by
  rw [osum_row]
  unfold leaveEnergy
  rw [nat_sum_cast]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  change isum (leaveNeighbors H p)
      (fun q => if d H p < d H q then (d H q - d H p)^2 else 0) = (energyAt H p : Int)
  unfold energyAt higherLeave
  rw [nat_sum_cast, isum_filter]
  congr 1
  funext q
  by_cases h : labelDegree H p < labelDegree H q
  · have hd : d H p < d H q := Int.ofNat_lt.mpr h
    simp [h,hd,Int.ofNat_sub (Nat.le_of_lt h), Nat.pow_succ, Int.pow_succ]
  · have hd : ¬d H p < d H q := fun z => h (Int.ofNat_lt.mp z)
    simp [h,hd]

/-- Pair-product form of the checked leave energy. -/
theorem orderedLeaveDegreeProducts_eq (H : List Mask)
    (htr : ∀ e ∈ H, triple e) (hl : Linear H) (hN : H.Nodup) :
    orderedLeaveDegreeProducts H =
      13 * isum labels14 (fun p => d H p ^ 2) -
      2 * isum labels14 (fun p => d H p ^ 3) - (leaveEnergy H : Int) := by
  let high : Label → Label → Int := fun p q =>
    if d H p < d H q then (d H q - d H p)^2 else 0
  have hsq : (fun p q => (d H q - d H p)^2) = (fun p q => high p q + high q p) := by
    funext p q
    unfold high
    rcases Int.lt_trichotomy (d H p) (d H q) with h|h|h
    · rw [ite_eq_left h, ite_eq_right (Int.not_lt.mpr (Int.le_of_lt h)), Int.add_zero]
    · simp [h]
    · rw [ite_eq_right (Int.not_lt.mpr (Int.le_of_lt h)), ite_eq_left h, Int.zero_add]
      grind
  have hsqsum : osum H (fun p q => (d H q - d H p)^2) = 2 * (leaveEnergy H : Int) := by
    rw [hsq, osum_add, osum_swap H high]
    have hh : osum H high = (leaveEnergy H : Int) := higher_energy H
    rw [hh]
    omega
  have expand : (fun p q => (d H q - d H p)^2) =
      (fun p q => d H p^2 + d H q^2 - 2*(d H p*d H q)) := by funext p q; grind
  have hendpoint : osum H (fun p _ => d H p ^ 2) =
      13 * isum labels14 (fun p => d H p ^ 2) -
      2 * isum labels14 (fun p => d H p ^ 3) := by
    rw [osum_row]
    have hd : ∀ p : Label, (leaveDegree H p : Int) = 13 - 2*d H p := by
      intro p
      have hU := usedNeighbors_degree htr hl hN p
      have hBound : 2*labelDegree H p ≤ 13 := by
        rw [← hU, ← otherLabels_len p]
        exact List.length_filter_le _ _
      rw [leaveDegree_eq htr hl hN, Int.ofNat_sub hBound]
      simp [d]
    have hh : (fun p => isum (leaveNeighbors H p) (fun _ => d H p ^ 2)) =
        (fun p => 13*d H p^2 - 2*d H p^3) := by
      funext p
      rw [isum_const]
      change d H p^2 * (leaveDegree H p : Int) = _
      rw [hd]
      grind
    rw [hh, isum_sub, isum_mul, isum_mul]
  rw [expand, osum_sub, osum_add, osum_swap H (fun p _ => d H p ^ 2), osum_mul] at hsqsum
  unfold orderedLeaveDegreeProducts
  omega

#print axioms orderedLeaveDegreeProducts_eq

end ShanDenseSemantics.ExactMoment
