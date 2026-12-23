import ShanDenseFiveTwelveClosed
import M2422SemanticClosed

namespace ShanDenseSemantics.FanoMinus

/-- The checked thirteen rows, with the new semantic exclusion first in the
    census order. No raw-search conclusion is inferred for a semantic row. -/
def closedThirteenSemanticFiveRows : List (Nat × Nat × Nat) :=
  (24,2,2) :: closedTwelveSemanticFiveRows

/-- Only the two w=4 profiles remain in this exact-five proof stage. -/
def remainingTwoSemanticFiveRows : List (Nat × Nat × Nat) :=
  [(24,2,4),(25,2,4)]

theorem closed_thirteen_and_remaining_two_card :
    closedThirteenSemanticFiveRows.length = 13 ∧ remainingTwoSemanticFiveRows.length = 2 :=
  ⟨rfl,rfl⟩

theorem remainingTwoSemanticFiveRows_filter :
    remainingTwoSemanticFiveRows =
      remainingThreeSemanticFiveRows.filter (fun t => decide (t ≠ (24,2,2))) := by
  decide +kernel

theorem remaining_two_exact_census_complement :
    remainingTwoSemanticFiveRows =
      fiveRowsToCheck.filter (fun t => decide (t ∉ closedThirteenSemanticFiveRows)) ∧
    closedThirteenSemanticFiveRows =
      fiveRowsToCheck.filter (fun t => decide (t ∉ remainingTwoSemanticFiveRows)) := by
  decide +kernel

theorem thirteen_two_census_perm :
    (closedThirteenSemanticFiveRows ++ remainingTwoSemanticFiveRows).Perm fiveRowsToCheck := by
  decide +kernel

theorem thirteen_two_census_disjoint {t : Nat × Nat × Nat}
    (hc : t ∈ closedThirteenSemanticFiveRows) : t ∉ remainingTwoSemanticFiveRows := by
  rw [remaining_two_exact_census_complement.1]
  intro h
  exact (of_decide_eq_true (List.mem_filter.mp h).2) hc

theorem thirteen_two_census_member (t : Nat × Nat × Nat) :
    t ∈ fiveRowsToCheck ↔
      (t ∈ closedThirteenSemanticFiveRows ∧ t ∉ remainingTwoSemanticFiveRows) ∨
      (t ∈ remainingTwoSemanticFiveRows ∧ t ∉ closedThirteenSemanticFiveRows) := by
  rw [← thirteen_two_census_perm.mem_iff, List.mem_append]
  constructor
  · rintro (hc | hr)
    · exact Or.inl ⟨hc,thirteen_two_census_disjoint hc⟩
    · exact Or.inr ⟨hr,fun hc => thirteen_two_census_disjoint hc hr⟩
  · rintro (⟨hc,_⟩ | ⟨hr,_⟩)
    · exact Or.inl hc
    · exact Or.inr hr

/-- All thirteen listed cases are actually excluded without any pending
    w=4 evidence, using the earlier authoritative twelve-row theorem. -/
theorem semantic_five_closed_thirteen :
    ∀ t ∈ closedThirteenSemanticFiveRows, ¬MinusRowRealizable 5 t.1 t.2.1 t.2.2 := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | h
  · exact M2422.five_row_24_2_2_semantic
  · exact semantic_five_closed_twelve t h

theorem semantic_five_rows_from_thirteen_and_open
    (rest : ∀ t ∈ remainingTwoSemanticFiveRows, ¬MinusRowRealizable 5 t.1 t.2.1 t.2.2) :
    SemanticFiveRowsChecked := by
  intro t ht
  rcases (thirteen_two_census_member t).mp ht with ⟨hc,_⟩ | ⟨hr,_⟩
  · exact semantic_five_closed_thirteen t hc
  · exact rest t hr

theorem semantic_five_rows_from_thirteen_and_mixed
    (rest : ∀ t ∈ remainingTwoSemanticFiveRows, FiveRowEvidence t) :
    SemanticFiveRowsChecked :=
  semantic_five_rows_from_thirteen_and_open (fun t ht => semantic_of_five_row_evidence (rest t ht))

theorem residue_length_le_four_from_thirteen_and_open {H : List Mask} {a b : Mask}
    (rest : ∀ t ∈ remainingTwoSemanticFiveRows, ¬MinusRowRealizable 5 t.1 t.2.1 t.2.2)
    (hm : H.length = 24 ∨ H.length = 25)
    (htr : ∀ t ∈ H, triple t) (hl : Linear H) (hN : H.Nodup) (hno : ¬HasFour H)
    (hdeg : MinDegree H) (ha : a ∈ H) (hb : b ∈ H) (hab : disjoint a b) :
    (residue H a b).length ≤ 4 :=
  residue_length_le_four_of_semantic_five_rows (semantic_five_rows_from_thirteen_and_open rest)
    hm htr hl hN hno hdeg ha hb hab

theorem residue_length_le_four_from_thirteen_and_mixed {H : List Mask} {a b : Mask}
    (rest : ∀ t ∈ remainingTwoSemanticFiveRows, FiveRowEvidence t)
    (hm : H.length = 24 ∨ H.length = 25)
    (htr : ∀ t ∈ H, triple t) (hl : Linear H) (hN : H.Nodup) (hno : ¬HasFour H)
    (hdeg : MinDegree H) (ha : a ∈ H) (hb : b ∈ H) (hab : disjoint a b) :
    (residue H a b).length ≤ 4 :=
  residue_length_le_four_of_semantic_five_rows (semantic_five_rows_from_thirteen_and_mixed rest)
    hm htr hl hN hno hdeg ha hb hab

#print axioms remaining_two_exact_census_complement
#print axioms thirteen_two_census_member
#print axioms semantic_five_closed_thirteen
#print axioms semantic_five_rows_from_thirteen_and_open
#print axioms semantic_five_rows_from_thirteen_and_mixed
#print axioms residue_length_le_four_from_thirteen_and_open
#print axioms residue_length_le_four_from_thirteen_and_mixed
end ShanDenseSemantics.FanoMinus
