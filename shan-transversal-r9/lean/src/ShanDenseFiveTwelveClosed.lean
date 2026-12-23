import ShanDenseFiveElevenClosed
import M2434Semantic

namespace ShanDenseSemantics.FanoMinus

/-- Rows sealed by raw evaluation or by semantic symmetry transport,
    listed in the order of the normalized exact-five census. -/
def closedTwelveSemanticFiveRows : List (Nat × Nat × Nat) :=
  [(24,2,3),(24,2,5),(24,2,6),(24,3,4),(24,3,5),(24,3,6),(24,4,6),
   (25,2,3),(25,2,5),(25,2,6),(25,3,5),(25,3,6)]

/-- The exact disjoint complement: these are the only unresolved profiles. -/
def remainingThreeSemanticFiveRows : List (Nat × Nat × Nat) :=
  [(24,2,2),(24,2,4),(25,2,4)]

theorem closed_twelve_and_remaining_three_card :
    closedTwelveSemanticFiveRows.length = 12 ∧ remainingThreeSemanticFiveRows.length = 3 :=
  ⟨rfl,rfl⟩

theorem remainingThreeSemanticFiveRows_filter :
    remainingThreeSemanticFiveRows =
      remainingFourSemanticFiveRows.filter (fun t => decide (t ≠ (24,3,4))) := by
  decide +kernel

theorem remaining_three_exact_census_complement :
    remainingThreeSemanticFiveRows =
      fiveRowsToCheck.filter (fun t => decide (t ∉ closedTwelveSemanticFiveRows)) ∧
    closedTwelveSemanticFiveRows =
      fiveRowsToCheck.filter (fun t => decide (t ∉ remainingThreeSemanticFiveRows)) := by
  decide +kernel

theorem twelve_three_census_perm :
    (closedTwelveSemanticFiveRows ++ remainingThreeSemanticFiveRows).Perm fiveRowsToCheck := by
  decide +kernel

theorem twelve_three_census_disjoint {t : Nat × Nat × Nat}
    (hc : t ∈ closedTwelveSemanticFiveRows) : t ∉ remainingThreeSemanticFiveRows := by
  rw [remaining_three_exact_census_complement.1]
  intro h
  exact (of_decide_eq_true (List.mem_filter.mp h).2) hc

theorem twelve_three_census_member (t : Nat × Nat × Nat) :
    t ∈ fiveRowsToCheck ↔
      (t ∈ closedTwelveSemanticFiveRows ∧ t ∉ remainingThreeSemanticFiveRows) ∨
      (t ∈ remainingThreeSemanticFiveRows ∧ t ∉ closedTwelveSemanticFiveRows) := by
  rw [← twelve_three_census_perm.mem_iff, List.mem_append]
  constructor
  · rintro (hc | hr)
    · exact Or.inl ⟨hc,twelve_three_census_disjoint hc⟩
    · exact Or.inr ⟨hr,fun hc => twelve_three_census_disjoint hc hr⟩
  · rintro (⟨hc,_⟩ | ⟨hr,_⟩)
    · exact Or.inl hc
    · exact Or.inr hr

/-- The twelve closed rows themselves, without any of the other three as
    assumptions. Symmetry-closed cases have the semantic conclusion only. -/
theorem semantic_five_closed_twelve :
    ∀ t ∈ closedTwelveSemanticFiveRows, ¬MinusRowRealizable 5 t.1 t.2.1 t.2.2 := by
  intro t ht
  simp only [closedTwelveSemanticFiveRows,List.mem_cons,List.mem_nil_iff,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact M2423.five_row_24_2_3_semantic
  · exact M2425Census.both_exact_five_profiles.1
  · exact semantic_of_turbo_false M2426Next.five_row_24_2_6
  · exact M2434Census.semantic_24_3_4
  · exact semantic_of_turbo_false M2435N.five_row_24_3_5
  · exact semantic_of_turbo_false Five62.five_row_24_3_6
  · exact semantic_of_turbo_false five_row_24_4_6
  · exact M2523.five_row_25_2_3_semantic
  · exact M2425Census.both_exact_five_profiles.2
  · exact semantic_of_turbo_false M2526Next.five_row_25_2_6
  · exact semantic_of_turbo_false five_row_25_3_5
  · exact semantic_of_turbo_false five_row_25_3_6

theorem semantic_five_rows_from_twelve_and_open
    (rest : ∀ t ∈ remainingThreeSemanticFiveRows, ¬MinusRowRealizable 5 t.1 t.2.1 t.2.2) :
    SemanticFiveRowsChecked := by
  apply semantic_five_rows_from_eleven_and_open
  intro t ht
  by_cases h : t = (24,3,4)
  · subst t
    exact M2434Census.semantic_24_3_4
  · exact rest t (by
      rw [remainingThreeSemanticFiveRows_filter]
      exact List.mem_filter.mpr ⟨ht,decide_eq_true h⟩)

theorem semantic_five_rows_from_twelve_and_mixed
    (rest : ∀ t ∈ remainingThreeSemanticFiveRows, FiveRowEvidence t) :
    SemanticFiveRowsChecked :=
  semantic_five_rows_from_twelve_and_open (fun t ht => semantic_of_five_row_evidence (rest t ht))

theorem residue_length_le_four_from_twelve_and_open {H : List Mask} {a b : Mask}
    (rest : ∀ t ∈ remainingThreeSemanticFiveRows, ¬MinusRowRealizable 5 t.1 t.2.1 t.2.2)
    (hm : H.length = 24 ∨ H.length = 25)
    (htr : ∀ t ∈ H, triple t) (hl : Linear H) (hN : H.Nodup) (hno : ¬HasFour H)
    (hdeg : MinDegree H) (ha : a ∈ H) (hb : b ∈ H) (hab : disjoint a b) :
    (residue H a b).length ≤ 4 :=
  residue_length_le_four_of_semantic_five_rows (semantic_five_rows_from_twelve_and_open rest)
    hm htr hl hN hno hdeg ha hb hab

theorem residue_length_le_four_from_twelve_and_mixed {H : List Mask} {a b : Mask}
    (rest : ∀ t ∈ remainingThreeSemanticFiveRows, FiveRowEvidence t)
    (hm : H.length = 24 ∨ H.length = 25)
    (htr : ∀ t ∈ H, triple t) (hl : Linear H) (hN : H.Nodup) (hno : ¬HasFour H)
    (hdeg : MinDegree H) (ha : a ∈ H) (hb : b ∈ H) (hab : disjoint a b) :
    (residue H a b).length ≤ 4 :=
  residue_length_le_four_of_semantic_five_rows (semantic_five_rows_from_twelve_and_mixed rest)
    hm htr hl hN hno hdeg ha hb hab

#print axioms remaining_three_exact_census_complement
#print axioms twelve_three_census_member
#print axioms semantic_five_closed_twelve
#print axioms semantic_five_rows_from_twelve_and_open
#print axioms semantic_five_rows_from_twelve_and_mixed
#print axioms residue_length_le_four_from_twelve_and_open
#print axioms residue_length_le_four_from_twelve_and_mixed
end ShanDenseSemantics.FanoMinus

