import Dense14HistoricalUse
import ShanDenseFiveSemantic
namespace ShanDenseSemantics.Dense14ActualSplice
/-- Signed moment, all Pasch cases, and the physical reduction from a residue
cap to the exact five census are actually checked dependencies here. The
15-row five certificate is known externally, and is shown as an explicit
input instead of pretending to import all of its thousands of objects. -/
theorem hasFour_six_after_exact_five (five : FanoMinus.SemanticFiveRowsChecked)
    (prior : Fano18Physical.Rows Fano19Physical.historical18)
    (r2435 : ∀ {K E : List Mask}, FanoSemanticRow 24 3 5 K E → False)
    (off : NoRowOn FanoDiagonalCensus.six)
    {H : List Mask} (hm : H.length = 24 ∨ H.length = 25) (hn : H.Nodup)
    (ht : ∀ t ∈ H, triple t) (hl : Linear H) (hd : MinDegree H) : HasFour H :=
  hasFour_of_six prior @r2435 off hm hn ht hl hd (fun hno _a ha _b hb hab =>
    FanoMinus.residue_length_le_four_of_semantic_five_rows five hm ht hl hn hno hd ha hb hab)

theorem hasFour_six_via_legacy17 (five : FanoMinus.SemanticFiveRowsChecked)
    (legacy : Legacy17) (r2436 : ∀ K E, ¬FanoSemanticRow 24 3 6 K E)
    (r2435 : ∀ {K E : List Mask}, FanoSemanticRow 24 3 5 K E → False)
    (off : NoRowOn FanoDiagonalCensus.six)
    {H : List Mask} (hm : H.length = 24 ∨ H.length = 25) (hn : H.Nodup)
    (ht : ∀ t ∈ H, triple t) (hl : Linear H) (hd : MinDegree H) : HasFour H :=
  from_legacy17 legacy r2436 @r2435 off hm hn ht hl hd (fun hno _a ha _b hb hab =>
    FanoMinus.residue_length_le_four_of_semantic_five_rows five hm ht hl hn hno hd ha hb hab)

/-- No cap-four, five-row, sign, or Pasch premise: a counterexample
actually gives a size-five residue in the original H, or a concrete
normalized Fano witness on the six-row list. -/
theorem exact_five_or_six_fano (prior : Fano18Physical.Rows Fano19Physical.historical18)
    (r2435 : ∀ {K E : List Mask}, FanoSemanticRow 24 3 5 K E → False)
    {H : List Mask} (hm : H.length = 24 ∨ H.length = 25) (hn : H.Nodup)
    (ht : ∀ t ∈ H, triple t) (hl : Linear H) (hd : MinDegree H) (hno : ¬HasFour H) :
    (∃ a ∈ H, ∃ b ∈ H, disjoint a b ∧ (residue H a b).length = 5) ∨
      FanoDiagonalCensus.WitnessIn FanoDiagonalCensus.six := by
  by_cases hbig : ∃ a ∈ H, ∃ b ∈ H, disjoint a b ∧ (residue H a b).length = 5
  · exact .inl hbig
  · apply Or.inr
    apply counterexample_to_six prior @r2435 hm hn ht hl hd hno
    intro a ha b hb hab
    have hi := FanoMinus.residue_length_le_five hm ht hl hn hno hd ha hb hab
    have neq : (residue H a b).length ≠ 5 := fun eq => hbig ⟨a,ha,b,hb,hab,eq⟩
    omega

#print axioms exact_five_or_six_fano
#print hasFour_six_after_exact_five
#print axioms hasFour_six_after_exact_five
#print axioms hasFour_six_via_legacy17
end ShanDenseSemantics.Dense14ActualSplice
