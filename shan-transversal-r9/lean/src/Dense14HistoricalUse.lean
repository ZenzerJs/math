import Dense14ActualSix
namespace ShanDenseSemantics.Dense14ActualSplice
open ShanDenseSearch
/-- A direct eliminator for the recovered 17-row family, with its exact
11-row residual roster; this is an explicit historical replay obligation. -/
abbrev Legacy17 :=
  ∀ (_ : Fano18Physical.Rows Fano19Physical.historicalResidual11) {H : List Mask},
    (H.length = 24 ∨ H.length = 25) → FanoFourPattern H → H.Nodup →
    (∀ t ∈ H, triple t) → Linear H → ¬HasFour H → RemainderBound 4 H → MinDegree H → False

theorem remaining8_of_six (off : NoRowOn FanoDiagonalCensus.six) :
    Fano18Physical.Rows Fano20Physical.rest8 := by
  intro m u w mem K E h
  obtain ⟨hm,rfl,lo,hi⟩ := Fano20Physical.remaining_rectangle.mp mem
  have six := FanoDiagonalCensus.six_of_old ⟨m,w,hm,lo,hi,K,E,h⟩
  obtain ⟨a,b,hmem,K',E',hh⟩ := six
  exact off a b hmem hh

theorem remaining11_of_six (r2436 : ∀ K E, ¬FanoSemanticRow 24 3 6 K E)
    (r2435 : ∀ {K E : List Mask}, FanoSemanticRow 24 3 5 K E → False)
    (off : NoRowOn FanoDiagonalCensus.six) :
    Fano18Physical.Rows Fano19Physical.historicalResidual11 :=
  Fano19Physical.residual11 r2436 (Fano20Physical.complement_from_2435 (@r2435) (remaining8_of_six off))

theorem from_legacy17 (legacy : Legacy17)
    (r2436 : ∀ K E, ¬FanoSemanticRow 24 3 6 K E)
    (r2435 : ∀ {K E : List Mask}, FanoSemanticRow 24 3 5 K E → False)
    (off : NoRowOn FanoDiagonalCensus.six)
    {H : List Mask} (hm : H.length = 24 ∨ H.length = 25) (hn : H.Nodup)
    (ht : ∀ t ∈ H, triple t) (hl : Linear H) (hd : MinDegree H)
    (cap : ¬HasFour H → RemainderBound 4 H) : HasFour H := by
  apply Classical.byContradiction
  intro hno
  have hc := cap hno
  have mom := ExactMoment.PaschMomentReplay.actual_signed_moment ht hl hn hd
  obtain ⟨a,ha,b,hb,hab,hlo⟩ := force_four_if_exact_moment hm ht hl hn hd mom
  have hhi := hc a ha b hb hab
  have h4 : (residue H a b).length = 4 := by omega
  obtain hf | hp := exact_four_residue_shapes ht hl hn hno ha hb hab h4
  · exact legacy (remaining11_of_six r2436 @r2435 off) hm hf hn ht hl hno hc hd
  · exact PaschRowsRestJoin.exclude_geometry hm hp hn ht hl hno hc hd

#print axioms remaining11_of_six
#print axioms from_legacy17
end ShanDenseSemantics.Dense14ActualSplice
