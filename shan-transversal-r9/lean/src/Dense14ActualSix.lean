import Dense14ActualMomentReplay
import PaschRows26Geometry
import FanoReducedSix
import Fano20Interface
import Fano19Kernel
namespace ShanDenseSemantics.Dense14ActualSplice
open ShanDenseSearch
abbrev NoRowOn (L : List (Nat × Nat)) := ∀ m w, (m,w) ∈ L → FanoDiagonalCensus.RowOff m w

theorem counterexample_to_old_eight (prior : Fano18Physical.Rows Fano19Physical.historical18)
    (r2435 : ∀ {K E : List Mask}, FanoSemanticRow 24 3 5 K E → False)
    {H : List Mask} (hm : H.length = 24 ∨ H.length = 25) (hn : H.Nodup)
    (ht : ∀ t ∈ H, triple t) (hl : Linear H) (hd : MinDegree H)
    (hno : ¬HasFour H) (cap : RemainderBound 4 H) : FanoDiagonalCensus.OldEight := by
  have ident := ExactMoment.PaschMomentReplay.actual_signed_moment ht hl hn hd
  obtain ⟨a,ha,b,hb,hab,hlo⟩ := force_four_if_exact_moment hm ht hl hn hd ident
  have hhi := cap a ha b hb hab
  have exact4 : (residue H a b).length = 4 := by omega
  obtain hf | hp := exact_four_residue_shapes ht hl hn hno ha hb hab exact4
  · obtain ⟨m,u,w,mem,K,E,row⟩ := Fano20Physical.witness_in_eight_of_two
      (@fano2423_excluded) (@r2435) prior hm hf hn ht hl hno cap hd
    obtain ⟨hm',rfl,hw,hw'⟩ := Fano20Physical.remaining_rectangle.mp mem
    exact ⟨m,w,hm',hw,hw',K,E,row⟩
  · exact (PaschRowsRestJoin.exclude_geometry hm hp hn ht hl hno cap hd).elim

theorem counterexample_to_six (prior : Fano18Physical.Rows Fano19Physical.historical18)
    (r2435 : ∀ {K E : List Mask}, FanoSemanticRow 24 3 5 K E → False)
    {H : List Mask} (hm : H.length = 24 ∨ H.length = 25) (hn : H.Nodup)
    (ht : ∀ t ∈ H, triple t) (hl : Linear H) (hd : MinDegree H)
    (hno : ¬HasFour H) (cap : RemainderBound 4 H) :
    FanoDiagonalCensus.WitnessIn FanoDiagonalCensus.six :=
  FanoDiagonalCensus.six_of_old (counterexample_to_old_eight prior @r2435 hm hn ht hl hd hno cap)

theorem hasFour_of_six (prior : Fano18Physical.Rows Fano19Physical.historical18)
    (r2435 : ∀ {K E : List Mask}, FanoSemanticRow 24 3 5 K E → False)
    (sixOff : NoRowOn FanoDiagonalCensus.six)
    {H : List Mask} (hm : H.length = 24 ∨ H.length = 25) (hn : H.Nodup)
    (ht : ∀ t ∈ H, triple t) (hl : Linear H) (hd : MinDegree H)
    (cap : ¬HasFour H → RemainderBound 4 H) : HasFour H := by
  apply Classical.byContradiction
  intro hno
  obtain ⟨m,w,mem,K,E,row⟩ := counterexample_to_six prior @r2435 hm hn ht hl hd hno (cap hno)
  exact sixOff m w mem row

theorem hasFour_of_five_if_2424 (prior : Fano18Physical.Rows Fano19Physical.historical18)
    (r2435 : ∀ {K E : List Mask}, FanoSemanticRow 24 3 5 K E → False)
    (r2424 : FanoDiagonalCensus.RowOff 24 4) (fiveOff : NoRowOn FanoDiagonalCensus.five)
    {H : List Mask} (hm : H.length = 24 ∨ H.length = 25) (hn : H.Nodup)
    (ht : ∀ t ∈ H, triple t) (hl : Linear H) (hd : MinDegree H)
    (cap : ¬HasFour H → RemainderBound 4 H) : HasFour H := by
  apply Classical.byContradiction
  intro hno
  have six := counterexample_to_six prior @r2435 hm hn ht hl hd hno (cap hno)
  obtain ⟨m,w,mem,K,E,row⟩ := FanoDiagonalCensus.then2424 r2424 six
  exact fiveOff m w mem row
#print axioms counterexample_to_six
#print axioms hasFour_of_six
#print axioms hasFour_of_five_if_2424
end ShanDenseSemantics.Dense14ActualSplice
