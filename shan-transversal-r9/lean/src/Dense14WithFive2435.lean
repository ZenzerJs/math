import Dense14CapActualSix
import ShanDenseFiveAllClosed
import Fano2435Closed

namespace ShanDenseSemantics.Dense14Replay22
/-- Actual canonical-source joins for the completed original exact-five package
and physical 24/3/5; not the full matcher while the explicitly displayed two
remaining certificate families are premises. -/
theorem dense14_of_historical18_six
    (old : Fano18Physical.Rows Fano19Physical.historical18)
    (six : Dense14ActualSplice.NoRowOn FanoDiagonalCensus.six)
    {H : List Mask} (hm : H.length = 24 ∨ H.length = 25) (hn : H.Nodup)
    (ht : ∀ t ∈ H, triple t) (hl : Linear H) (hd : MinDegree H) : HasFour H :=
  Dense14ActualSplice.hasFour_six_after_exact_five FanoMinus.semantic_five_rows_all_checked
    old (@ShanDenseSearch.Fano235.fano2435_excluded) six hm hn ht hl hd

#print dense14_of_historical18_six
#print axioms dense14_of_historical18_six
end ShanDenseSemantics.Dense14Replay22
