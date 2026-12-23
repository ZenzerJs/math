import Dense14HistoricalOnly
import Historical18FiveClosed
namespace ShanDenseSemantics.Dense14Replay22
theorem dense14_of_old12_and_2436
    (prior : Fano18Physical.Rows Historical18Bridge.old12_unassembled)
    (p2436 : ∀ H E, ¬FanoSemanticRow 24 3 6 H E)
    : ∀ {H : List Mask}, (H.length = 24 ∨ H.length = 25) → H.Nodup →
      (∀ t ∈ H, triple t) → Linear H → MinDegree H → HasFour H :=
  @dense14_of_historical18 (Historical18Bridge.five_historical_closed prior p2436)
#print dense14_of_old12_and_2436
#print axioms dense14_of_old12_and_2436
end ShanDenseSemantics.Dense14Replay22
