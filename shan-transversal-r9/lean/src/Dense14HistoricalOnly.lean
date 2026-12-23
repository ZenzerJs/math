import Dense14WithFive2435
import SharedPhysFinalSix
namespace ShanDenseSemantics.Dense14Replay22
theorem dense14_of_historical18
    (old : Fano18Physical.Rows Fano19Physical.historical18)
    : ∀ {H : List Mask}, (H.length = 24 ∨ H.length = 25) → H.Nodup →
      (∀ t ∈ H, triple t) → Linear H → MinDegree H → HasFour H :=
  @dense14_of_historical18_six old all_six_physical_closed
#print dense14_of_historical18
#print axioms dense14_of_historical18
end ShanDenseSemantics.Dense14Replay22
