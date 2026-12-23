import SixPhysicalFromThree
import SharedPhysAdaptiveMissingClosed
import SharedPhysAdaptiveSparseClosed
import SharedPhysHybridClosed
import FanoModernThreeClosed
namespace ShanDenseSemantics.Dense14Replay22
open FanoDiagonalCensus
theorem all_six_physical_closed : ∀ m w : Nat, (m,w) ∈ six → RowOff m w :=
  six_of_three_and_three
    (@ShanDenseSearch.SharedPhysical22.AdaptiveMissing.physical2424)
    (@ShanDenseSearch.SharedPhysical22.AdaptiveSparse.physical2425)
    (@ShanDenseSearch.SharedPhysical22.Hybrid.fano2526_actual)
    ShanDenseSearch.Fano2427Replay22.modern_three_closed
#print all_six_physical_closed
#print axioms all_six_physical_closed
end ShanDenseSemantics.Dense14Replay22
