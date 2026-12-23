import Fano2426Compact24Complete
import Fano2427ThreeRoster
namespace ShanDenseSearch.Fano2427Replay22
open ShanDenseSemantics
theorem modern_three_closed :
    ∀ m w : Nat, (m,w) ∈ ([(24,6),(24,7),(25,7)] : List (Nat × Nat)) →
       ∀ {H E : List Mask}, FanoSemanticRow m 2 w H E → False :=
  modern_three_of_pair (@Fano2426Compact.fano2426_excluded) (@Fano2426Compact.fano2527_excluded)
#print modern_three_closed
#print axioms modern_three_closed
end ShanDenseSearch.Fano2427Replay22
