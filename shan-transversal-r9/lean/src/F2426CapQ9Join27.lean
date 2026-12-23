import F2426CapQ9C216
import F2426CapQ9C217
import F2426CapQ9C218
import F2426CapQ9C219
import F2426CapQ9Join26

namespace ShanDenseSearch.Fano2426Cap012.F2426CapQ9
open Fano2424.DAG Fano2424.Fast Fano13 Fano12 Fano2426Numeric
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem prefixThrough18399 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) : Prefix (block B S) G m 18399 := by
  have p648 : Prefix (block B S) G m 18144 := prefixThrough18144 coh sub hslots
  have p649 : Prefix (block B S) G m 18172 := extend_exact size_eq exactE coh sub hslots p648 test648
  have p650 : Prefix (block B S) G m 18200 := extend_exact size_eq exactE coh sub hslots p649 test649
  have p651 : Prefix (block B S) G m 18228 := extend_exact size_eq exactE coh sub hslots p650 test650
  have p652 : Prefix (block B S) G m 18256 := extend_exact size_eq exactE coh sub hslots p651 test651
  have p653 : Prefix (block B S) G m 18284 := extend_exact size_eq exactE coh sub hslots p652 test652
  have p654 : Prefix (block B S) G m 18312 := extend_exact size_eq exactE coh sub hslots p653 test653
  have p655 : Prefix (block B S) G m 18340 := extend_exact size_eq exactE coh sub hslots p654 test654
  have p656 : Prefix (block B S) G m 18368 := extend_exact size_eq exactE coh sub hslots p655 test655
  have p657 : Prefix (block B S) G m 18396 := extend_exact size_eq exactE coh sub hslots p656 test656
  have p658 : Prefix (block B S) G m 18399 := extend_exact size_eq exactE coh sub hslots p657 test657
  exact p658
end ShanDenseSearch.Fano2426Cap012.F2426CapQ9
