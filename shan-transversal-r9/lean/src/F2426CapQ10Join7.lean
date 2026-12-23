import F2426CapQ10C56
import F2426CapQ10Join6

namespace ShanDenseSearch.Fano2426Cap012.F2426CapQ10
open Fano2424.DAG Fano2424.Fast Fano13 Fano12 Fano2426Numeric
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem prefixThrough9545 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) : Prefix (block B S) G m 9545 := by
  have p168 : Prefix (block B S) G m 9408 := prefixThrough9408 coh sub hslots
  have p169 : Prefix (block B S) G m 9464 := extend_exact size_eq exactE coh sub hslots p168 test168
  have p170 : Prefix (block B S) G m 9520 := extend_exact size_eq exactE coh sub hslots p169 test169
  have p171 : Prefix (block B S) G m 9545 := extend_exact size_eq exactE coh sub hslots p170 test170
  exact p171
end ShanDenseSearch.Fano2426Cap012.F2426CapQ10
