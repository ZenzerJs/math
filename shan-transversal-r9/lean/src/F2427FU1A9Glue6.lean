import F2427FU1A9C48
import F2427FU1A9Glue5

namespace ShanDenseSearch.Fano2427FU1.A9
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo6504 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 6504 := by
  have pf6480 : Prefix (block B S) G m 6480 := prefixTo6480 coh sub hslots
  have pf6504 : Prefix (block B S) G m 6504 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf6480 pass144
  exact pf6504

end ShanDenseSearch.Fano2427FU1.A9
