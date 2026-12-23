import F2427FU1A1C200
import F2427FU1A1Glue24

namespace ShanDenseSearch.Fano2427FU1.A1
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo17447 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 17447 := by
  have pf17424 : Prefix (block B S) G m 17424 := prefixTo17424 coh sub hslots
  have pf17447 : Prefix (block B S) G m 17447 :=
    Fano2424.Fast.extend (len:=23) eok coh sub hslots pf17424 pass600
  exact pf17447

end ShanDenseSearch.Fano2427FU1.A1
