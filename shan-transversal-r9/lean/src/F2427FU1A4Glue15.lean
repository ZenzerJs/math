import F2427FU1A4C120
import F2427FU1A4Glue14

namespace ShanDenseSearch.Fano2427FU1.A4
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo11705 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 11705 := by
  have pf11664 : Prefix (block B S) G m 11664 := prefixTo11664 coh sub hslots
  have pf11688 : Prefix (block B S) G m 11688 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf11664 pass360
  have pf11705 : Prefix (block B S) G m 11705 :=
    Fano2424.Fast.extend (len:=17) eok coh sub hslots pf11688 pass361
  exact pf11705

end ShanDenseSearch.Fano2427FU1.A4
