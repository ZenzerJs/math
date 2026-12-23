import F2426Q14C224
import F2426Q14Glue27

namespace ShanDenseSearch.Fano2426Numeric.Q14
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo19172 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 19172 := by
  have pf19152 : Prefix (block B S) G m 19152 := prefixTo19152 coh sub hslots
  have pf19172 : Prefix (block B S) G m 19172 :=
    Fano2424.Fast.extend (len:=20) eok coh sub hslots pf19152 pass672
  exact pf19172

end ShanDenseSearch.Fano2426Numeric.Q14
