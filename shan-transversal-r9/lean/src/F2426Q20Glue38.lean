import F2426Q20C304
import F2426Q20Glue37

namespace ShanDenseSearch.Fano2426Numeric.Q20
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo24914 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 24914 := by
  have pf24912 : Prefix (block B S) G m 24912 := prefixTo24912 coh sub hslots
  have pf24914 : Prefix (block B S) G m 24914 :=
    Fano2424.Fast.extend (len:=2) eok coh sub hslots pf24912 pass912
  exact pf24914

end ShanDenseSearch.Fano2426Numeric.Q20
