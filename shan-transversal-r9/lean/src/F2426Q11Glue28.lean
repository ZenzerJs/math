import F2426Q11C224
import F2426Q11Glue27

namespace ShanDenseSearch.Fano2426Numeric.Q11
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo19203 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 19203 := by
  have pf19152 : Prefix (block B S) G m 19152 := prefixTo19152 coh sub hslots
  have pf19176 : Prefix (block B S) G m 19176 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf19152 pass672
  have pf19200 : Prefix (block B S) G m 19200 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf19176 pass673
  have pf19203 : Prefix (block B S) G m 19203 :=
    Fano2424.Fast.extend (len:=3) eok coh sub hslots pf19200 pass674
  exact pf19203

end ShanDenseSearch.Fano2426Numeric.Q11
