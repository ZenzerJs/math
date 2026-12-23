import F2427FU1A3C72
import F2427FU1A3C73
import F2427FU1A3Glue8

namespace ShanDenseSearch.Fano2427FU1.A3
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo8335 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 8335 := by
  have pf8208 : Prefix (block B S) G m 8208 := prefixTo8208 coh sub hslots
  have pf8232 : Prefix (block B S) G m 8232 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf8208 pass216
  have pf8256 : Prefix (block B S) G m 8256 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf8232 pass217
  have pf8280 : Prefix (block B S) G m 8280 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf8256 pass218
  have pf8304 : Prefix (block B S) G m 8304 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf8280 pass219
  have pf8328 : Prefix (block B S) G m 8328 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf8304 pass220
  have pf8335 : Prefix (block B S) G m 8335 :=
    Fano2424.Fast.extend (len:=7) eok coh sub hslots pf8328 pass221
  exact pf8335

end ShanDenseSearch.Fano2427FU1.A3
