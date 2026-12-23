import F2427FU1A0C368
import F2427FU1A0C369
import F2427FU1A0Glue45

namespace ShanDenseSearch.Fano2427FU1.A0
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo29662 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 29662 := by
  have pf29520 : Prefix (block B S) G m 29520 := prefixTo29520 coh sub hslots
  have pf29544 : Prefix (block B S) G m 29544 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf29520 pass1104
  have pf29568 : Prefix (block B S) G m 29568 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf29544 pass1105
  have pf29592 : Prefix (block B S) G m 29592 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf29568 pass1106
  have pf29616 : Prefix (block B S) G m 29616 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf29592 pass1107
  have pf29640 : Prefix (block B S) G m 29640 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf29616 pass1108
  have pf29662 : Prefix (block B S) G m 29662 :=
    Fano2424.Fast.extend (len:=22) eok coh sub hslots pf29640 pass1109
  exact pf29662

end ShanDenseSearch.Fano2427FU1.A0
