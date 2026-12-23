import F2426Q16C160
import F2426Q16C161
import F2426Q16Glue19

namespace ShanDenseSearch.Fano2426Numeric.Q16
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo14624 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 14624 := by
  have pf14544 : Prefix (block B S) G m 14544 := prefixTo14544 coh sub hslots
  have pf14568 : Prefix (block B S) G m 14568 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf14544 pass480
  have pf14592 : Prefix (block B S) G m 14592 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf14568 pass481
  have pf14616 : Prefix (block B S) G m 14616 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf14592 pass482
  have pf14624 : Prefix (block B S) G m 14624 :=
    Fano2424.Fast.extend (len:=8) eok coh sub hslots pf14616 pass483
  exact pf14624

end ShanDenseSearch.Fano2426Numeric.Q16
