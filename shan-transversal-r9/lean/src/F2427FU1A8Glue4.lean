import F2427FU1A8C32
import F2427FU1A8C33
import F2427FU1A8C34
import F2427FU1A8C35
import F2427FU1A8Glue3

namespace ShanDenseSearch.Fano2427FU1.A8
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo5100 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 5100 := by
  have pf4608 : Prefix (block B S) G m 4608 := prefixTo4608 coh sub hslots
  have pf4656 : Prefix (block B S) G m 4656 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf4608 pass96
  have pf4704 : Prefix (block B S) G m 4704 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf4656 pass97
  have pf4752 : Prefix (block B S) G m 4752 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf4704 pass98
  have pf4800 : Prefix (block B S) G m 4800 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf4752 pass99
  have pf4848 : Prefix (block B S) G m 4848 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf4800 pass100
  have pf4896 : Prefix (block B S) G m 4896 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf4848 pass101
  have pf4944 : Prefix (block B S) G m 4944 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf4896 pass102
  have pf4992 : Prefix (block B S) G m 4992 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf4944 pass103
  have pf5040 : Prefix (block B S) G m 5040 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf4992 pass104
  have pf5088 : Prefix (block B S) G m 5088 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf5040 pass105
  have pf5100 : Prefix (block B S) G m 5100 :=
    Fano2424.Fast.extend (len:=12) eok coh sub hslots pf5088 pass106
  exact pf5100

end ShanDenseSearch.Fano2427FU1.A8
