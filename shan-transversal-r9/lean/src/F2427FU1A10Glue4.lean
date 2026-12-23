import F2427FU1A10C32
import F2427FU1A10C33
import F2427FU1A10C34
import F2427FU1A10C35
import F2427FU1A10C36
import F2427FU1A10C37
import F2427FU1A10C38
import F2427FU1A10C39
import F2427FU1A10Glue3

namespace ShanDenseSearch.Fano2427FU1.A10
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo5760 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 5760 := by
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
  have pf5136 : Prefix (block B S) G m 5136 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf5088 pass106
  have pf5184 : Prefix (block B S) G m 5184 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf5136 pass107
  have pf5232 : Prefix (block B S) G m 5232 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf5184 pass108
  have pf5280 : Prefix (block B S) G m 5280 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf5232 pass109
  have pf5328 : Prefix (block B S) G m 5328 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf5280 pass110
  have pf5376 : Prefix (block B S) G m 5376 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf5328 pass111
  have pf5424 : Prefix (block B S) G m 5424 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf5376 pass112
  have pf5472 : Prefix (block B S) G m 5472 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf5424 pass113
  have pf5520 : Prefix (block B S) G m 5520 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf5472 pass114
  have pf5568 : Prefix (block B S) G m 5568 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf5520 pass115
  have pf5616 : Prefix (block B S) G m 5616 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf5568 pass116
  have pf5664 : Prefix (block B S) G m 5664 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf5616 pass117
  have pf5712 : Prefix (block B S) G m 5712 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf5664 pass118
  have pf5760 : Prefix (block B S) G m 5760 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf5712 pass119
  exact pf5760

end ShanDenseSearch.Fano2427FU1.A10
