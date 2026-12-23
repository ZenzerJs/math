import F2426Q12C368
import F2426Q12C369
import F2426Q12C370
import F2426Q12C371
import F2426Q12C372
import F2426Q12C373
import F2426Q12C374
import F2426Q12C375
import F2426Q12Glue45

namespace ShanDenseSearch.Fano2426Numeric.Q12
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo30096 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 30096 := by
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
  have pf29664 : Prefix (block B S) G m 29664 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf29640 pass1109
  have pf29688 : Prefix (block B S) G m 29688 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf29664 pass1110
  have pf29712 : Prefix (block B S) G m 29712 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf29688 pass1111
  have pf29736 : Prefix (block B S) G m 29736 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf29712 pass1112
  have pf29760 : Prefix (block B S) G m 29760 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf29736 pass1113
  have pf29784 : Prefix (block B S) G m 29784 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf29760 pass1114
  have pf29808 : Prefix (block B S) G m 29808 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf29784 pass1115
  have pf29832 : Prefix (block B S) G m 29832 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf29808 pass1116
  have pf29856 : Prefix (block B S) G m 29856 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf29832 pass1117
  have pf29880 : Prefix (block B S) G m 29880 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf29856 pass1118
  have pf29904 : Prefix (block B S) G m 29904 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf29880 pass1119
  have pf29928 : Prefix (block B S) G m 29928 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf29904 pass1120
  have pf29952 : Prefix (block B S) G m 29952 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf29928 pass1121
  have pf29976 : Prefix (block B S) G m 29976 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf29952 pass1122
  have pf30000 : Prefix (block B S) G m 30000 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf29976 pass1123
  have pf30024 : Prefix (block B S) G m 30024 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf30000 pass1124
  have pf30048 : Prefix (block B S) G m 30048 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf30024 pass1125
  have pf30072 : Prefix (block B S) G m 30072 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf30048 pass1126
  have pf30096 : Prefix (block B S) G m 30096 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf30072 pass1127
  exact pf30096

end ShanDenseSearch.Fano2426Numeric.Q12
