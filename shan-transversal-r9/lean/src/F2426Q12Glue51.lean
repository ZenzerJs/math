import F2426Q12C408
import F2426Q12C409
import F2426Q12C410
import F2426Q12C411
import F2426Q12C412
import F2426Q12C413
import F2426Q12C414
import F2426Q12C415
import F2426Q12Glue50

namespace ShanDenseSearch.Fano2426Numeric.Q12
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo32976 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 32976 := by
  have pf32400 : Prefix (block B S) G m 32400 := prefixTo32400 coh sub hslots
  have pf32424 : Prefix (block B S) G m 32424 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf32400 pass1224
  have pf32448 : Prefix (block B S) G m 32448 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf32424 pass1225
  have pf32472 : Prefix (block B S) G m 32472 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf32448 pass1226
  have pf32496 : Prefix (block B S) G m 32496 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf32472 pass1227
  have pf32520 : Prefix (block B S) G m 32520 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf32496 pass1228
  have pf32544 : Prefix (block B S) G m 32544 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf32520 pass1229
  have pf32568 : Prefix (block B S) G m 32568 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf32544 pass1230
  have pf32592 : Prefix (block B S) G m 32592 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf32568 pass1231
  have pf32616 : Prefix (block B S) G m 32616 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf32592 pass1232
  have pf32640 : Prefix (block B S) G m 32640 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf32616 pass1233
  have pf32664 : Prefix (block B S) G m 32664 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf32640 pass1234
  have pf32688 : Prefix (block B S) G m 32688 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf32664 pass1235
  have pf32712 : Prefix (block B S) G m 32712 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf32688 pass1236
  have pf32736 : Prefix (block B S) G m 32736 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf32712 pass1237
  have pf32760 : Prefix (block B S) G m 32760 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf32736 pass1238
  have pf32784 : Prefix (block B S) G m 32784 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf32760 pass1239
  have pf32808 : Prefix (block B S) G m 32808 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf32784 pass1240
  have pf32832 : Prefix (block B S) G m 32832 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf32808 pass1241
  have pf32856 : Prefix (block B S) G m 32856 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf32832 pass1242
  have pf32880 : Prefix (block B S) G m 32880 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf32856 pass1243
  have pf32904 : Prefix (block B S) G m 32904 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf32880 pass1244
  have pf32928 : Prefix (block B S) G m 32928 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf32904 pass1245
  have pf32952 : Prefix (block B S) G m 32952 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf32928 pass1246
  have pf32976 : Prefix (block B S) G m 32976 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf32952 pass1247
  exact pf32976

end ShanDenseSearch.Fano2426Numeric.Q12
