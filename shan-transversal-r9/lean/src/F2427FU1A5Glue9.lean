import F2427FU1A5C72
import F2427FU1A5C73
import F2427FU1A5C74
import F2427FU1A5C75
import F2427FU1A5C76
import F2427FU1A5C77
import F2427FU1A5C78
import F2427FU1A5C79
import F2427FU1A5Glue8

namespace ShanDenseSearch.Fano2427FU1.A5
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo8784 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 8784 := by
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
  have pf8352 : Prefix (block B S) G m 8352 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf8328 pass221
  have pf8376 : Prefix (block B S) G m 8376 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf8352 pass222
  have pf8400 : Prefix (block B S) G m 8400 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf8376 pass223
  have pf8424 : Prefix (block B S) G m 8424 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf8400 pass224
  have pf8448 : Prefix (block B S) G m 8448 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf8424 pass225
  have pf8472 : Prefix (block B S) G m 8472 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf8448 pass226
  have pf8496 : Prefix (block B S) G m 8496 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf8472 pass227
  have pf8520 : Prefix (block B S) G m 8520 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf8496 pass228
  have pf8544 : Prefix (block B S) G m 8544 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf8520 pass229
  have pf8568 : Prefix (block B S) G m 8568 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf8544 pass230
  have pf8592 : Prefix (block B S) G m 8592 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf8568 pass231
  have pf8616 : Prefix (block B S) G m 8616 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf8592 pass232
  have pf8640 : Prefix (block B S) G m 8640 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf8616 pass233
  have pf8664 : Prefix (block B S) G m 8664 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf8640 pass234
  have pf8688 : Prefix (block B S) G m 8688 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf8664 pass235
  have pf8712 : Prefix (block B S) G m 8712 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf8688 pass236
  have pf8736 : Prefix (block B S) G m 8736 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf8712 pass237
  have pf8760 : Prefix (block B S) G m 8760 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf8736 pass238
  have pf8784 : Prefix (block B S) G m 8784 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf8760 pass239
  exact pf8784

end ShanDenseSearch.Fano2427FU1.A5
