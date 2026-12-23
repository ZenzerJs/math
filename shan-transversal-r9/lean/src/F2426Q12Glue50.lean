import F2426Q12C400
import F2426Q12C401
import F2426Q12C402
import F2426Q12C403
import F2426Q12C404
import F2426Q12C405
import F2426Q12C406
import F2426Q12C407
import F2426Q12Glue49

namespace ShanDenseSearch.Fano2426Numeric.Q12
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo32400 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 32400 := by
  have pf31824 : Prefix (block B S) G m 31824 := prefixTo31824 coh sub hslots
  have pf31848 : Prefix (block B S) G m 31848 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf31824 pass1200
  have pf31872 : Prefix (block B S) G m 31872 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf31848 pass1201
  have pf31896 : Prefix (block B S) G m 31896 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf31872 pass1202
  have pf31920 : Prefix (block B S) G m 31920 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf31896 pass1203
  have pf31944 : Prefix (block B S) G m 31944 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf31920 pass1204
  have pf31968 : Prefix (block B S) G m 31968 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf31944 pass1205
  have pf31992 : Prefix (block B S) G m 31992 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf31968 pass1206
  have pf32016 : Prefix (block B S) G m 32016 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf31992 pass1207
  have pf32040 : Prefix (block B S) G m 32040 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf32016 pass1208
  have pf32064 : Prefix (block B S) G m 32064 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf32040 pass1209
  have pf32088 : Prefix (block B S) G m 32088 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf32064 pass1210
  have pf32112 : Prefix (block B S) G m 32112 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf32088 pass1211
  have pf32136 : Prefix (block B S) G m 32136 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf32112 pass1212
  have pf32160 : Prefix (block B S) G m 32160 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf32136 pass1213
  have pf32184 : Prefix (block B S) G m 32184 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf32160 pass1214
  have pf32208 : Prefix (block B S) G m 32208 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf32184 pass1215
  have pf32232 : Prefix (block B S) G m 32232 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf32208 pass1216
  have pf32256 : Prefix (block B S) G m 32256 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf32232 pass1217
  have pf32280 : Prefix (block B S) G m 32280 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf32256 pass1218
  have pf32304 : Prefix (block B S) G m 32304 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf32280 pass1219
  have pf32328 : Prefix (block B S) G m 32328 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf32304 pass1220
  have pf32352 : Prefix (block B S) G m 32352 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf32328 pass1221
  have pf32376 : Prefix (block B S) G m 32376 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf32352 pass1222
  have pf32400 : Prefix (block B S) G m 32400 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf32376 pass1223
  exact pf32400

end ShanDenseSearch.Fano2426Numeric.Q12
