import F2426Q12C416
import F2426Q12C417
import F2426Q12C418
import F2426Q12C419
import F2426Q12C420
import F2426Q12C421
import F2426Q12C422
import F2426Q12C423
import F2426Q12Glue51

namespace ShanDenseSearch.Fano2426Numeric.Q12
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo33552 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 33552 := by
  have pf32976 : Prefix (block B S) G m 32976 := prefixTo32976 coh sub hslots
  have pf33000 : Prefix (block B S) G m 33000 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf32976 pass1248
  have pf33024 : Prefix (block B S) G m 33024 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf33000 pass1249
  have pf33048 : Prefix (block B S) G m 33048 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf33024 pass1250
  have pf33072 : Prefix (block B S) G m 33072 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf33048 pass1251
  have pf33096 : Prefix (block B S) G m 33096 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf33072 pass1252
  have pf33120 : Prefix (block B S) G m 33120 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf33096 pass1253
  have pf33144 : Prefix (block B S) G m 33144 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf33120 pass1254
  have pf33168 : Prefix (block B S) G m 33168 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf33144 pass1255
  have pf33192 : Prefix (block B S) G m 33192 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf33168 pass1256
  have pf33216 : Prefix (block B S) G m 33216 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf33192 pass1257
  have pf33240 : Prefix (block B S) G m 33240 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf33216 pass1258
  have pf33264 : Prefix (block B S) G m 33264 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf33240 pass1259
  have pf33288 : Prefix (block B S) G m 33288 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf33264 pass1260
  have pf33312 : Prefix (block B S) G m 33312 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf33288 pass1261
  have pf33336 : Prefix (block B S) G m 33336 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf33312 pass1262
  have pf33360 : Prefix (block B S) G m 33360 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf33336 pass1263
  have pf33384 : Prefix (block B S) G m 33384 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf33360 pass1264
  have pf33408 : Prefix (block B S) G m 33408 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf33384 pass1265
  have pf33432 : Prefix (block B S) G m 33432 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf33408 pass1266
  have pf33456 : Prefix (block B S) G m 33456 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf33432 pass1267
  have pf33480 : Prefix (block B S) G m 33480 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf33456 pass1268
  have pf33504 : Prefix (block B S) G m 33504 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf33480 pass1269
  have pf33528 : Prefix (block B S) G m 33528 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf33504 pass1270
  have pf33552 : Prefix (block B S) G m 33552 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf33528 pass1271
  exact pf33552

end ShanDenseSearch.Fano2426Numeric.Q12
