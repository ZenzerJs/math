import F2426Q12C432
import F2426Q12C433
import F2426Q12C434
import F2426Q12C435
import F2426Q12C436
import F2426Q12C437
import F2426Q12C438
import F2426Q12C439
import F2426Q12Glue53

namespace ShanDenseSearch.Fano2426Numeric.Q12
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo34704 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 34704 := by
  have pf34128 : Prefix (block B S) G m 34128 := prefixTo34128 coh sub hslots
  have pf34152 : Prefix (block B S) G m 34152 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf34128 pass1296
  have pf34176 : Prefix (block B S) G m 34176 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf34152 pass1297
  have pf34200 : Prefix (block B S) G m 34200 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf34176 pass1298
  have pf34224 : Prefix (block B S) G m 34224 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf34200 pass1299
  have pf34248 : Prefix (block B S) G m 34248 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf34224 pass1300
  have pf34272 : Prefix (block B S) G m 34272 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf34248 pass1301
  have pf34296 : Prefix (block B S) G m 34296 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf34272 pass1302
  have pf34320 : Prefix (block B S) G m 34320 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf34296 pass1303
  have pf34344 : Prefix (block B S) G m 34344 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf34320 pass1304
  have pf34368 : Prefix (block B S) G m 34368 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf34344 pass1305
  have pf34392 : Prefix (block B S) G m 34392 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf34368 pass1306
  have pf34416 : Prefix (block B S) G m 34416 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf34392 pass1307
  have pf34440 : Prefix (block B S) G m 34440 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf34416 pass1308
  have pf34464 : Prefix (block B S) G m 34464 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf34440 pass1309
  have pf34488 : Prefix (block B S) G m 34488 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf34464 pass1310
  have pf34512 : Prefix (block B S) G m 34512 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf34488 pass1311
  have pf34536 : Prefix (block B S) G m 34536 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf34512 pass1312
  have pf34560 : Prefix (block B S) G m 34560 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf34536 pass1313
  have pf34584 : Prefix (block B S) G m 34584 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf34560 pass1314
  have pf34608 : Prefix (block B S) G m 34608 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf34584 pass1315
  have pf34632 : Prefix (block B S) G m 34632 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf34608 pass1316
  have pf34656 : Prefix (block B S) G m 34656 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf34632 pass1317
  have pf34680 : Prefix (block B S) G m 34680 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf34656 pass1318
  have pf34704 : Prefix (block B S) G m 34704 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf34680 pass1319
  exact pf34704

end ShanDenseSearch.Fano2426Numeric.Q12
