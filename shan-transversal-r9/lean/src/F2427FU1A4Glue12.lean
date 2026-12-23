import F2427FU1A4C96
import F2427FU1A4C97
import F2427FU1A4C98
import F2427FU1A4C99
import F2427FU1A4C100
import F2427FU1A4C101
import F2427FU1A4C102
import F2427FU1A4C103
import F2427FU1A4Glue11

namespace ShanDenseSearch.Fano2427FU1.A4
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo10512 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 10512 := by
  have pf9936 : Prefix (block B S) G m 9936 := prefixTo9936 coh sub hslots
  have pf9960 : Prefix (block B S) G m 9960 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf9936 pass288
  have pf9984 : Prefix (block B S) G m 9984 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf9960 pass289
  have pf10008 : Prefix (block B S) G m 10008 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf9984 pass290
  have pf10032 : Prefix (block B S) G m 10032 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf10008 pass291
  have pf10056 : Prefix (block B S) G m 10056 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf10032 pass292
  have pf10080 : Prefix (block B S) G m 10080 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf10056 pass293
  have pf10104 : Prefix (block B S) G m 10104 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf10080 pass294
  have pf10128 : Prefix (block B S) G m 10128 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf10104 pass295
  have pf10152 : Prefix (block B S) G m 10152 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf10128 pass296
  have pf10176 : Prefix (block B S) G m 10176 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf10152 pass297
  have pf10200 : Prefix (block B S) G m 10200 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf10176 pass298
  have pf10224 : Prefix (block B S) G m 10224 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf10200 pass299
  have pf10248 : Prefix (block B S) G m 10248 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf10224 pass300
  have pf10272 : Prefix (block B S) G m 10272 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf10248 pass301
  have pf10296 : Prefix (block B S) G m 10296 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf10272 pass302
  have pf10320 : Prefix (block B S) G m 10320 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf10296 pass303
  have pf10344 : Prefix (block B S) G m 10344 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf10320 pass304
  have pf10368 : Prefix (block B S) G m 10368 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf10344 pass305
  have pf10392 : Prefix (block B S) G m 10392 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf10368 pass306
  have pf10416 : Prefix (block B S) G m 10416 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf10392 pass307
  have pf10440 : Prefix (block B S) G m 10440 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf10416 pass308
  have pf10464 : Prefix (block B S) G m 10464 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf10440 pass309
  have pf10488 : Prefix (block B S) G m 10488 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf10464 pass310
  have pf10512 : Prefix (block B S) G m 10512 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf10488 pass311
  exact pf10512

end ShanDenseSearch.Fano2427FU1.A4
