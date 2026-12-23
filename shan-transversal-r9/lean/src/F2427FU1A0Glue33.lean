import F2427FU1A0C264
import F2427FU1A0C265
import F2427FU1A0C266
import F2427FU1A0C267
import F2427FU1A0C268
import F2427FU1A0C269
import F2427FU1A0C270
import F2427FU1A0C271
import F2427FU1A0Glue32

namespace ShanDenseSearch.Fano2427FU1.A0
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo22608 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 22608 := by
  have pf22032 : Prefix (block B S) G m 22032 := prefixTo22032 coh sub hslots
  have pf22056 : Prefix (block B S) G m 22056 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf22032 pass792
  have pf22080 : Prefix (block B S) G m 22080 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf22056 pass793
  have pf22104 : Prefix (block B S) G m 22104 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf22080 pass794
  have pf22128 : Prefix (block B S) G m 22128 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf22104 pass795
  have pf22152 : Prefix (block B S) G m 22152 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf22128 pass796
  have pf22176 : Prefix (block B S) G m 22176 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf22152 pass797
  have pf22200 : Prefix (block B S) G m 22200 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf22176 pass798
  have pf22224 : Prefix (block B S) G m 22224 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf22200 pass799
  have pf22248 : Prefix (block B S) G m 22248 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf22224 pass800
  have pf22272 : Prefix (block B S) G m 22272 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf22248 pass801
  have pf22296 : Prefix (block B S) G m 22296 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf22272 pass802
  have pf22320 : Prefix (block B S) G m 22320 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf22296 pass803
  have pf22344 : Prefix (block B S) G m 22344 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf22320 pass804
  have pf22368 : Prefix (block B S) G m 22368 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf22344 pass805
  have pf22392 : Prefix (block B S) G m 22392 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf22368 pass806
  have pf22416 : Prefix (block B S) G m 22416 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf22392 pass807
  have pf22440 : Prefix (block B S) G m 22440 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf22416 pass808
  have pf22464 : Prefix (block B S) G m 22464 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf22440 pass809
  have pf22488 : Prefix (block B S) G m 22488 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf22464 pass810
  have pf22512 : Prefix (block B S) G m 22512 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf22488 pass811
  have pf22536 : Prefix (block B S) G m 22536 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf22512 pass812
  have pf22560 : Prefix (block B S) G m 22560 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf22536 pass813
  have pf22584 : Prefix (block B S) G m 22584 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf22560 pass814
  have pf22608 : Prefix (block B S) G m 22608 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf22584 pass815
  exact pf22608

end ShanDenseSearch.Fano2427FU1.A0
