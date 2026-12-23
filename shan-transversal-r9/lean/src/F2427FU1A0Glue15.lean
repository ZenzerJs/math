import F2427FU1A0C120
import F2427FU1A0C121
import F2427FU1A0C122
import F2427FU1A0C123
import F2427FU1A0C124
import F2427FU1A0C125
import F2427FU1A0C126
import F2427FU1A0C127
import F2427FU1A0Glue14

namespace ShanDenseSearch.Fano2427FU1.A0
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo12240 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 12240 := by
  have pf11664 : Prefix (block B S) G m 11664 := prefixTo11664 coh sub hslots
  have pf11688 : Prefix (block B S) G m 11688 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf11664 pass360
  have pf11712 : Prefix (block B S) G m 11712 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf11688 pass361
  have pf11736 : Prefix (block B S) G m 11736 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf11712 pass362
  have pf11760 : Prefix (block B S) G m 11760 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf11736 pass363
  have pf11784 : Prefix (block B S) G m 11784 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf11760 pass364
  have pf11808 : Prefix (block B S) G m 11808 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf11784 pass365
  have pf11832 : Prefix (block B S) G m 11832 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf11808 pass366
  have pf11856 : Prefix (block B S) G m 11856 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf11832 pass367
  have pf11880 : Prefix (block B S) G m 11880 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf11856 pass368
  have pf11904 : Prefix (block B S) G m 11904 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf11880 pass369
  have pf11928 : Prefix (block B S) G m 11928 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf11904 pass370
  have pf11952 : Prefix (block B S) G m 11952 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf11928 pass371
  have pf11976 : Prefix (block B S) G m 11976 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf11952 pass372
  have pf12000 : Prefix (block B S) G m 12000 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf11976 pass373
  have pf12024 : Prefix (block B S) G m 12024 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf12000 pass374
  have pf12048 : Prefix (block B S) G m 12048 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf12024 pass375
  have pf12072 : Prefix (block B S) G m 12072 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf12048 pass376
  have pf12096 : Prefix (block B S) G m 12096 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf12072 pass377
  have pf12120 : Prefix (block B S) G m 12120 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf12096 pass378
  have pf12144 : Prefix (block B S) G m 12144 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf12120 pass379
  have pf12168 : Prefix (block B S) G m 12168 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf12144 pass380
  have pf12192 : Prefix (block B S) G m 12192 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf12168 pass381
  have pf12216 : Prefix (block B S) G m 12216 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf12192 pass382
  have pf12240 : Prefix (block B S) G m 12240 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf12216 pass383
  exact pf12240

end ShanDenseSearch.Fano2427FU1.A0
