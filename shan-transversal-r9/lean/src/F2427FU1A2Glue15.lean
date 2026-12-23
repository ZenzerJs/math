import F2427FU1A2C120
import F2427FU1A2C121
import F2427FU1A2C122
import F2427FU1A2C123
import F2427FU1A2C124
import F2427FU1A2Glue14

namespace ShanDenseSearch.Fano2427FU1.A2
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo11954 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 11954 := by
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
  have pf11954 : Prefix (block B S) G m 11954 :=
    Fano2424.Fast.extend (len:=2) eok coh sub hslots pf11952 pass372
  exact pf11954

end ShanDenseSearch.Fano2427FU1.A2
