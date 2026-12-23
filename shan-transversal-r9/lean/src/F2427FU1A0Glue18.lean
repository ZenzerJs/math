import F2427FU1A0C144
import F2427FU1A0C145
import F2427FU1A0C146
import F2427FU1A0C147
import F2427FU1A0C148
import F2427FU1A0C149
import F2427FU1A0C150
import F2427FU1A0C151
import F2427FU1A0Glue17

namespace ShanDenseSearch.Fano2427FU1.A0
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo13968 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 13968 := by
  have pf13392 : Prefix (block B S) G m 13392 := prefixTo13392 coh sub hslots
  have pf13416 : Prefix (block B S) G m 13416 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf13392 pass432
  have pf13440 : Prefix (block B S) G m 13440 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf13416 pass433
  have pf13464 : Prefix (block B S) G m 13464 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf13440 pass434
  have pf13488 : Prefix (block B S) G m 13488 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf13464 pass435
  have pf13512 : Prefix (block B S) G m 13512 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf13488 pass436
  have pf13536 : Prefix (block B S) G m 13536 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf13512 pass437
  have pf13560 : Prefix (block B S) G m 13560 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf13536 pass438
  have pf13584 : Prefix (block B S) G m 13584 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf13560 pass439
  have pf13608 : Prefix (block B S) G m 13608 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf13584 pass440
  have pf13632 : Prefix (block B S) G m 13632 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf13608 pass441
  have pf13656 : Prefix (block B S) G m 13656 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf13632 pass442
  have pf13680 : Prefix (block B S) G m 13680 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf13656 pass443
  have pf13704 : Prefix (block B S) G m 13704 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf13680 pass444
  have pf13728 : Prefix (block B S) G m 13728 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf13704 pass445
  have pf13752 : Prefix (block B S) G m 13752 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf13728 pass446
  have pf13776 : Prefix (block B S) G m 13776 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf13752 pass447
  have pf13800 : Prefix (block B S) G m 13800 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf13776 pass448
  have pf13824 : Prefix (block B S) G m 13824 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf13800 pass449
  have pf13848 : Prefix (block B S) G m 13848 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf13824 pass450
  have pf13872 : Prefix (block B S) G m 13872 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf13848 pass451
  have pf13896 : Prefix (block B S) G m 13896 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf13872 pass452
  have pf13920 : Prefix (block B S) G m 13920 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf13896 pass453
  have pf13944 : Prefix (block B S) G m 13944 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf13920 pass454
  have pf13968 : Prefix (block B S) G m 13968 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf13944 pass455
  exact pf13968

end ShanDenseSearch.Fano2427FU1.A0
