import F2427FU1A0C224
import F2427FU1A0C225
import F2427FU1A0C226
import F2427FU1A0C227
import F2427FU1A0C228
import F2427FU1A0C229
import F2427FU1A0C230
import F2427FU1A0C231
import F2427FU1A0Glue27

namespace ShanDenseSearch.Fano2427FU1.A0
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo19728 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 19728 := by
  have pf19152 : Prefix (block B S) G m 19152 := prefixTo19152 coh sub hslots
  have pf19176 : Prefix (block B S) G m 19176 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf19152 pass672
  have pf19200 : Prefix (block B S) G m 19200 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf19176 pass673
  have pf19224 : Prefix (block B S) G m 19224 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf19200 pass674
  have pf19248 : Prefix (block B S) G m 19248 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf19224 pass675
  have pf19272 : Prefix (block B S) G m 19272 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf19248 pass676
  have pf19296 : Prefix (block B S) G m 19296 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf19272 pass677
  have pf19320 : Prefix (block B S) G m 19320 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf19296 pass678
  have pf19344 : Prefix (block B S) G m 19344 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf19320 pass679
  have pf19368 : Prefix (block B S) G m 19368 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf19344 pass680
  have pf19392 : Prefix (block B S) G m 19392 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf19368 pass681
  have pf19416 : Prefix (block B S) G m 19416 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf19392 pass682
  have pf19440 : Prefix (block B S) G m 19440 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf19416 pass683
  have pf19464 : Prefix (block B S) G m 19464 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf19440 pass684
  have pf19488 : Prefix (block B S) G m 19488 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf19464 pass685
  have pf19512 : Prefix (block B S) G m 19512 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf19488 pass686
  have pf19536 : Prefix (block B S) G m 19536 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf19512 pass687
  have pf19560 : Prefix (block B S) G m 19560 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf19536 pass688
  have pf19584 : Prefix (block B S) G m 19584 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf19560 pass689
  have pf19608 : Prefix (block B S) G m 19608 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf19584 pass690
  have pf19632 : Prefix (block B S) G m 19632 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf19608 pass691
  have pf19656 : Prefix (block B S) G m 19656 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf19632 pass692
  have pf19680 : Prefix (block B S) G m 19680 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf19656 pass693
  have pf19704 : Prefix (block B S) G m 19704 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf19680 pass694
  have pf19728 : Prefix (block B S) G m 19728 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf19704 pass695
  exact pf19728

end ShanDenseSearch.Fano2427FU1.A0
