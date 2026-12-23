import F2427FU1A1C160
import F2427FU1A1C161
import F2427FU1A1C162
import F2427FU1A1C163
import F2427FU1A1C164
import F2427FU1A1C165
import F2427FU1A1C166
import F2427FU1A1C167
import F2427FU1A1Glue19

namespace ShanDenseSearch.Fano2427FU1.A1
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo15120 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 15120 := by
  have pf14544 : Prefix (block B S) G m 14544 := prefixTo14544 coh sub hslots
  have pf14568 : Prefix (block B S) G m 14568 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf14544 pass480
  have pf14592 : Prefix (block B S) G m 14592 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf14568 pass481
  have pf14616 : Prefix (block B S) G m 14616 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf14592 pass482
  have pf14640 : Prefix (block B S) G m 14640 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf14616 pass483
  have pf14664 : Prefix (block B S) G m 14664 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf14640 pass484
  have pf14688 : Prefix (block B S) G m 14688 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf14664 pass485
  have pf14712 : Prefix (block B S) G m 14712 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf14688 pass486
  have pf14736 : Prefix (block B S) G m 14736 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf14712 pass487
  have pf14760 : Prefix (block B S) G m 14760 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf14736 pass488
  have pf14784 : Prefix (block B S) G m 14784 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf14760 pass489
  have pf14808 : Prefix (block B S) G m 14808 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf14784 pass490
  have pf14832 : Prefix (block B S) G m 14832 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf14808 pass491
  have pf14856 : Prefix (block B S) G m 14856 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf14832 pass492
  have pf14880 : Prefix (block B S) G m 14880 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf14856 pass493
  have pf14904 : Prefix (block B S) G m 14904 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf14880 pass494
  have pf14928 : Prefix (block B S) G m 14928 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf14904 pass495
  have pf14952 : Prefix (block B S) G m 14952 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf14928 pass496
  have pf14976 : Prefix (block B S) G m 14976 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf14952 pass497
  have pf15000 : Prefix (block B S) G m 15000 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf14976 pass498
  have pf15024 : Prefix (block B S) G m 15024 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf15000 pass499
  have pf15048 : Prefix (block B S) G m 15048 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf15024 pass500
  have pf15072 : Prefix (block B S) G m 15072 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf15048 pass501
  have pf15096 : Prefix (block B S) G m 15096 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf15072 pass502
  have pf15120 : Prefix (block B S) G m 15120 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf15096 pass503
  exact pf15120

end ShanDenseSearch.Fano2427FU1.A1
