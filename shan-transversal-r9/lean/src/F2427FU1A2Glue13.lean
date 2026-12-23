import F2427FU1A2C104
import F2427FU1A2C105
import F2427FU1A2C106
import F2427FU1A2C107
import F2427FU1A2C108
import F2427FU1A2C109
import F2427FU1A2C110
import F2427FU1A2C111
import F2427FU1A2Glue12

namespace ShanDenseSearch.Fano2427FU1.A2
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo11088 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 11088 := by
  have pf10512 : Prefix (block B S) G m 10512 := prefixTo10512 coh sub hslots
  have pf10536 : Prefix (block B S) G m 10536 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf10512 pass312
  have pf10560 : Prefix (block B S) G m 10560 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf10536 pass313
  have pf10584 : Prefix (block B S) G m 10584 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf10560 pass314
  have pf10608 : Prefix (block B S) G m 10608 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf10584 pass315
  have pf10632 : Prefix (block B S) G m 10632 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf10608 pass316
  have pf10656 : Prefix (block B S) G m 10656 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf10632 pass317
  have pf10680 : Prefix (block B S) G m 10680 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf10656 pass318
  have pf10704 : Prefix (block B S) G m 10704 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf10680 pass319
  have pf10728 : Prefix (block B S) G m 10728 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf10704 pass320
  have pf10752 : Prefix (block B S) G m 10752 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf10728 pass321
  have pf10776 : Prefix (block B S) G m 10776 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf10752 pass322
  have pf10800 : Prefix (block B S) G m 10800 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf10776 pass323
  have pf10824 : Prefix (block B S) G m 10824 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf10800 pass324
  have pf10848 : Prefix (block B S) G m 10848 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf10824 pass325
  have pf10872 : Prefix (block B S) G m 10872 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf10848 pass326
  have pf10896 : Prefix (block B S) G m 10896 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf10872 pass327
  have pf10920 : Prefix (block B S) G m 10920 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf10896 pass328
  have pf10944 : Prefix (block B S) G m 10944 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf10920 pass329
  have pf10968 : Prefix (block B S) G m 10968 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf10944 pass330
  have pf10992 : Prefix (block B S) G m 10992 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf10968 pass331
  have pf11016 : Prefix (block B S) G m 11016 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf10992 pass332
  have pf11040 : Prefix (block B S) G m 11040 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf11016 pass333
  have pf11064 : Prefix (block B S) G m 11064 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf11040 pass334
  have pf11088 : Prefix (block B S) G m 11088 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf11064 pass335
  exact pf11088

end ShanDenseSearch.Fano2427FU1.A2
