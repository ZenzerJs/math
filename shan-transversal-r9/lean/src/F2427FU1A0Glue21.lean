import F2427FU1A0C168
import F2427FU1A0C169
import F2427FU1A0C170
import F2427FU1A0C171
import F2427FU1A0C172
import F2427FU1A0C173
import F2427FU1A0C174
import F2427FU1A0C175
import F2427FU1A0Glue20

namespace ShanDenseSearch.Fano2427FU1.A0
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo15696 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 15696 := by
  have pf15120 : Prefix (block B S) G m 15120 := prefixTo15120 coh sub hslots
  have pf15144 : Prefix (block B S) G m 15144 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf15120 pass504
  have pf15168 : Prefix (block B S) G m 15168 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf15144 pass505
  have pf15192 : Prefix (block B S) G m 15192 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf15168 pass506
  have pf15216 : Prefix (block B S) G m 15216 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf15192 pass507
  have pf15240 : Prefix (block B S) G m 15240 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf15216 pass508
  have pf15264 : Prefix (block B S) G m 15264 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf15240 pass509
  have pf15288 : Prefix (block B S) G m 15288 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf15264 pass510
  have pf15312 : Prefix (block B S) G m 15312 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf15288 pass511
  have pf15336 : Prefix (block B S) G m 15336 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf15312 pass512
  have pf15360 : Prefix (block B S) G m 15360 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf15336 pass513
  have pf15384 : Prefix (block B S) G m 15384 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf15360 pass514
  have pf15408 : Prefix (block B S) G m 15408 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf15384 pass515
  have pf15432 : Prefix (block B S) G m 15432 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf15408 pass516
  have pf15456 : Prefix (block B S) G m 15456 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf15432 pass517
  have pf15480 : Prefix (block B S) G m 15480 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf15456 pass518
  have pf15504 : Prefix (block B S) G m 15504 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf15480 pass519
  have pf15528 : Prefix (block B S) G m 15528 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf15504 pass520
  have pf15552 : Prefix (block B S) G m 15552 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf15528 pass521
  have pf15576 : Prefix (block B S) G m 15576 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf15552 pass522
  have pf15600 : Prefix (block B S) G m 15600 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf15576 pass523
  have pf15624 : Prefix (block B S) G m 15624 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf15600 pass524
  have pf15648 : Prefix (block B S) G m 15648 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf15624 pass525
  have pf15672 : Prefix (block B S) G m 15672 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf15648 pass526
  have pf15696 : Prefix (block B S) G m 15696 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf15672 pass527
  exact pf15696

end ShanDenseSearch.Fano2427FU1.A0
