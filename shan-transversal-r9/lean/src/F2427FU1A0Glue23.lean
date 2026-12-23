import F2427FU1A0C184
import F2427FU1A0C185
import F2427FU1A0C186
import F2427FU1A0C187
import F2427FU1A0C188
import F2427FU1A0C189
import F2427FU1A0C190
import F2427FU1A0C191
import F2427FU1A0Glue22

namespace ShanDenseSearch.Fano2427FU1.A0
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo16848 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 16848 := by
  have pf16272 : Prefix (block B S) G m 16272 := prefixTo16272 coh sub hslots
  have pf16296 : Prefix (block B S) G m 16296 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf16272 pass552
  have pf16320 : Prefix (block B S) G m 16320 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf16296 pass553
  have pf16344 : Prefix (block B S) G m 16344 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf16320 pass554
  have pf16368 : Prefix (block B S) G m 16368 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf16344 pass555
  have pf16392 : Prefix (block B S) G m 16392 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf16368 pass556
  have pf16416 : Prefix (block B S) G m 16416 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf16392 pass557
  have pf16440 : Prefix (block B S) G m 16440 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf16416 pass558
  have pf16464 : Prefix (block B S) G m 16464 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf16440 pass559
  have pf16488 : Prefix (block B S) G m 16488 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf16464 pass560
  have pf16512 : Prefix (block B S) G m 16512 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf16488 pass561
  have pf16536 : Prefix (block B S) G m 16536 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf16512 pass562
  have pf16560 : Prefix (block B S) G m 16560 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf16536 pass563
  have pf16584 : Prefix (block B S) G m 16584 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf16560 pass564
  have pf16608 : Prefix (block B S) G m 16608 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf16584 pass565
  have pf16632 : Prefix (block B S) G m 16632 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf16608 pass566
  have pf16656 : Prefix (block B S) G m 16656 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf16632 pass567
  have pf16680 : Prefix (block B S) G m 16680 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf16656 pass568
  have pf16704 : Prefix (block B S) G m 16704 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf16680 pass569
  have pf16728 : Prefix (block B S) G m 16728 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf16704 pass570
  have pf16752 : Prefix (block B S) G m 16752 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf16728 pass571
  have pf16776 : Prefix (block B S) G m 16776 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf16752 pass572
  have pf16800 : Prefix (block B S) G m 16800 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf16776 pass573
  have pf16824 : Prefix (block B S) G m 16824 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf16800 pass574
  have pf16848 : Prefix (block B S) G m 16848 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf16824 pass575
  exact pf16848

end ShanDenseSearch.Fano2427FU1.A0
