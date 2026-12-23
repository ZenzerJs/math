import F2427FU1A1C192
import F2427FU1A1C193
import F2427FU1A1C194
import F2427FU1A1C195
import F2427FU1A1C196
import F2427FU1A1C197
import F2427FU1A1C198
import F2427FU1A1C199
import F2427FU1A1Glue23

namespace ShanDenseSearch.Fano2427FU1.A1
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo17424 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 17424 := by
  have pf16848 : Prefix (block B S) G m 16848 := prefixTo16848 coh sub hslots
  have pf16872 : Prefix (block B S) G m 16872 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf16848 pass576
  have pf16896 : Prefix (block B S) G m 16896 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf16872 pass577
  have pf16920 : Prefix (block B S) G m 16920 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf16896 pass578
  have pf16944 : Prefix (block B S) G m 16944 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf16920 pass579
  have pf16968 : Prefix (block B S) G m 16968 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf16944 pass580
  have pf16992 : Prefix (block B S) G m 16992 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf16968 pass581
  have pf17016 : Prefix (block B S) G m 17016 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf16992 pass582
  have pf17040 : Prefix (block B S) G m 17040 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf17016 pass583
  have pf17064 : Prefix (block B S) G m 17064 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf17040 pass584
  have pf17088 : Prefix (block B S) G m 17088 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf17064 pass585
  have pf17112 : Prefix (block B S) G m 17112 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf17088 pass586
  have pf17136 : Prefix (block B S) G m 17136 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf17112 pass587
  have pf17160 : Prefix (block B S) G m 17160 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf17136 pass588
  have pf17184 : Prefix (block B S) G m 17184 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf17160 pass589
  have pf17208 : Prefix (block B S) G m 17208 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf17184 pass590
  have pf17232 : Prefix (block B S) G m 17232 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf17208 pass591
  have pf17256 : Prefix (block B S) G m 17256 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf17232 pass592
  have pf17280 : Prefix (block B S) G m 17280 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf17256 pass593
  have pf17304 : Prefix (block B S) G m 17304 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf17280 pass594
  have pf17328 : Prefix (block B S) G m 17328 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf17304 pass595
  have pf17352 : Prefix (block B S) G m 17352 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf17328 pass596
  have pf17376 : Prefix (block B S) G m 17376 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf17352 pass597
  have pf17400 : Prefix (block B S) G m 17400 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf17376 pass598
  have pf17424 : Prefix (block B S) G m 17424 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf17400 pass599
  exact pf17424

end ShanDenseSearch.Fano2427FU1.A1
