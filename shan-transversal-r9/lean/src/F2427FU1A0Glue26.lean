import F2427FU1A0C208
import F2427FU1A0C209
import F2427FU1A0C210
import F2427FU1A0C211
import F2427FU1A0C212
import F2427FU1A0C213
import F2427FU1A0C214
import F2427FU1A0C215
import F2427FU1A0Glue25

namespace ShanDenseSearch.Fano2427FU1.A0
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo18576 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 18576 := by
  have pf18000 : Prefix (block B S) G m 18000 := prefixTo18000 coh sub hslots
  have pf18024 : Prefix (block B S) G m 18024 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf18000 pass624
  have pf18048 : Prefix (block B S) G m 18048 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf18024 pass625
  have pf18072 : Prefix (block B S) G m 18072 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf18048 pass626
  have pf18096 : Prefix (block B S) G m 18096 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf18072 pass627
  have pf18120 : Prefix (block B S) G m 18120 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf18096 pass628
  have pf18144 : Prefix (block B S) G m 18144 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf18120 pass629
  have pf18168 : Prefix (block B S) G m 18168 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf18144 pass630
  have pf18192 : Prefix (block B S) G m 18192 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf18168 pass631
  have pf18216 : Prefix (block B S) G m 18216 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf18192 pass632
  have pf18240 : Prefix (block B S) G m 18240 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf18216 pass633
  have pf18264 : Prefix (block B S) G m 18264 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf18240 pass634
  have pf18288 : Prefix (block B S) G m 18288 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf18264 pass635
  have pf18312 : Prefix (block B S) G m 18312 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf18288 pass636
  have pf18336 : Prefix (block B S) G m 18336 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf18312 pass637
  have pf18360 : Prefix (block B S) G m 18360 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf18336 pass638
  have pf18384 : Prefix (block B S) G m 18384 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf18360 pass639
  have pf18408 : Prefix (block B S) G m 18408 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf18384 pass640
  have pf18432 : Prefix (block B S) G m 18432 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf18408 pass641
  have pf18456 : Prefix (block B S) G m 18456 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf18432 pass642
  have pf18480 : Prefix (block B S) G m 18480 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf18456 pass643
  have pf18504 : Prefix (block B S) G m 18504 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf18480 pass644
  have pf18528 : Prefix (block B S) G m 18528 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf18504 pass645
  have pf18552 : Prefix (block B S) G m 18552 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf18528 pass646
  have pf18576 : Prefix (block B S) G m 18576 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf18552 pass647
  exact pf18576

end ShanDenseSearch.Fano2427FU1.A0
