import F2427FU1A1C176
import F2427FU1A1C177
import F2427FU1A1C178
import F2427FU1A1C179
import F2427FU1A1C180
import F2427FU1A1C181
import F2427FU1A1C182
import F2427FU1A1C183
import F2427FU1A1Glue21

namespace ShanDenseSearch.Fano2427FU1.A1
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo16272 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 16272 := by
  have pf15696 : Prefix (block B S) G m 15696 := prefixTo15696 coh sub hslots
  have pf15720 : Prefix (block B S) G m 15720 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf15696 pass528
  have pf15744 : Prefix (block B S) G m 15744 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf15720 pass529
  have pf15768 : Prefix (block B S) G m 15768 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf15744 pass530
  have pf15792 : Prefix (block B S) G m 15792 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf15768 pass531
  have pf15816 : Prefix (block B S) G m 15816 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf15792 pass532
  have pf15840 : Prefix (block B S) G m 15840 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf15816 pass533
  have pf15864 : Prefix (block B S) G m 15864 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf15840 pass534
  have pf15888 : Prefix (block B S) G m 15888 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf15864 pass535
  have pf15912 : Prefix (block B S) G m 15912 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf15888 pass536
  have pf15936 : Prefix (block B S) G m 15936 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf15912 pass537
  have pf15960 : Prefix (block B S) G m 15960 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf15936 pass538
  have pf15984 : Prefix (block B S) G m 15984 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf15960 pass539
  have pf16008 : Prefix (block B S) G m 16008 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf15984 pass540
  have pf16032 : Prefix (block B S) G m 16032 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf16008 pass541
  have pf16056 : Prefix (block B S) G m 16056 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf16032 pass542
  have pf16080 : Prefix (block B S) G m 16080 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf16056 pass543
  have pf16104 : Prefix (block B S) G m 16104 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf16080 pass544
  have pf16128 : Prefix (block B S) G m 16128 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf16104 pass545
  have pf16152 : Prefix (block B S) G m 16152 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf16128 pass546
  have pf16176 : Prefix (block B S) G m 16176 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf16152 pass547
  have pf16200 : Prefix (block B S) G m 16200 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf16176 pass548
  have pf16224 : Prefix (block B S) G m 16224 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf16200 pass549
  have pf16248 : Prefix (block B S) G m 16248 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf16224 pass550
  have pf16272 : Prefix (block B S) G m 16272 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf16248 pass551
  exact pf16272

end ShanDenseSearch.Fano2427FU1.A1
