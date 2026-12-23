import F2427FU1A0C136
import F2427FU1A0C137
import F2427FU1A0C138
import F2427FU1A0C139
import F2427FU1A0C140
import F2427FU1A0C141
import F2427FU1A0C142
import F2427FU1A0C143
import F2427FU1A0Glue16

namespace ShanDenseSearch.Fano2427FU1.A0
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo13392 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 13392 := by
  have pf12816 : Prefix (block B S) G m 12816 := prefixTo12816 coh sub hslots
  have pf12840 : Prefix (block B S) G m 12840 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf12816 pass408
  have pf12864 : Prefix (block B S) G m 12864 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf12840 pass409
  have pf12888 : Prefix (block B S) G m 12888 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf12864 pass410
  have pf12912 : Prefix (block B S) G m 12912 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf12888 pass411
  have pf12936 : Prefix (block B S) G m 12936 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf12912 pass412
  have pf12960 : Prefix (block B S) G m 12960 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf12936 pass413
  have pf12984 : Prefix (block B S) G m 12984 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf12960 pass414
  have pf13008 : Prefix (block B S) G m 13008 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf12984 pass415
  have pf13032 : Prefix (block B S) G m 13032 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf13008 pass416
  have pf13056 : Prefix (block B S) G m 13056 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf13032 pass417
  have pf13080 : Prefix (block B S) G m 13080 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf13056 pass418
  have pf13104 : Prefix (block B S) G m 13104 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf13080 pass419
  have pf13128 : Prefix (block B S) G m 13128 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf13104 pass420
  have pf13152 : Prefix (block B S) G m 13152 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf13128 pass421
  have pf13176 : Prefix (block B S) G m 13176 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf13152 pass422
  have pf13200 : Prefix (block B S) G m 13200 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf13176 pass423
  have pf13224 : Prefix (block B S) G m 13224 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf13200 pass424
  have pf13248 : Prefix (block B S) G m 13248 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf13224 pass425
  have pf13272 : Prefix (block B S) G m 13272 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf13248 pass426
  have pf13296 : Prefix (block B S) G m 13296 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf13272 pass427
  have pf13320 : Prefix (block B S) G m 13320 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf13296 pass428
  have pf13344 : Prefix (block B S) G m 13344 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf13320 pass429
  have pf13368 : Prefix (block B S) G m 13368 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf13344 pass430
  have pf13392 : Prefix (block B S) G m 13392 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf13368 pass431
  exact pf13392

end ShanDenseSearch.Fano2427FU1.A0
