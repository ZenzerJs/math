import F2427FU1A0C128
import F2427FU1A0C129
import F2427FU1A0C130
import F2427FU1A0C131
import F2427FU1A0C132
import F2427FU1A0C133
import F2427FU1A0C134
import F2427FU1A0C135
import F2427FU1A0Glue15

namespace ShanDenseSearch.Fano2427FU1.A0
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo12816 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 12816 := by
  have pf12240 : Prefix (block B S) G m 12240 := prefixTo12240 coh sub hslots
  have pf12264 : Prefix (block B S) G m 12264 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf12240 pass384
  have pf12288 : Prefix (block B S) G m 12288 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf12264 pass385
  have pf12312 : Prefix (block B S) G m 12312 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf12288 pass386
  have pf12336 : Prefix (block B S) G m 12336 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf12312 pass387
  have pf12360 : Prefix (block B S) G m 12360 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf12336 pass388
  have pf12384 : Prefix (block B S) G m 12384 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf12360 pass389
  have pf12408 : Prefix (block B S) G m 12408 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf12384 pass390
  have pf12432 : Prefix (block B S) G m 12432 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf12408 pass391
  have pf12456 : Prefix (block B S) G m 12456 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf12432 pass392
  have pf12480 : Prefix (block B S) G m 12480 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf12456 pass393
  have pf12504 : Prefix (block B S) G m 12504 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf12480 pass394
  have pf12528 : Prefix (block B S) G m 12528 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf12504 pass395
  have pf12552 : Prefix (block B S) G m 12552 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf12528 pass396
  have pf12576 : Prefix (block B S) G m 12576 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf12552 pass397
  have pf12600 : Prefix (block B S) G m 12600 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf12576 pass398
  have pf12624 : Prefix (block B S) G m 12624 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf12600 pass399
  have pf12648 : Prefix (block B S) G m 12648 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf12624 pass400
  have pf12672 : Prefix (block B S) G m 12672 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf12648 pass401
  have pf12696 : Prefix (block B S) G m 12696 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf12672 pass402
  have pf12720 : Prefix (block B S) G m 12720 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf12696 pass403
  have pf12744 : Prefix (block B S) G m 12744 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf12720 pass404
  have pf12768 : Prefix (block B S) G m 12768 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf12744 pass405
  have pf12792 : Prefix (block B S) G m 12792 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf12768 pass406
  have pf12816 : Prefix (block B S) G m 12816 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf12792 pass407
  exact pf12816

end ShanDenseSearch.Fano2427FU1.A0
