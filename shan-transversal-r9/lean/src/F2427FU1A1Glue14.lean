import F2427FU1A1C112
import F2427FU1A1C113
import F2427FU1A1C114
import F2427FU1A1C115
import F2427FU1A1C116
import F2427FU1A1C117
import F2427FU1A1C118
import F2427FU1A1C119
import F2427FU1A1Glue13

namespace ShanDenseSearch.Fano2427FU1.A1
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo11664 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 11664 := by
  have pf11088 : Prefix (block B S) G m 11088 := prefixTo11088 coh sub hslots
  have pf11112 : Prefix (block B S) G m 11112 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf11088 pass336
  have pf11136 : Prefix (block B S) G m 11136 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf11112 pass337
  have pf11160 : Prefix (block B S) G m 11160 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf11136 pass338
  have pf11184 : Prefix (block B S) G m 11184 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf11160 pass339
  have pf11208 : Prefix (block B S) G m 11208 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf11184 pass340
  have pf11232 : Prefix (block B S) G m 11232 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf11208 pass341
  have pf11256 : Prefix (block B S) G m 11256 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf11232 pass342
  have pf11280 : Prefix (block B S) G m 11280 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf11256 pass343
  have pf11304 : Prefix (block B S) G m 11304 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf11280 pass344
  have pf11328 : Prefix (block B S) G m 11328 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf11304 pass345
  have pf11352 : Prefix (block B S) G m 11352 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf11328 pass346
  have pf11376 : Prefix (block B S) G m 11376 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf11352 pass347
  have pf11400 : Prefix (block B S) G m 11400 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf11376 pass348
  have pf11424 : Prefix (block B S) G m 11424 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf11400 pass349
  have pf11448 : Prefix (block B S) G m 11448 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf11424 pass350
  have pf11472 : Prefix (block B S) G m 11472 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf11448 pass351
  have pf11496 : Prefix (block B S) G m 11496 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf11472 pass352
  have pf11520 : Prefix (block B S) G m 11520 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf11496 pass353
  have pf11544 : Prefix (block B S) G m 11544 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf11520 pass354
  have pf11568 : Prefix (block B S) G m 11568 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf11544 pass355
  have pf11592 : Prefix (block B S) G m 11592 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf11568 pass356
  have pf11616 : Prefix (block B S) G m 11616 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf11592 pass357
  have pf11640 : Prefix (block B S) G m 11640 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf11616 pass358
  have pf11664 : Prefix (block B S) G m 11664 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf11640 pass359
  exact pf11664

end ShanDenseSearch.Fano2427FU1.A1
