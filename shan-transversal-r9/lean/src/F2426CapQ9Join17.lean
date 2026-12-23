import F2426CapQ9C136
import F2426CapQ9C137
import F2426CapQ9C138
import F2426CapQ9C139
import F2426CapQ9C140
import F2426CapQ9C141
import F2426CapQ9C142
import F2426CapQ9C143
import F2426CapQ9Join16

namespace ShanDenseSearch.Fano2426Cap012.F2426CapQ9
open Fano2424.DAG Fano2424.Fast Fano13 Fano12 Fano2426Numeric
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem prefixThrough12096 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) : Prefix (block B S) G m 12096 := by
  have p408 : Prefix (block B S) G m 11424 := prefixThrough11424 coh sub hslots
  have p409 : Prefix (block B S) G m 11452 := extend_exact size_eq exactE coh sub hslots p408 test408
  have p410 : Prefix (block B S) G m 11480 := extend_exact size_eq exactE coh sub hslots p409 test409
  have p411 : Prefix (block B S) G m 11508 := extend_exact size_eq exactE coh sub hslots p410 test410
  have p412 : Prefix (block B S) G m 11536 := extend_exact size_eq exactE coh sub hslots p411 test411
  have p413 : Prefix (block B S) G m 11564 := extend_exact size_eq exactE coh sub hslots p412 test412
  have p414 : Prefix (block B S) G m 11592 := extend_exact size_eq exactE coh sub hslots p413 test413
  have p415 : Prefix (block B S) G m 11620 := extend_exact size_eq exactE coh sub hslots p414 test414
  have p416 : Prefix (block B S) G m 11648 := extend_exact size_eq exactE coh sub hslots p415 test415
  have p417 : Prefix (block B S) G m 11676 := extend_exact size_eq exactE coh sub hslots p416 test416
  have p418 : Prefix (block B S) G m 11704 := extend_exact size_eq exactE coh sub hslots p417 test417
  have p419 : Prefix (block B S) G m 11732 := extend_exact size_eq exactE coh sub hslots p418 test418
  have p420 : Prefix (block B S) G m 11760 := extend_exact size_eq exactE coh sub hslots p419 test419
  have p421 : Prefix (block B S) G m 11788 := extend_exact size_eq exactE coh sub hslots p420 test420
  have p422 : Prefix (block B S) G m 11816 := extend_exact size_eq exactE coh sub hslots p421 test421
  have p423 : Prefix (block B S) G m 11844 := extend_exact size_eq exactE coh sub hslots p422 test422
  have p424 : Prefix (block B S) G m 11872 := extend_exact size_eq exactE coh sub hslots p423 test423
  have p425 : Prefix (block B S) G m 11900 := extend_exact size_eq exactE coh sub hslots p424 test424
  have p426 : Prefix (block B S) G m 11928 := extend_exact size_eq exactE coh sub hslots p425 test425
  have p427 : Prefix (block B S) G m 11956 := extend_exact size_eq exactE coh sub hslots p426 test426
  have p428 : Prefix (block B S) G m 11984 := extend_exact size_eq exactE coh sub hslots p427 test427
  have p429 : Prefix (block B S) G m 12012 := extend_exact size_eq exactE coh sub hslots p428 test428
  have p430 : Prefix (block B S) G m 12040 := extend_exact size_eq exactE coh sub hslots p429 test429
  have p431 : Prefix (block B S) G m 12068 := extend_exact size_eq exactE coh sub hslots p430 test430
  have p432 : Prefix (block B S) G m 12096 := extend_exact size_eq exactE coh sub hslots p431 test431
  exact p432
end ShanDenseSearch.Fano2426Cap012.F2426CapQ9
