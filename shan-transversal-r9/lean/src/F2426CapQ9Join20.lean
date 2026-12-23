import F2426CapQ9C160
import F2426CapQ9C161
import F2426CapQ9C162
import F2426CapQ9C163
import F2426CapQ9C164
import F2426CapQ9C165
import F2426CapQ9C166
import F2426CapQ9C167
import F2426CapQ9Join19

namespace ShanDenseSearch.Fano2426Cap012.F2426CapQ9
open Fano2424.DAG Fano2424.Fast Fano13 Fano12 Fano2426Numeric
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem prefixThrough14112 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) : Prefix (block B S) G m 14112 := by
  have p480 : Prefix (block B S) G m 13440 := prefixThrough13440 coh sub hslots
  have p481 : Prefix (block B S) G m 13468 := extend_exact size_eq exactE coh sub hslots p480 test480
  have p482 : Prefix (block B S) G m 13496 := extend_exact size_eq exactE coh sub hslots p481 test481
  have p483 : Prefix (block B S) G m 13524 := extend_exact size_eq exactE coh sub hslots p482 test482
  have p484 : Prefix (block B S) G m 13552 := extend_exact size_eq exactE coh sub hslots p483 test483
  have p485 : Prefix (block B S) G m 13580 := extend_exact size_eq exactE coh sub hslots p484 test484
  have p486 : Prefix (block B S) G m 13608 := extend_exact size_eq exactE coh sub hslots p485 test485
  have p487 : Prefix (block B S) G m 13636 := extend_exact size_eq exactE coh sub hslots p486 test486
  have p488 : Prefix (block B S) G m 13664 := extend_exact size_eq exactE coh sub hslots p487 test487
  have p489 : Prefix (block B S) G m 13692 := extend_exact size_eq exactE coh sub hslots p488 test488
  have p490 : Prefix (block B S) G m 13720 := extend_exact size_eq exactE coh sub hslots p489 test489
  have p491 : Prefix (block B S) G m 13748 := extend_exact size_eq exactE coh sub hslots p490 test490
  have p492 : Prefix (block B S) G m 13776 := extend_exact size_eq exactE coh sub hslots p491 test491
  have p493 : Prefix (block B S) G m 13804 := extend_exact size_eq exactE coh sub hslots p492 test492
  have p494 : Prefix (block B S) G m 13832 := extend_exact size_eq exactE coh sub hslots p493 test493
  have p495 : Prefix (block B S) G m 13860 := extend_exact size_eq exactE coh sub hslots p494 test494
  have p496 : Prefix (block B S) G m 13888 := extend_exact size_eq exactE coh sub hslots p495 test495
  have p497 : Prefix (block B S) G m 13916 := extend_exact size_eq exactE coh sub hslots p496 test496
  have p498 : Prefix (block B S) G m 13944 := extend_exact size_eq exactE coh sub hslots p497 test497
  have p499 : Prefix (block B S) G m 13972 := extend_exact size_eq exactE coh sub hslots p498 test498
  have p500 : Prefix (block B S) G m 14000 := extend_exact size_eq exactE coh sub hslots p499 test499
  have p501 : Prefix (block B S) G m 14028 := extend_exact size_eq exactE coh sub hslots p500 test500
  have p502 : Prefix (block B S) G m 14056 := extend_exact size_eq exactE coh sub hslots p501 test501
  have p503 : Prefix (block B S) G m 14084 := extend_exact size_eq exactE coh sub hslots p502 test502
  have p504 : Prefix (block B S) G m 14112 := extend_exact size_eq exactE coh sub hslots p503 test503
  exact p504
end ShanDenseSearch.Fano2426Cap012.F2426CapQ9
