import F2426CapQ9C152
import F2426CapQ9C153
import F2426CapQ9C154
import F2426CapQ9C155
import F2426CapQ9C156
import F2426CapQ9C157
import F2426CapQ9C158
import F2426CapQ9C159
import F2426CapQ9Join18

namespace ShanDenseSearch.Fano2426Cap012.F2426CapQ9
open Fano2424.DAG Fano2424.Fast Fano13 Fano12 Fano2426Numeric
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem prefixThrough13440 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) : Prefix (block B S) G m 13440 := by
  have p456 : Prefix (block B S) G m 12768 := prefixThrough12768 coh sub hslots
  have p457 : Prefix (block B S) G m 12796 := extend_exact size_eq exactE coh sub hslots p456 test456
  have p458 : Prefix (block B S) G m 12824 := extend_exact size_eq exactE coh sub hslots p457 test457
  have p459 : Prefix (block B S) G m 12852 := extend_exact size_eq exactE coh sub hslots p458 test458
  have p460 : Prefix (block B S) G m 12880 := extend_exact size_eq exactE coh sub hslots p459 test459
  have p461 : Prefix (block B S) G m 12908 := extend_exact size_eq exactE coh sub hslots p460 test460
  have p462 : Prefix (block B S) G m 12936 := extend_exact size_eq exactE coh sub hslots p461 test461
  have p463 : Prefix (block B S) G m 12964 := extend_exact size_eq exactE coh sub hslots p462 test462
  have p464 : Prefix (block B S) G m 12992 := extend_exact size_eq exactE coh sub hslots p463 test463
  have p465 : Prefix (block B S) G m 13020 := extend_exact size_eq exactE coh sub hslots p464 test464
  have p466 : Prefix (block B S) G m 13048 := extend_exact size_eq exactE coh sub hslots p465 test465
  have p467 : Prefix (block B S) G m 13076 := extend_exact size_eq exactE coh sub hslots p466 test466
  have p468 : Prefix (block B S) G m 13104 := extend_exact size_eq exactE coh sub hslots p467 test467
  have p469 : Prefix (block B S) G m 13132 := extend_exact size_eq exactE coh sub hslots p468 test468
  have p470 : Prefix (block B S) G m 13160 := extend_exact size_eq exactE coh sub hslots p469 test469
  have p471 : Prefix (block B S) G m 13188 := extend_exact size_eq exactE coh sub hslots p470 test470
  have p472 : Prefix (block B S) G m 13216 := extend_exact size_eq exactE coh sub hslots p471 test471
  have p473 : Prefix (block B S) G m 13244 := extend_exact size_eq exactE coh sub hslots p472 test472
  have p474 : Prefix (block B S) G m 13272 := extend_exact size_eq exactE coh sub hslots p473 test473
  have p475 : Prefix (block B S) G m 13300 := extend_exact size_eq exactE coh sub hslots p474 test474
  have p476 : Prefix (block B S) G m 13328 := extend_exact size_eq exactE coh sub hslots p475 test475
  have p477 : Prefix (block B S) G m 13356 := extend_exact size_eq exactE coh sub hslots p476 test476
  have p478 : Prefix (block B S) G m 13384 := extend_exact size_eq exactE coh sub hslots p477 test477
  have p479 : Prefix (block B S) G m 13412 := extend_exact size_eq exactE coh sub hslots p478 test478
  have p480 : Prefix (block B S) G m 13440 := extend_exact size_eq exactE coh sub hslots p479 test479
  exact p480
end ShanDenseSearch.Fano2426Cap012.F2426CapQ9
