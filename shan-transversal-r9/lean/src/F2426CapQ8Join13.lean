import F2426CapQ8C104
import F2426CapQ8C105
import F2426CapQ8C106
import F2426CapQ8C107
import F2426CapQ8C108
import F2426CapQ8C109
import F2426CapQ8C110
import F2426CapQ8C111
import F2426CapQ8Join12

namespace ShanDenseSearch.Fano2426Cap012.F2426CapQ8
open Fano2424.DAG Fano2424.Fast Fano13 Fano12 Fano2426Numeric
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem prefixThrough13440 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) : Prefix (block B S) G m 13440 := by
  have p312 : Prefix (block B S) G m 12480 := prefixThrough12480 coh sub hslots
  have p313 : Prefix (block B S) G m 12520 := extend_exact size_eq exactE coh sub hslots p312 test312
  have p314 : Prefix (block B S) G m 12560 := extend_exact size_eq exactE coh sub hslots p313 test313
  have p315 : Prefix (block B S) G m 12600 := extend_exact size_eq exactE coh sub hslots p314 test314
  have p316 : Prefix (block B S) G m 12640 := extend_exact size_eq exactE coh sub hslots p315 test315
  have p317 : Prefix (block B S) G m 12680 := extend_exact size_eq exactE coh sub hslots p316 test316
  have p318 : Prefix (block B S) G m 12720 := extend_exact size_eq exactE coh sub hslots p317 test317
  have p319 : Prefix (block B S) G m 12760 := extend_exact size_eq exactE coh sub hslots p318 test318
  have p320 : Prefix (block B S) G m 12800 := extend_exact size_eq exactE coh sub hslots p319 test319
  have p321 : Prefix (block B S) G m 12840 := extend_exact size_eq exactE coh sub hslots p320 test320
  have p322 : Prefix (block B S) G m 12880 := extend_exact size_eq exactE coh sub hslots p321 test321
  have p323 : Prefix (block B S) G m 12920 := extend_exact size_eq exactE coh sub hslots p322 test322
  have p324 : Prefix (block B S) G m 12960 := extend_exact size_eq exactE coh sub hslots p323 test323
  have p325 : Prefix (block B S) G m 13000 := extend_exact size_eq exactE coh sub hslots p324 test324
  have p326 : Prefix (block B S) G m 13040 := extend_exact size_eq exactE coh sub hslots p325 test325
  have p327 : Prefix (block B S) G m 13080 := extend_exact size_eq exactE coh sub hslots p326 test326
  have p328 : Prefix (block B S) G m 13120 := extend_exact size_eq exactE coh sub hslots p327 test327
  have p329 : Prefix (block B S) G m 13160 := extend_exact size_eq exactE coh sub hslots p328 test328
  have p330 : Prefix (block B S) G m 13200 := extend_exact size_eq exactE coh sub hslots p329 test329
  have p331 : Prefix (block B S) G m 13240 := extend_exact size_eq exactE coh sub hslots p330 test330
  have p332 : Prefix (block B S) G m 13280 := extend_exact size_eq exactE coh sub hslots p331 test331
  have p333 : Prefix (block B S) G m 13320 := extend_exact size_eq exactE coh sub hslots p332 test332
  have p334 : Prefix (block B S) G m 13360 := extend_exact size_eq exactE coh sub hslots p333 test333
  have p335 : Prefix (block B S) G m 13400 := extend_exact size_eq exactE coh sub hslots p334 test334
  have p336 : Prefix (block B S) G m 13440 := extend_exact size_eq exactE coh sub hslots p335 test335
  exact p336
end ShanDenseSearch.Fano2426Cap012.F2426CapQ8
