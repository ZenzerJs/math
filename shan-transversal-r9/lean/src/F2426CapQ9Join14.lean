import F2426CapQ9C112
import F2426CapQ9C113
import F2426CapQ9C114
import F2426CapQ9C115
import F2426CapQ9C116
import F2426CapQ9C117
import F2426CapQ9C118
import F2426CapQ9C119
import F2426CapQ9Join13

namespace ShanDenseSearch.Fano2426Cap012.F2426CapQ9
open Fano2424.DAG Fano2424.Fast Fano13 Fano12 Fano2426Numeric
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem prefixThrough10080 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) : Prefix (block B S) G m 10080 := by
  have p336 : Prefix (block B S) G m 9408 := prefixThrough9408 coh sub hslots
  have p337 : Prefix (block B S) G m 9436 := extend_exact size_eq exactE coh sub hslots p336 test336
  have p338 : Prefix (block B S) G m 9464 := extend_exact size_eq exactE coh sub hslots p337 test337
  have p339 : Prefix (block B S) G m 9492 := extend_exact size_eq exactE coh sub hslots p338 test338
  have p340 : Prefix (block B S) G m 9520 := extend_exact size_eq exactE coh sub hslots p339 test339
  have p341 : Prefix (block B S) G m 9548 := extend_exact size_eq exactE coh sub hslots p340 test340
  have p342 : Prefix (block B S) G m 9576 := extend_exact size_eq exactE coh sub hslots p341 test341
  have p343 : Prefix (block B S) G m 9604 := extend_exact size_eq exactE coh sub hslots p342 test342
  have p344 : Prefix (block B S) G m 9632 := extend_exact size_eq exactE coh sub hslots p343 test343
  have p345 : Prefix (block B S) G m 9660 := extend_exact size_eq exactE coh sub hslots p344 test344
  have p346 : Prefix (block B S) G m 9688 := extend_exact size_eq exactE coh sub hslots p345 test345
  have p347 : Prefix (block B S) G m 9716 := extend_exact size_eq exactE coh sub hslots p346 test346
  have p348 : Prefix (block B S) G m 9744 := extend_exact size_eq exactE coh sub hslots p347 test347
  have p349 : Prefix (block B S) G m 9772 := extend_exact size_eq exactE coh sub hslots p348 test348
  have p350 : Prefix (block B S) G m 9800 := extend_exact size_eq exactE coh sub hslots p349 test349
  have p351 : Prefix (block B S) G m 9828 := extend_exact size_eq exactE coh sub hslots p350 test350
  have p352 : Prefix (block B S) G m 9856 := extend_exact size_eq exactE coh sub hslots p351 test351
  have p353 : Prefix (block B S) G m 9884 := extend_exact size_eq exactE coh sub hslots p352 test352
  have p354 : Prefix (block B S) G m 9912 := extend_exact size_eq exactE coh sub hslots p353 test353
  have p355 : Prefix (block B S) G m 9940 := extend_exact size_eq exactE coh sub hslots p354 test354
  have p356 : Prefix (block B S) G m 9968 := extend_exact size_eq exactE coh sub hslots p355 test355
  have p357 : Prefix (block B S) G m 9996 := extend_exact size_eq exactE coh sub hslots p356 test356
  have p358 : Prefix (block B S) G m 10024 := extend_exact size_eq exactE coh sub hslots p357 test357
  have p359 : Prefix (block B S) G m 10052 := extend_exact size_eq exactE coh sub hslots p358 test358
  have p360 : Prefix (block B S) G m 10080 := extend_exact size_eq exactE coh sub hslots p359 test359
  exact p360
end ShanDenseSearch.Fano2426Cap012.F2426CapQ9
