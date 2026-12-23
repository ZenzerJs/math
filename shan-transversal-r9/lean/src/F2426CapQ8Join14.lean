import F2426CapQ8C112
import F2426CapQ8C113
import F2426CapQ8C114
import F2426CapQ8C115
import F2426CapQ8C116
import F2426CapQ8C117
import F2426CapQ8Join13

namespace ShanDenseSearch.Fano2426Cap012.F2426CapQ8
open Fano2424.DAG Fano2424.Fast Fano13 Fano12 Fano2426Numeric
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem prefixThrough14047 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) : Prefix (block B S) G m 14047 := by
  have p336 : Prefix (block B S) G m 13440 := prefixThrough13440 coh sub hslots
  have p337 : Prefix (block B S) G m 13480 := extend_exact size_eq exactE coh sub hslots p336 test336
  have p338 : Prefix (block B S) G m 13520 := extend_exact size_eq exactE coh sub hslots p337 test337
  have p339 : Prefix (block B S) G m 13560 := extend_exact size_eq exactE coh sub hslots p338 test338
  have p340 : Prefix (block B S) G m 13600 := extend_exact size_eq exactE coh sub hslots p339 test339
  have p341 : Prefix (block B S) G m 13640 := extend_exact size_eq exactE coh sub hslots p340 test340
  have p342 : Prefix (block B S) G m 13680 := extend_exact size_eq exactE coh sub hslots p341 test341
  have p343 : Prefix (block B S) G m 13720 := extend_exact size_eq exactE coh sub hslots p342 test342
  have p344 : Prefix (block B S) G m 13760 := extend_exact size_eq exactE coh sub hslots p343 test343
  have p345 : Prefix (block B S) G m 13800 := extend_exact size_eq exactE coh sub hslots p344 test344
  have p346 : Prefix (block B S) G m 13840 := extend_exact size_eq exactE coh sub hslots p345 test345
  have p347 : Prefix (block B S) G m 13880 := extend_exact size_eq exactE coh sub hslots p346 test346
  have p348 : Prefix (block B S) G m 13920 := extend_exact size_eq exactE coh sub hslots p347 test347
  have p349 : Prefix (block B S) G m 13960 := extend_exact size_eq exactE coh sub hslots p348 test348
  have p350 : Prefix (block B S) G m 14000 := extend_exact size_eq exactE coh sub hslots p349 test349
  have p351 : Prefix (block B S) G m 14040 := extend_exact size_eq exactE coh sub hslots p350 test350
  have p352 : Prefix (block B S) G m 14047 := extend_exact size_eq exactE coh sub hslots p351 test351
  exact p352
end ShanDenseSearch.Fano2426Cap012.F2426CapQ8
