import F2426CapQ9C120
import F2426CapQ9C121
import F2426CapQ9C122
import F2426CapQ9C123
import F2426CapQ9C124
import F2426CapQ9C125
import F2426CapQ9C126
import F2426CapQ9C127
import F2426CapQ9Join14

namespace ShanDenseSearch.Fano2426Cap012.F2426CapQ9
open Fano2424.DAG Fano2424.Fast Fano13 Fano12 Fano2426Numeric
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem prefixThrough10752 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) : Prefix (block B S) G m 10752 := by
  have p360 : Prefix (block B S) G m 10080 := prefixThrough10080 coh sub hslots
  have p361 : Prefix (block B S) G m 10108 := extend_exact size_eq exactE coh sub hslots p360 test360
  have p362 : Prefix (block B S) G m 10136 := extend_exact size_eq exactE coh sub hslots p361 test361
  have p363 : Prefix (block B S) G m 10164 := extend_exact size_eq exactE coh sub hslots p362 test362
  have p364 : Prefix (block B S) G m 10192 := extend_exact size_eq exactE coh sub hslots p363 test363
  have p365 : Prefix (block B S) G m 10220 := extend_exact size_eq exactE coh sub hslots p364 test364
  have p366 : Prefix (block B S) G m 10248 := extend_exact size_eq exactE coh sub hslots p365 test365
  have p367 : Prefix (block B S) G m 10276 := extend_exact size_eq exactE coh sub hslots p366 test366
  have p368 : Prefix (block B S) G m 10304 := extend_exact size_eq exactE coh sub hslots p367 test367
  have p369 : Prefix (block B S) G m 10332 := extend_exact size_eq exactE coh sub hslots p368 test368
  have p370 : Prefix (block B S) G m 10360 := extend_exact size_eq exactE coh sub hslots p369 test369
  have p371 : Prefix (block B S) G m 10388 := extend_exact size_eq exactE coh sub hslots p370 test370
  have p372 : Prefix (block B S) G m 10416 := extend_exact size_eq exactE coh sub hslots p371 test371
  have p373 : Prefix (block B S) G m 10444 := extend_exact size_eq exactE coh sub hslots p372 test372
  have p374 : Prefix (block B S) G m 10472 := extend_exact size_eq exactE coh sub hslots p373 test373
  have p375 : Prefix (block B S) G m 10500 := extend_exact size_eq exactE coh sub hslots p374 test374
  have p376 : Prefix (block B S) G m 10528 := extend_exact size_eq exactE coh sub hslots p375 test375
  have p377 : Prefix (block B S) G m 10556 := extend_exact size_eq exactE coh sub hslots p376 test376
  have p378 : Prefix (block B S) G m 10584 := extend_exact size_eq exactE coh sub hslots p377 test377
  have p379 : Prefix (block B S) G m 10612 := extend_exact size_eq exactE coh sub hslots p378 test378
  have p380 : Prefix (block B S) G m 10640 := extend_exact size_eq exactE coh sub hslots p379 test379
  have p381 : Prefix (block B S) G m 10668 := extend_exact size_eq exactE coh sub hslots p380 test380
  have p382 : Prefix (block B S) G m 10696 := extend_exact size_eq exactE coh sub hslots p381 test381
  have p383 : Prefix (block B S) G m 10724 := extend_exact size_eq exactE coh sub hslots p382 test382
  have p384 : Prefix (block B S) G m 10752 := extend_exact size_eq exactE coh sub hslots p383 test383
  exact p384
end ShanDenseSearch.Fano2426Cap012.F2426CapQ9
