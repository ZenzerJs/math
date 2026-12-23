import F2426CapQ9C128
import F2426CapQ9C129
import F2426CapQ9C130
import F2426CapQ9C131
import F2426CapQ9C132
import F2426CapQ9C133
import F2426CapQ9C134
import F2426CapQ9C135
import F2426CapQ9Join15

namespace ShanDenseSearch.Fano2426Cap012.F2426CapQ9
open Fano2424.DAG Fano2424.Fast Fano13 Fano12 Fano2426Numeric
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem prefixThrough11424 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) : Prefix (block B S) G m 11424 := by
  have p384 : Prefix (block B S) G m 10752 := prefixThrough10752 coh sub hslots
  have p385 : Prefix (block B S) G m 10780 := extend_exact size_eq exactE coh sub hslots p384 test384
  have p386 : Prefix (block B S) G m 10808 := extend_exact size_eq exactE coh sub hslots p385 test385
  have p387 : Prefix (block B S) G m 10836 := extend_exact size_eq exactE coh sub hslots p386 test386
  have p388 : Prefix (block B S) G m 10864 := extend_exact size_eq exactE coh sub hslots p387 test387
  have p389 : Prefix (block B S) G m 10892 := extend_exact size_eq exactE coh sub hslots p388 test388
  have p390 : Prefix (block B S) G m 10920 := extend_exact size_eq exactE coh sub hslots p389 test389
  have p391 : Prefix (block B S) G m 10948 := extend_exact size_eq exactE coh sub hslots p390 test390
  have p392 : Prefix (block B S) G m 10976 := extend_exact size_eq exactE coh sub hslots p391 test391
  have p393 : Prefix (block B S) G m 11004 := extend_exact size_eq exactE coh sub hslots p392 test392
  have p394 : Prefix (block B S) G m 11032 := extend_exact size_eq exactE coh sub hslots p393 test393
  have p395 : Prefix (block B S) G m 11060 := extend_exact size_eq exactE coh sub hslots p394 test394
  have p396 : Prefix (block B S) G m 11088 := extend_exact size_eq exactE coh sub hslots p395 test395
  have p397 : Prefix (block B S) G m 11116 := extend_exact size_eq exactE coh sub hslots p396 test396
  have p398 : Prefix (block B S) G m 11144 := extend_exact size_eq exactE coh sub hslots p397 test397
  have p399 : Prefix (block B S) G m 11172 := extend_exact size_eq exactE coh sub hslots p398 test398
  have p400 : Prefix (block B S) G m 11200 := extend_exact size_eq exactE coh sub hslots p399 test399
  have p401 : Prefix (block B S) G m 11228 := extend_exact size_eq exactE coh sub hslots p400 test400
  have p402 : Prefix (block B S) G m 11256 := extend_exact size_eq exactE coh sub hslots p401 test401
  have p403 : Prefix (block B S) G m 11284 := extend_exact size_eq exactE coh sub hslots p402 test402
  have p404 : Prefix (block B S) G m 11312 := extend_exact size_eq exactE coh sub hslots p403 test403
  have p405 : Prefix (block B S) G m 11340 := extend_exact size_eq exactE coh sub hslots p404 test404
  have p406 : Prefix (block B S) G m 11368 := extend_exact size_eq exactE coh sub hslots p405 test405
  have p407 : Prefix (block B S) G m 11396 := extend_exact size_eq exactE coh sub hslots p406 test406
  have p408 : Prefix (block B S) G m 11424 := extend_exact size_eq exactE coh sub hslots p407 test407
  exact p408
end ShanDenseSearch.Fano2426Cap012.F2426CapQ9
