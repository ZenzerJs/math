import F2426CapQ8C88
import F2426CapQ8C89
import F2426CapQ8C90
import F2426CapQ8C91
import F2426CapQ8C92
import F2426CapQ8C93
import F2426CapQ8C94
import F2426CapQ8C95
import F2426CapQ8Join10

namespace ShanDenseSearch.Fano2426Cap012.F2426CapQ8
open Fano2424.DAG Fano2424.Fast Fano13 Fano12 Fano2426Numeric
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem prefixThrough11520 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) : Prefix (block B S) G m 11520 := by
  have p264 : Prefix (block B S) G m 10560 := prefixThrough10560 coh sub hslots
  have p265 : Prefix (block B S) G m 10600 := extend_exact size_eq exactE coh sub hslots p264 test264
  have p266 : Prefix (block B S) G m 10640 := extend_exact size_eq exactE coh sub hslots p265 test265
  have p267 : Prefix (block B S) G m 10680 := extend_exact size_eq exactE coh sub hslots p266 test266
  have p268 : Prefix (block B S) G m 10720 := extend_exact size_eq exactE coh sub hslots p267 test267
  have p269 : Prefix (block B S) G m 10760 := extend_exact size_eq exactE coh sub hslots p268 test268
  have p270 : Prefix (block B S) G m 10800 := extend_exact size_eq exactE coh sub hslots p269 test269
  have p271 : Prefix (block B S) G m 10840 := extend_exact size_eq exactE coh sub hslots p270 test270
  have p272 : Prefix (block B S) G m 10880 := extend_exact size_eq exactE coh sub hslots p271 test271
  have p273 : Prefix (block B S) G m 10920 := extend_exact size_eq exactE coh sub hslots p272 test272
  have p274 : Prefix (block B S) G m 10960 := extend_exact size_eq exactE coh sub hslots p273 test273
  have p275 : Prefix (block B S) G m 11000 := extend_exact size_eq exactE coh sub hslots p274 test274
  have p276 : Prefix (block B S) G m 11040 := extend_exact size_eq exactE coh sub hslots p275 test275
  have p277 : Prefix (block B S) G m 11080 := extend_exact size_eq exactE coh sub hslots p276 test276
  have p278 : Prefix (block B S) G m 11120 := extend_exact size_eq exactE coh sub hslots p277 test277
  have p279 : Prefix (block B S) G m 11160 := extend_exact size_eq exactE coh sub hslots p278 test278
  have p280 : Prefix (block B S) G m 11200 := extend_exact size_eq exactE coh sub hslots p279 test279
  have p281 : Prefix (block B S) G m 11240 := extend_exact size_eq exactE coh sub hslots p280 test280
  have p282 : Prefix (block B S) G m 11280 := extend_exact size_eq exactE coh sub hslots p281 test281
  have p283 : Prefix (block B S) G m 11320 := extend_exact size_eq exactE coh sub hslots p282 test282
  have p284 : Prefix (block B S) G m 11360 := extend_exact size_eq exactE coh sub hslots p283 test283
  have p285 : Prefix (block B S) G m 11400 := extend_exact size_eq exactE coh sub hslots p284 test284
  have p286 : Prefix (block B S) G m 11440 := extend_exact size_eq exactE coh sub hslots p285 test285
  have p287 : Prefix (block B S) G m 11480 := extend_exact size_eq exactE coh sub hslots p286 test286
  have p288 : Prefix (block B S) G m 11520 := extend_exact size_eq exactE coh sub hslots p287 test287
  exact p288
end ShanDenseSearch.Fano2426Cap012.F2426CapQ8
