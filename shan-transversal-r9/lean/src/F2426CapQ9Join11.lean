import F2426CapQ9C88
import F2426CapQ9C89
import F2426CapQ9C90
import F2426CapQ9C91
import F2426CapQ9C92
import F2426CapQ9C93
import F2426CapQ9C94
import F2426CapQ9C95
import F2426CapQ9Join10

namespace ShanDenseSearch.Fano2426Cap012.F2426CapQ9
open Fano2424.DAG Fano2424.Fast Fano13 Fano12 Fano2426Numeric
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem prefixThrough8064 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) : Prefix (block B S) G m 8064 := by
  have p264 : Prefix (block B S) G m 7392 := prefixThrough7392 coh sub hslots
  have p265 : Prefix (block B S) G m 7420 := extend_exact size_eq exactE coh sub hslots p264 test264
  have p266 : Prefix (block B S) G m 7448 := extend_exact size_eq exactE coh sub hslots p265 test265
  have p267 : Prefix (block B S) G m 7476 := extend_exact size_eq exactE coh sub hslots p266 test266
  have p268 : Prefix (block B S) G m 7504 := extend_exact size_eq exactE coh sub hslots p267 test267
  have p269 : Prefix (block B S) G m 7532 := extend_exact size_eq exactE coh sub hslots p268 test268
  have p270 : Prefix (block B S) G m 7560 := extend_exact size_eq exactE coh sub hslots p269 test269
  have p271 : Prefix (block B S) G m 7588 := extend_exact size_eq exactE coh sub hslots p270 test270
  have p272 : Prefix (block B S) G m 7616 := extend_exact size_eq exactE coh sub hslots p271 test271
  have p273 : Prefix (block B S) G m 7644 := extend_exact size_eq exactE coh sub hslots p272 test272
  have p274 : Prefix (block B S) G m 7672 := extend_exact size_eq exactE coh sub hslots p273 test273
  have p275 : Prefix (block B S) G m 7700 := extend_exact size_eq exactE coh sub hslots p274 test274
  have p276 : Prefix (block B S) G m 7728 := extend_exact size_eq exactE coh sub hslots p275 test275
  have p277 : Prefix (block B S) G m 7756 := extend_exact size_eq exactE coh sub hslots p276 test276
  have p278 : Prefix (block B S) G m 7784 := extend_exact size_eq exactE coh sub hslots p277 test277
  have p279 : Prefix (block B S) G m 7812 := extend_exact size_eq exactE coh sub hslots p278 test278
  have p280 : Prefix (block B S) G m 7840 := extend_exact size_eq exactE coh sub hslots p279 test279
  have p281 : Prefix (block B S) G m 7868 := extend_exact size_eq exactE coh sub hslots p280 test280
  have p282 : Prefix (block B S) G m 7896 := extend_exact size_eq exactE coh sub hslots p281 test281
  have p283 : Prefix (block B S) G m 7924 := extend_exact size_eq exactE coh sub hslots p282 test282
  have p284 : Prefix (block B S) G m 7952 := extend_exact size_eq exactE coh sub hslots p283 test283
  have p285 : Prefix (block B S) G m 7980 := extend_exact size_eq exactE coh sub hslots p284 test284
  have p286 : Prefix (block B S) G m 8008 := extend_exact size_eq exactE coh sub hslots p285 test285
  have p287 : Prefix (block B S) G m 8036 := extend_exact size_eq exactE coh sub hslots p286 test286
  have p288 : Prefix (block B S) G m 8064 := extend_exact size_eq exactE coh sub hslots p287 test287
  exact p288
end ShanDenseSearch.Fano2426Cap012.F2426CapQ9
