import F2426CapQ8C96
import F2426CapQ8C97
import F2426CapQ8C98
import F2426CapQ8C99
import F2426CapQ8C100
import F2426CapQ8C101
import F2426CapQ8C102
import F2426CapQ8C103
import F2426CapQ8Join11

namespace ShanDenseSearch.Fano2426Cap012.F2426CapQ8
open Fano2424.DAG Fano2424.Fast Fano13 Fano12 Fano2426Numeric
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem prefixThrough12480 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) : Prefix (block B S) G m 12480 := by
  have p288 : Prefix (block B S) G m 11520 := prefixThrough11520 coh sub hslots
  have p289 : Prefix (block B S) G m 11560 := extend_exact size_eq exactE coh sub hslots p288 test288
  have p290 : Prefix (block B S) G m 11600 := extend_exact size_eq exactE coh sub hslots p289 test289
  have p291 : Prefix (block B S) G m 11640 := extend_exact size_eq exactE coh sub hslots p290 test290
  have p292 : Prefix (block B S) G m 11680 := extend_exact size_eq exactE coh sub hslots p291 test291
  have p293 : Prefix (block B S) G m 11720 := extend_exact size_eq exactE coh sub hslots p292 test292
  have p294 : Prefix (block B S) G m 11760 := extend_exact size_eq exactE coh sub hslots p293 test293
  have p295 : Prefix (block B S) G m 11800 := extend_exact size_eq exactE coh sub hslots p294 test294
  have p296 : Prefix (block B S) G m 11840 := extend_exact size_eq exactE coh sub hslots p295 test295
  have p297 : Prefix (block B S) G m 11880 := extend_exact size_eq exactE coh sub hslots p296 test296
  have p298 : Prefix (block B S) G m 11920 := extend_exact size_eq exactE coh sub hslots p297 test297
  have p299 : Prefix (block B S) G m 11960 := extend_exact size_eq exactE coh sub hslots p298 test298
  have p300 : Prefix (block B S) G m 12000 := extend_exact size_eq exactE coh sub hslots p299 test299
  have p301 : Prefix (block B S) G m 12040 := extend_exact size_eq exactE coh sub hslots p300 test300
  have p302 : Prefix (block B S) G m 12080 := extend_exact size_eq exactE coh sub hslots p301 test301
  have p303 : Prefix (block B S) G m 12120 := extend_exact size_eq exactE coh sub hslots p302 test302
  have p304 : Prefix (block B S) G m 12160 := extend_exact size_eq exactE coh sub hslots p303 test303
  have p305 : Prefix (block B S) G m 12200 := extend_exact size_eq exactE coh sub hslots p304 test304
  have p306 : Prefix (block B S) G m 12240 := extend_exact size_eq exactE coh sub hslots p305 test305
  have p307 : Prefix (block B S) G m 12280 := extend_exact size_eq exactE coh sub hslots p306 test306
  have p308 : Prefix (block B S) G m 12320 := extend_exact size_eq exactE coh sub hslots p307 test307
  have p309 : Prefix (block B S) G m 12360 := extend_exact size_eq exactE coh sub hslots p308 test308
  have p310 : Prefix (block B S) G m 12400 := extend_exact size_eq exactE coh sub hslots p309 test309
  have p311 : Prefix (block B S) G m 12440 := extend_exact size_eq exactE coh sub hslots p310 test310
  have p312 : Prefix (block B S) G m 12480 := extend_exact size_eq exactE coh sub hslots p311 test311
  exact p312
end ShanDenseSearch.Fano2426Cap012.F2426CapQ8
