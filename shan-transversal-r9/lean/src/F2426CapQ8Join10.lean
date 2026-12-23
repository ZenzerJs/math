import F2426CapQ8C80
import F2426CapQ8C81
import F2426CapQ8C82
import F2426CapQ8C83
import F2426CapQ8C84
import F2426CapQ8C85
import F2426CapQ8C86
import F2426CapQ8C87
import F2426CapQ8Join9

namespace ShanDenseSearch.Fano2426Cap012.F2426CapQ8
open Fano2424.DAG Fano2424.Fast Fano13 Fano12 Fano2426Numeric
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem prefixThrough10560 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) : Prefix (block B S) G m 10560 := by
  have p240 : Prefix (block B S) G m 9600 := prefixThrough9600 coh sub hslots
  have p241 : Prefix (block B S) G m 9640 := extend_exact size_eq exactE coh sub hslots p240 test240
  have p242 : Prefix (block B S) G m 9680 := extend_exact size_eq exactE coh sub hslots p241 test241
  have p243 : Prefix (block B S) G m 9720 := extend_exact size_eq exactE coh sub hslots p242 test242
  have p244 : Prefix (block B S) G m 9760 := extend_exact size_eq exactE coh sub hslots p243 test243
  have p245 : Prefix (block B S) G m 9800 := extend_exact size_eq exactE coh sub hslots p244 test244
  have p246 : Prefix (block B S) G m 9840 := extend_exact size_eq exactE coh sub hslots p245 test245
  have p247 : Prefix (block B S) G m 9880 := extend_exact size_eq exactE coh sub hslots p246 test246
  have p248 : Prefix (block B S) G m 9920 := extend_exact size_eq exactE coh sub hslots p247 test247
  have p249 : Prefix (block B S) G m 9960 := extend_exact size_eq exactE coh sub hslots p248 test248
  have p250 : Prefix (block B S) G m 10000 := extend_exact size_eq exactE coh sub hslots p249 test249
  have p251 : Prefix (block B S) G m 10040 := extend_exact size_eq exactE coh sub hslots p250 test250
  have p252 : Prefix (block B S) G m 10080 := extend_exact size_eq exactE coh sub hslots p251 test251
  have p253 : Prefix (block B S) G m 10120 := extend_exact size_eq exactE coh sub hslots p252 test252
  have p254 : Prefix (block B S) G m 10160 := extend_exact size_eq exactE coh sub hslots p253 test253
  have p255 : Prefix (block B S) G m 10200 := extend_exact size_eq exactE coh sub hslots p254 test254
  have p256 : Prefix (block B S) G m 10240 := extend_exact size_eq exactE coh sub hslots p255 test255
  have p257 : Prefix (block B S) G m 10280 := extend_exact size_eq exactE coh sub hslots p256 test256
  have p258 : Prefix (block B S) G m 10320 := extend_exact size_eq exactE coh sub hslots p257 test257
  have p259 : Prefix (block B S) G m 10360 := extend_exact size_eq exactE coh sub hslots p258 test258
  have p260 : Prefix (block B S) G m 10400 := extend_exact size_eq exactE coh sub hslots p259 test259
  have p261 : Prefix (block B S) G m 10440 := extend_exact size_eq exactE coh sub hslots p260 test260
  have p262 : Prefix (block B S) G m 10480 := extend_exact size_eq exactE coh sub hslots p261 test261
  have p263 : Prefix (block B S) G m 10520 := extend_exact size_eq exactE coh sub hslots p262 test262
  have p264 : Prefix (block B S) G m 10560 := extend_exact size_eq exactE coh sub hslots p263 test263
  exact p264
end ShanDenseSearch.Fano2426Cap012.F2426CapQ8
