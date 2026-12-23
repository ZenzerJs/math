import F2426CapQ9C80
import F2426CapQ9C81
import F2426CapQ9C82
import F2426CapQ9C83
import F2426CapQ9C84
import F2426CapQ9C85
import F2426CapQ9C86
import F2426CapQ9C87
import F2426CapQ9Join9

namespace ShanDenseSearch.Fano2426Cap012.F2426CapQ9
open Fano2424.DAG Fano2424.Fast Fano13 Fano12 Fano2426Numeric
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem prefixThrough7392 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) : Prefix (block B S) G m 7392 := by
  have p240 : Prefix (block B S) G m 6720 := prefixThrough6720 coh sub hslots
  have p241 : Prefix (block B S) G m 6748 := extend_exact size_eq exactE coh sub hslots p240 test240
  have p242 : Prefix (block B S) G m 6776 := extend_exact size_eq exactE coh sub hslots p241 test241
  have p243 : Prefix (block B S) G m 6804 := extend_exact size_eq exactE coh sub hslots p242 test242
  have p244 : Prefix (block B S) G m 6832 := extend_exact size_eq exactE coh sub hslots p243 test243
  have p245 : Prefix (block B S) G m 6860 := extend_exact size_eq exactE coh sub hslots p244 test244
  have p246 : Prefix (block B S) G m 6888 := extend_exact size_eq exactE coh sub hslots p245 test245
  have p247 : Prefix (block B S) G m 6916 := extend_exact size_eq exactE coh sub hslots p246 test246
  have p248 : Prefix (block B S) G m 6944 := extend_exact size_eq exactE coh sub hslots p247 test247
  have p249 : Prefix (block B S) G m 6972 := extend_exact size_eq exactE coh sub hslots p248 test248
  have p250 : Prefix (block B S) G m 7000 := extend_exact size_eq exactE coh sub hslots p249 test249
  have p251 : Prefix (block B S) G m 7028 := extend_exact size_eq exactE coh sub hslots p250 test250
  have p252 : Prefix (block B S) G m 7056 := extend_exact size_eq exactE coh sub hslots p251 test251
  have p253 : Prefix (block B S) G m 7084 := extend_exact size_eq exactE coh sub hslots p252 test252
  have p254 : Prefix (block B S) G m 7112 := extend_exact size_eq exactE coh sub hslots p253 test253
  have p255 : Prefix (block B S) G m 7140 := extend_exact size_eq exactE coh sub hslots p254 test254
  have p256 : Prefix (block B S) G m 7168 := extend_exact size_eq exactE coh sub hslots p255 test255
  have p257 : Prefix (block B S) G m 7196 := extend_exact size_eq exactE coh sub hslots p256 test256
  have p258 : Prefix (block B S) G m 7224 := extend_exact size_eq exactE coh sub hslots p257 test257
  have p259 : Prefix (block B S) G m 7252 := extend_exact size_eq exactE coh sub hslots p258 test258
  have p260 : Prefix (block B S) G m 7280 := extend_exact size_eq exactE coh sub hslots p259 test259
  have p261 : Prefix (block B S) G m 7308 := extend_exact size_eq exactE coh sub hslots p260 test260
  have p262 : Prefix (block B S) G m 7336 := extend_exact size_eq exactE coh sub hslots p261 test261
  have p263 : Prefix (block B S) G m 7364 := extend_exact size_eq exactE coh sub hslots p262 test262
  have p264 : Prefix (block B S) G m 7392 := extend_exact size_eq exactE coh sub hslots p263 test263
  exact p264
end ShanDenseSearch.Fano2426Cap012.F2426CapQ9
