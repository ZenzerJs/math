import F2426CapQ9C72
import F2426CapQ9C73
import F2426CapQ9C74
import F2426CapQ9C75
import F2426CapQ9C76
import F2426CapQ9C77
import F2426CapQ9C78
import F2426CapQ9C79
import F2426CapQ9Join8

namespace ShanDenseSearch.Fano2426Cap012.F2426CapQ9
open Fano2424.DAG Fano2424.Fast Fano13 Fano12 Fano2426Numeric
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem prefixThrough6720 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) : Prefix (block B S) G m 6720 := by
  have p216 : Prefix (block B S) G m 6048 := prefixThrough6048 coh sub hslots
  have p217 : Prefix (block B S) G m 6076 := extend_exact size_eq exactE coh sub hslots p216 test216
  have p218 : Prefix (block B S) G m 6104 := extend_exact size_eq exactE coh sub hslots p217 test217
  have p219 : Prefix (block B S) G m 6132 := extend_exact size_eq exactE coh sub hslots p218 test218
  have p220 : Prefix (block B S) G m 6160 := extend_exact size_eq exactE coh sub hslots p219 test219
  have p221 : Prefix (block B S) G m 6188 := extend_exact size_eq exactE coh sub hslots p220 test220
  have p222 : Prefix (block B S) G m 6216 := extend_exact size_eq exactE coh sub hslots p221 test221
  have p223 : Prefix (block B S) G m 6244 := extend_exact size_eq exactE coh sub hslots p222 test222
  have p224 : Prefix (block B S) G m 6272 := extend_exact size_eq exactE coh sub hslots p223 test223
  have p225 : Prefix (block B S) G m 6300 := extend_exact size_eq exactE coh sub hslots p224 test224
  have p226 : Prefix (block B S) G m 6328 := extend_exact size_eq exactE coh sub hslots p225 test225
  have p227 : Prefix (block B S) G m 6356 := extend_exact size_eq exactE coh sub hslots p226 test226
  have p228 : Prefix (block B S) G m 6384 := extend_exact size_eq exactE coh sub hslots p227 test227
  have p229 : Prefix (block B S) G m 6412 := extend_exact size_eq exactE coh sub hslots p228 test228
  have p230 : Prefix (block B S) G m 6440 := extend_exact size_eq exactE coh sub hslots p229 test229
  have p231 : Prefix (block B S) G m 6468 := extend_exact size_eq exactE coh sub hslots p230 test230
  have p232 : Prefix (block B S) G m 6496 := extend_exact size_eq exactE coh sub hslots p231 test231
  have p233 : Prefix (block B S) G m 6524 := extend_exact size_eq exactE coh sub hslots p232 test232
  have p234 : Prefix (block B S) G m 6552 := extend_exact size_eq exactE coh sub hslots p233 test233
  have p235 : Prefix (block B S) G m 6580 := extend_exact size_eq exactE coh sub hslots p234 test234
  have p236 : Prefix (block B S) G m 6608 := extend_exact size_eq exactE coh sub hslots p235 test235
  have p237 : Prefix (block B S) G m 6636 := extend_exact size_eq exactE coh sub hslots p236 test236
  have p238 : Prefix (block B S) G m 6664 := extend_exact size_eq exactE coh sub hslots p237 test237
  have p239 : Prefix (block B S) G m 6692 := extend_exact size_eq exactE coh sub hslots p238 test238
  have p240 : Prefix (block B S) G m 6720 := extend_exact size_eq exactE coh sub hslots p239 test239
  exact p240
end ShanDenseSearch.Fano2426Cap012.F2426CapQ9
