import F2426CapQ8C72
import F2426CapQ8C73
import F2426CapQ8C74
import F2426CapQ8C75
import F2426CapQ8C76
import F2426CapQ8C77
import F2426CapQ8C78
import F2426CapQ8C79
import F2426CapQ8Join8

namespace ShanDenseSearch.Fano2426Cap012.F2426CapQ8
open Fano2424.DAG Fano2424.Fast Fano13 Fano12 Fano2426Numeric
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem prefixThrough9600 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) : Prefix (block B S) G m 9600 := by
  have p216 : Prefix (block B S) G m 8640 := prefixThrough8640 coh sub hslots
  have p217 : Prefix (block B S) G m 8680 := extend_exact size_eq exactE coh sub hslots p216 test216
  have p218 : Prefix (block B S) G m 8720 := extend_exact size_eq exactE coh sub hslots p217 test217
  have p219 : Prefix (block B S) G m 8760 := extend_exact size_eq exactE coh sub hslots p218 test218
  have p220 : Prefix (block B S) G m 8800 := extend_exact size_eq exactE coh sub hslots p219 test219
  have p221 : Prefix (block B S) G m 8840 := extend_exact size_eq exactE coh sub hslots p220 test220
  have p222 : Prefix (block B S) G m 8880 := extend_exact size_eq exactE coh sub hslots p221 test221
  have p223 : Prefix (block B S) G m 8920 := extend_exact size_eq exactE coh sub hslots p222 test222
  have p224 : Prefix (block B S) G m 8960 := extend_exact size_eq exactE coh sub hslots p223 test223
  have p225 : Prefix (block B S) G m 9000 := extend_exact size_eq exactE coh sub hslots p224 test224
  have p226 : Prefix (block B S) G m 9040 := extend_exact size_eq exactE coh sub hslots p225 test225
  have p227 : Prefix (block B S) G m 9080 := extend_exact size_eq exactE coh sub hslots p226 test226
  have p228 : Prefix (block B S) G m 9120 := extend_exact size_eq exactE coh sub hslots p227 test227
  have p229 : Prefix (block B S) G m 9160 := extend_exact size_eq exactE coh sub hslots p228 test228
  have p230 : Prefix (block B S) G m 9200 := extend_exact size_eq exactE coh sub hslots p229 test229
  have p231 : Prefix (block B S) G m 9240 := extend_exact size_eq exactE coh sub hslots p230 test230
  have p232 : Prefix (block B S) G m 9280 := extend_exact size_eq exactE coh sub hslots p231 test231
  have p233 : Prefix (block B S) G m 9320 := extend_exact size_eq exactE coh sub hslots p232 test232
  have p234 : Prefix (block B S) G m 9360 := extend_exact size_eq exactE coh sub hslots p233 test233
  have p235 : Prefix (block B S) G m 9400 := extend_exact size_eq exactE coh sub hslots p234 test234
  have p236 : Prefix (block B S) G m 9440 := extend_exact size_eq exactE coh sub hslots p235 test235
  have p237 : Prefix (block B S) G m 9480 := extend_exact size_eq exactE coh sub hslots p236 test236
  have p238 : Prefix (block B S) G m 9520 := extend_exact size_eq exactE coh sub hslots p237 test237
  have p239 : Prefix (block B S) G m 9560 := extend_exact size_eq exactE coh sub hslots p238 test238
  have p240 : Prefix (block B S) G m 9600 := extend_exact size_eq exactE coh sub hslots p239 test239
  exact p240
end ShanDenseSearch.Fano2426Cap012.F2426CapQ8
