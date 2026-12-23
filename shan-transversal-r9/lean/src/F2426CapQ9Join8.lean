import F2426CapQ9C64
import F2426CapQ9C65
import F2426CapQ9C66
import F2426CapQ9C67
import F2426CapQ9C68
import F2426CapQ9C69
import F2426CapQ9C70
import F2426CapQ9C71
import F2426CapQ9Join7

namespace ShanDenseSearch.Fano2426Cap012.F2426CapQ9
open Fano2424.DAG Fano2424.Fast Fano13 Fano12 Fano2426Numeric
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem prefixThrough6048 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) : Prefix (block B S) G m 6048 := by
  have p192 : Prefix (block B S) G m 5376 := prefixThrough5376 coh sub hslots
  have p193 : Prefix (block B S) G m 5404 := extend_exact size_eq exactE coh sub hslots p192 test192
  have p194 : Prefix (block B S) G m 5432 := extend_exact size_eq exactE coh sub hslots p193 test193
  have p195 : Prefix (block B S) G m 5460 := extend_exact size_eq exactE coh sub hslots p194 test194
  have p196 : Prefix (block B S) G m 5488 := extend_exact size_eq exactE coh sub hslots p195 test195
  have p197 : Prefix (block B S) G m 5516 := extend_exact size_eq exactE coh sub hslots p196 test196
  have p198 : Prefix (block B S) G m 5544 := extend_exact size_eq exactE coh sub hslots p197 test197
  have p199 : Prefix (block B S) G m 5572 := extend_exact size_eq exactE coh sub hslots p198 test198
  have p200 : Prefix (block B S) G m 5600 := extend_exact size_eq exactE coh sub hslots p199 test199
  have p201 : Prefix (block B S) G m 5628 := extend_exact size_eq exactE coh sub hslots p200 test200
  have p202 : Prefix (block B S) G m 5656 := extend_exact size_eq exactE coh sub hslots p201 test201
  have p203 : Prefix (block B S) G m 5684 := extend_exact size_eq exactE coh sub hslots p202 test202
  have p204 : Prefix (block B S) G m 5712 := extend_exact size_eq exactE coh sub hslots p203 test203
  have p205 : Prefix (block B S) G m 5740 := extend_exact size_eq exactE coh sub hslots p204 test204
  have p206 : Prefix (block B S) G m 5768 := extend_exact size_eq exactE coh sub hslots p205 test205
  have p207 : Prefix (block B S) G m 5796 := extend_exact size_eq exactE coh sub hslots p206 test206
  have p208 : Prefix (block B S) G m 5824 := extend_exact size_eq exactE coh sub hslots p207 test207
  have p209 : Prefix (block B S) G m 5852 := extend_exact size_eq exactE coh sub hslots p208 test208
  have p210 : Prefix (block B S) G m 5880 := extend_exact size_eq exactE coh sub hslots p209 test209
  have p211 : Prefix (block B S) G m 5908 := extend_exact size_eq exactE coh sub hslots p210 test210
  have p212 : Prefix (block B S) G m 5936 := extend_exact size_eq exactE coh sub hslots p211 test211
  have p213 : Prefix (block B S) G m 5964 := extend_exact size_eq exactE coh sub hslots p212 test212
  have p214 : Prefix (block B S) G m 5992 := extend_exact size_eq exactE coh sub hslots p213 test213
  have p215 : Prefix (block B S) G m 6020 := extend_exact size_eq exactE coh sub hslots p214 test214
  have p216 : Prefix (block B S) G m 6048 := extend_exact size_eq exactE coh sub hslots p215 test215
  exact p216
end ShanDenseSearch.Fano2426Cap012.F2426CapQ9
