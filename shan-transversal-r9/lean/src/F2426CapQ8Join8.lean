import F2426CapQ8C64
import F2426CapQ8C65
import F2426CapQ8C66
import F2426CapQ8C67
import F2426CapQ8C68
import F2426CapQ8C69
import F2426CapQ8C70
import F2426CapQ8C71
import F2426CapQ8Join7

namespace ShanDenseSearch.Fano2426Cap012.F2426CapQ8
open Fano2424.DAG Fano2424.Fast Fano13 Fano12 Fano2426Numeric
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem prefixThrough8640 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) : Prefix (block B S) G m 8640 := by
  have p192 : Prefix (block B S) G m 7680 := prefixThrough7680 coh sub hslots
  have p193 : Prefix (block B S) G m 7720 := extend_exact size_eq exactE coh sub hslots p192 test192
  have p194 : Prefix (block B S) G m 7760 := extend_exact size_eq exactE coh sub hslots p193 test193
  have p195 : Prefix (block B S) G m 7800 := extend_exact size_eq exactE coh sub hslots p194 test194
  have p196 : Prefix (block B S) G m 7840 := extend_exact size_eq exactE coh sub hslots p195 test195
  have p197 : Prefix (block B S) G m 7880 := extend_exact size_eq exactE coh sub hslots p196 test196
  have p198 : Prefix (block B S) G m 7920 := extend_exact size_eq exactE coh sub hslots p197 test197
  have p199 : Prefix (block B S) G m 7960 := extend_exact size_eq exactE coh sub hslots p198 test198
  have p200 : Prefix (block B S) G m 8000 := extend_exact size_eq exactE coh sub hslots p199 test199
  have p201 : Prefix (block B S) G m 8040 := extend_exact size_eq exactE coh sub hslots p200 test200
  have p202 : Prefix (block B S) G m 8080 := extend_exact size_eq exactE coh sub hslots p201 test201
  have p203 : Prefix (block B S) G m 8120 := extend_exact size_eq exactE coh sub hslots p202 test202
  have p204 : Prefix (block B S) G m 8160 := extend_exact size_eq exactE coh sub hslots p203 test203
  have p205 : Prefix (block B S) G m 8200 := extend_exact size_eq exactE coh sub hslots p204 test204
  have p206 : Prefix (block B S) G m 8240 := extend_exact size_eq exactE coh sub hslots p205 test205
  have p207 : Prefix (block B S) G m 8280 := extend_exact size_eq exactE coh sub hslots p206 test206
  have p208 : Prefix (block B S) G m 8320 := extend_exact size_eq exactE coh sub hslots p207 test207
  have p209 : Prefix (block B S) G m 8360 := extend_exact size_eq exactE coh sub hslots p208 test208
  have p210 : Prefix (block B S) G m 8400 := extend_exact size_eq exactE coh sub hslots p209 test209
  have p211 : Prefix (block B S) G m 8440 := extend_exact size_eq exactE coh sub hslots p210 test210
  have p212 : Prefix (block B S) G m 8480 := extend_exact size_eq exactE coh sub hslots p211 test211
  have p213 : Prefix (block B S) G m 8520 := extend_exact size_eq exactE coh sub hslots p212 test212
  have p214 : Prefix (block B S) G m 8560 := extend_exact size_eq exactE coh sub hslots p213 test213
  have p215 : Prefix (block B S) G m 8600 := extend_exact size_eq exactE coh sub hslots p214 test214
  have p216 : Prefix (block B S) G m 8640 := extend_exact size_eq exactE coh sub hslots p215 test215
  exact p216
end ShanDenseSearch.Fano2426Cap012.F2426CapQ8
