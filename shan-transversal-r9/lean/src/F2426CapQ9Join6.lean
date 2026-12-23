import F2426CapQ9C48
import F2426CapQ9C49
import F2426CapQ9C50
import F2426CapQ9C51
import F2426CapQ9C52
import F2426CapQ9C53
import F2426CapQ9C54
import F2426CapQ9C55
import F2426CapQ9Join5

namespace ShanDenseSearch.Fano2426Cap012.F2426CapQ9
open Fano2424.DAG Fano2424.Fast Fano13 Fano12 Fano2426Numeric
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem prefixThrough4704 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) : Prefix (block B S) G m 4704 := by
  have p144 : Prefix (block B S) G m 4032 := prefixThrough4032 coh sub hslots
  have p145 : Prefix (block B S) G m 4060 := extend_exact size_eq exactE coh sub hslots p144 test144
  have p146 : Prefix (block B S) G m 4088 := extend_exact size_eq exactE coh sub hslots p145 test145
  have p147 : Prefix (block B S) G m 4116 := extend_exact size_eq exactE coh sub hslots p146 test146
  have p148 : Prefix (block B S) G m 4144 := extend_exact size_eq exactE coh sub hslots p147 test147
  have p149 : Prefix (block B S) G m 4172 := extend_exact size_eq exactE coh sub hslots p148 test148
  have p150 : Prefix (block B S) G m 4200 := extend_exact size_eq exactE coh sub hslots p149 test149
  have p151 : Prefix (block B S) G m 4228 := extend_exact size_eq exactE coh sub hslots p150 test150
  have p152 : Prefix (block B S) G m 4256 := extend_exact size_eq exactE coh sub hslots p151 test151
  have p153 : Prefix (block B S) G m 4284 := extend_exact size_eq exactE coh sub hslots p152 test152
  have p154 : Prefix (block B S) G m 4312 := extend_exact size_eq exactE coh sub hslots p153 test153
  have p155 : Prefix (block B S) G m 4340 := extend_exact size_eq exactE coh sub hslots p154 test154
  have p156 : Prefix (block B S) G m 4368 := extend_exact size_eq exactE coh sub hslots p155 test155
  have p157 : Prefix (block B S) G m 4396 := extend_exact size_eq exactE coh sub hslots p156 test156
  have p158 : Prefix (block B S) G m 4424 := extend_exact size_eq exactE coh sub hslots p157 test157
  have p159 : Prefix (block B S) G m 4452 := extend_exact size_eq exactE coh sub hslots p158 test158
  have p160 : Prefix (block B S) G m 4480 := extend_exact size_eq exactE coh sub hslots p159 test159
  have p161 : Prefix (block B S) G m 4508 := extend_exact size_eq exactE coh sub hslots p160 test160
  have p162 : Prefix (block B S) G m 4536 := extend_exact size_eq exactE coh sub hslots p161 test161
  have p163 : Prefix (block B S) G m 4564 := extend_exact size_eq exactE coh sub hslots p162 test162
  have p164 : Prefix (block B S) G m 4592 := extend_exact size_eq exactE coh sub hslots p163 test163
  have p165 : Prefix (block B S) G m 4620 := extend_exact size_eq exactE coh sub hslots p164 test164
  have p166 : Prefix (block B S) G m 4648 := extend_exact size_eq exactE coh sub hslots p165 test165
  have p167 : Prefix (block B S) G m 4676 := extend_exact size_eq exactE coh sub hslots p166 test166
  have p168 : Prefix (block B S) G m 4704 := extend_exact size_eq exactE coh sub hslots p167 test167
  exact p168
end ShanDenseSearch.Fano2426Cap012.F2426CapQ9
