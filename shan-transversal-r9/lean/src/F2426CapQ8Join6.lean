import F2426CapQ8C48
import F2426CapQ8C49
import F2426CapQ8C50
import F2426CapQ8C51
import F2426CapQ8C52
import F2426CapQ8C53
import F2426CapQ8C54
import F2426CapQ8C55
import F2426CapQ8Join5

namespace ShanDenseSearch.Fano2426Cap012.F2426CapQ8
open Fano2424.DAG Fano2424.Fast Fano13 Fano12 Fano2426Numeric
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem prefixThrough6720 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) : Prefix (block B S) G m 6720 := by
  have p144 : Prefix (block B S) G m 5760 := prefixThrough5760 coh sub hslots
  have p145 : Prefix (block B S) G m 5800 := extend_exact size_eq exactE coh sub hslots p144 test144
  have p146 : Prefix (block B S) G m 5840 := extend_exact size_eq exactE coh sub hslots p145 test145
  have p147 : Prefix (block B S) G m 5880 := extend_exact size_eq exactE coh sub hslots p146 test146
  have p148 : Prefix (block B S) G m 5920 := extend_exact size_eq exactE coh sub hslots p147 test147
  have p149 : Prefix (block B S) G m 5960 := extend_exact size_eq exactE coh sub hslots p148 test148
  have p150 : Prefix (block B S) G m 6000 := extend_exact size_eq exactE coh sub hslots p149 test149
  have p151 : Prefix (block B S) G m 6040 := extend_exact size_eq exactE coh sub hslots p150 test150
  have p152 : Prefix (block B S) G m 6080 := extend_exact size_eq exactE coh sub hslots p151 test151
  have p153 : Prefix (block B S) G m 6120 := extend_exact size_eq exactE coh sub hslots p152 test152
  have p154 : Prefix (block B S) G m 6160 := extend_exact size_eq exactE coh sub hslots p153 test153
  have p155 : Prefix (block B S) G m 6200 := extend_exact size_eq exactE coh sub hslots p154 test154
  have p156 : Prefix (block B S) G m 6240 := extend_exact size_eq exactE coh sub hslots p155 test155
  have p157 : Prefix (block B S) G m 6280 := extend_exact size_eq exactE coh sub hslots p156 test156
  have p158 : Prefix (block B S) G m 6320 := extend_exact size_eq exactE coh sub hslots p157 test157
  have p159 : Prefix (block B S) G m 6360 := extend_exact size_eq exactE coh sub hslots p158 test158
  have p160 : Prefix (block B S) G m 6400 := extend_exact size_eq exactE coh sub hslots p159 test159
  have p161 : Prefix (block B S) G m 6440 := extend_exact size_eq exactE coh sub hslots p160 test160
  have p162 : Prefix (block B S) G m 6480 := extend_exact size_eq exactE coh sub hslots p161 test161
  have p163 : Prefix (block B S) G m 6520 := extend_exact size_eq exactE coh sub hslots p162 test162
  have p164 : Prefix (block B S) G m 6560 := extend_exact size_eq exactE coh sub hslots p163 test163
  have p165 : Prefix (block B S) G m 6600 := extend_exact size_eq exactE coh sub hslots p164 test164
  have p166 : Prefix (block B S) G m 6640 := extend_exact size_eq exactE coh sub hslots p165 test165
  have p167 : Prefix (block B S) G m 6680 := extend_exact size_eq exactE coh sub hslots p166 test166
  have p168 : Prefix (block B S) G m 6720 := extend_exact size_eq exactE coh sub hslots p167 test167
  exact p168
end ShanDenseSearch.Fano2426Cap012.F2426CapQ8
