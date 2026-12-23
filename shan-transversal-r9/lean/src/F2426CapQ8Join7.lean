import F2426CapQ8C56
import F2426CapQ8C57
import F2426CapQ8C58
import F2426CapQ8C59
import F2426CapQ8C60
import F2426CapQ8C61
import F2426CapQ8C62
import F2426CapQ8C63
import F2426CapQ8Join6

namespace ShanDenseSearch.Fano2426Cap012.F2426CapQ8
open Fano2424.DAG Fano2424.Fast Fano13 Fano12 Fano2426Numeric
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem prefixThrough7680 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) : Prefix (block B S) G m 7680 := by
  have p168 : Prefix (block B S) G m 6720 := prefixThrough6720 coh sub hslots
  have p169 : Prefix (block B S) G m 6760 := extend_exact size_eq exactE coh sub hslots p168 test168
  have p170 : Prefix (block B S) G m 6800 := extend_exact size_eq exactE coh sub hslots p169 test169
  have p171 : Prefix (block B S) G m 6840 := extend_exact size_eq exactE coh sub hslots p170 test170
  have p172 : Prefix (block B S) G m 6880 := extend_exact size_eq exactE coh sub hslots p171 test171
  have p173 : Prefix (block B S) G m 6920 := extend_exact size_eq exactE coh sub hslots p172 test172
  have p174 : Prefix (block B S) G m 6960 := extend_exact size_eq exactE coh sub hslots p173 test173
  have p175 : Prefix (block B S) G m 7000 := extend_exact size_eq exactE coh sub hslots p174 test174
  have p176 : Prefix (block B S) G m 7040 := extend_exact size_eq exactE coh sub hslots p175 test175
  have p177 : Prefix (block B S) G m 7080 := extend_exact size_eq exactE coh sub hslots p176 test176
  have p178 : Prefix (block B S) G m 7120 := extend_exact size_eq exactE coh sub hslots p177 test177
  have p179 : Prefix (block B S) G m 7160 := extend_exact size_eq exactE coh sub hslots p178 test178
  have p180 : Prefix (block B S) G m 7200 := extend_exact size_eq exactE coh sub hslots p179 test179
  have p181 : Prefix (block B S) G m 7240 := extend_exact size_eq exactE coh sub hslots p180 test180
  have p182 : Prefix (block B S) G m 7280 := extend_exact size_eq exactE coh sub hslots p181 test181
  have p183 : Prefix (block B S) G m 7320 := extend_exact size_eq exactE coh sub hslots p182 test182
  have p184 : Prefix (block B S) G m 7360 := extend_exact size_eq exactE coh sub hslots p183 test183
  have p185 : Prefix (block B S) G m 7400 := extend_exact size_eq exactE coh sub hslots p184 test184
  have p186 : Prefix (block B S) G m 7440 := extend_exact size_eq exactE coh sub hslots p185 test185
  have p187 : Prefix (block B S) G m 7480 := extend_exact size_eq exactE coh sub hslots p186 test186
  have p188 : Prefix (block B S) G m 7520 := extend_exact size_eq exactE coh sub hslots p187 test187
  have p189 : Prefix (block B S) G m 7560 := extend_exact size_eq exactE coh sub hslots p188 test188
  have p190 : Prefix (block B S) G m 7600 := extend_exact size_eq exactE coh sub hslots p189 test189
  have p191 : Prefix (block B S) G m 7640 := extend_exact size_eq exactE coh sub hslots p190 test190
  have p192 : Prefix (block B S) G m 7680 := extend_exact size_eq exactE coh sub hslots p191 test191
  exact p192
end ShanDenseSearch.Fano2426Cap012.F2426CapQ8
