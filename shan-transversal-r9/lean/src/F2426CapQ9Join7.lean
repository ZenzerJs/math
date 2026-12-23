import F2426CapQ9C56
import F2426CapQ9C57
import F2426CapQ9C58
import F2426CapQ9C59
import F2426CapQ9C60
import F2426CapQ9C61
import F2426CapQ9C62
import F2426CapQ9C63
import F2426CapQ9Join6

namespace ShanDenseSearch.Fano2426Cap012.F2426CapQ9
open Fano2424.DAG Fano2424.Fast Fano13 Fano12 Fano2426Numeric
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem prefixThrough5376 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) : Prefix (block B S) G m 5376 := by
  have p168 : Prefix (block B S) G m 4704 := prefixThrough4704 coh sub hslots
  have p169 : Prefix (block B S) G m 4732 := extend_exact size_eq exactE coh sub hslots p168 test168
  have p170 : Prefix (block B S) G m 4760 := extend_exact size_eq exactE coh sub hslots p169 test169
  have p171 : Prefix (block B S) G m 4788 := extend_exact size_eq exactE coh sub hslots p170 test170
  have p172 : Prefix (block B S) G m 4816 := extend_exact size_eq exactE coh sub hslots p171 test171
  have p173 : Prefix (block B S) G m 4844 := extend_exact size_eq exactE coh sub hslots p172 test172
  have p174 : Prefix (block B S) G m 4872 := extend_exact size_eq exactE coh sub hslots p173 test173
  have p175 : Prefix (block B S) G m 4900 := extend_exact size_eq exactE coh sub hslots p174 test174
  have p176 : Prefix (block B S) G m 4928 := extend_exact size_eq exactE coh sub hslots p175 test175
  have p177 : Prefix (block B S) G m 4956 := extend_exact size_eq exactE coh sub hslots p176 test176
  have p178 : Prefix (block B S) G m 4984 := extend_exact size_eq exactE coh sub hslots p177 test177
  have p179 : Prefix (block B S) G m 5012 := extend_exact size_eq exactE coh sub hslots p178 test178
  have p180 : Prefix (block B S) G m 5040 := extend_exact size_eq exactE coh sub hslots p179 test179
  have p181 : Prefix (block B S) G m 5068 := extend_exact size_eq exactE coh sub hslots p180 test180
  have p182 : Prefix (block B S) G m 5096 := extend_exact size_eq exactE coh sub hslots p181 test181
  have p183 : Prefix (block B S) G m 5124 := extend_exact size_eq exactE coh sub hslots p182 test182
  have p184 : Prefix (block B S) G m 5152 := extend_exact size_eq exactE coh sub hslots p183 test183
  have p185 : Prefix (block B S) G m 5180 := extend_exact size_eq exactE coh sub hslots p184 test184
  have p186 : Prefix (block B S) G m 5208 := extend_exact size_eq exactE coh sub hslots p185 test185
  have p187 : Prefix (block B S) G m 5236 := extend_exact size_eq exactE coh sub hslots p186 test186
  have p188 : Prefix (block B S) G m 5264 := extend_exact size_eq exactE coh sub hslots p187 test187
  have p189 : Prefix (block B S) G m 5292 := extend_exact size_eq exactE coh sub hslots p188 test188
  have p190 : Prefix (block B S) G m 5320 := extend_exact size_eq exactE coh sub hslots p189 test189
  have p191 : Prefix (block B S) G m 5348 := extend_exact size_eq exactE coh sub hslots p190 test190
  have p192 : Prefix (block B S) G m 5376 := extend_exact size_eq exactE coh sub hslots p191 test191
  exact p192
end ShanDenseSearch.Fano2426Cap012.F2426CapQ9
