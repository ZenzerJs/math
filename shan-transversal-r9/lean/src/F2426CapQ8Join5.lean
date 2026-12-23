import F2426CapQ8C40
import F2426CapQ8C41
import F2426CapQ8C42
import F2426CapQ8C43
import F2426CapQ8C44
import F2426CapQ8C45
import F2426CapQ8C46
import F2426CapQ8C47
import F2426CapQ8Join4

namespace ShanDenseSearch.Fano2426Cap012.F2426CapQ8
open Fano2424.DAG Fano2424.Fast Fano13 Fano12 Fano2426Numeric
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem prefixThrough5760 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) : Prefix (block B S) G m 5760 := by
  have p120 : Prefix (block B S) G m 4800 := prefixThrough4800 coh sub hslots
  have p121 : Prefix (block B S) G m 4840 := extend_exact size_eq exactE coh sub hslots p120 test120
  have p122 : Prefix (block B S) G m 4880 := extend_exact size_eq exactE coh sub hslots p121 test121
  have p123 : Prefix (block B S) G m 4920 := extend_exact size_eq exactE coh sub hslots p122 test122
  have p124 : Prefix (block B S) G m 4960 := extend_exact size_eq exactE coh sub hslots p123 test123
  have p125 : Prefix (block B S) G m 5000 := extend_exact size_eq exactE coh sub hslots p124 test124
  have p126 : Prefix (block B S) G m 5040 := extend_exact size_eq exactE coh sub hslots p125 test125
  have p127 : Prefix (block B S) G m 5080 := extend_exact size_eq exactE coh sub hslots p126 test126
  have p128 : Prefix (block B S) G m 5120 := extend_exact size_eq exactE coh sub hslots p127 test127
  have p129 : Prefix (block B S) G m 5160 := extend_exact size_eq exactE coh sub hslots p128 test128
  have p130 : Prefix (block B S) G m 5200 := extend_exact size_eq exactE coh sub hslots p129 test129
  have p131 : Prefix (block B S) G m 5240 := extend_exact size_eq exactE coh sub hslots p130 test130
  have p132 : Prefix (block B S) G m 5280 := extend_exact size_eq exactE coh sub hslots p131 test131
  have p133 : Prefix (block B S) G m 5320 := extend_exact size_eq exactE coh sub hslots p132 test132
  have p134 : Prefix (block B S) G m 5360 := extend_exact size_eq exactE coh sub hslots p133 test133
  have p135 : Prefix (block B S) G m 5400 := extend_exact size_eq exactE coh sub hslots p134 test134
  have p136 : Prefix (block B S) G m 5440 := extend_exact size_eq exactE coh sub hslots p135 test135
  have p137 : Prefix (block B S) G m 5480 := extend_exact size_eq exactE coh sub hslots p136 test136
  have p138 : Prefix (block B S) G m 5520 := extend_exact size_eq exactE coh sub hslots p137 test137
  have p139 : Prefix (block B S) G m 5560 := extend_exact size_eq exactE coh sub hslots p138 test138
  have p140 : Prefix (block B S) G m 5600 := extend_exact size_eq exactE coh sub hslots p139 test139
  have p141 : Prefix (block B S) G m 5640 := extend_exact size_eq exactE coh sub hslots p140 test140
  have p142 : Prefix (block B S) G m 5680 := extend_exact size_eq exactE coh sub hslots p141 test141
  have p143 : Prefix (block B S) G m 5720 := extend_exact size_eq exactE coh sub hslots p142 test142
  have p144 : Prefix (block B S) G m 5760 := extend_exact size_eq exactE coh sub hslots p143 test143
  exact p144
end ShanDenseSearch.Fano2426Cap012.F2426CapQ8
