import F2426CapQ10C40
import F2426CapQ10C41
import F2426CapQ10C42
import F2426CapQ10C43
import F2426CapQ10C44
import F2426CapQ10C45
import F2426CapQ10C46
import F2426CapQ10C47
import F2426CapQ10Join4

namespace ShanDenseSearch.Fano2426Cap012.F2426CapQ10
open Fano2424.DAG Fano2424.Fast Fano13 Fano12 Fano2426Numeric
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem prefixThrough8064 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) : Prefix (block B S) G m 8064 := by
  have p120 : Prefix (block B S) G m 6720 := prefixThrough6720 coh sub hslots
  have p121 : Prefix (block B S) G m 6776 := extend_exact size_eq exactE coh sub hslots p120 test120
  have p122 : Prefix (block B S) G m 6832 := extend_exact size_eq exactE coh sub hslots p121 test121
  have p123 : Prefix (block B S) G m 6888 := extend_exact size_eq exactE coh sub hslots p122 test122
  have p124 : Prefix (block B S) G m 6944 := extend_exact size_eq exactE coh sub hslots p123 test123
  have p125 : Prefix (block B S) G m 7000 := extend_exact size_eq exactE coh sub hslots p124 test124
  have p126 : Prefix (block B S) G m 7056 := extend_exact size_eq exactE coh sub hslots p125 test125
  have p127 : Prefix (block B S) G m 7112 := extend_exact size_eq exactE coh sub hslots p126 test126
  have p128 : Prefix (block B S) G m 7168 := extend_exact size_eq exactE coh sub hslots p127 test127
  have p129 : Prefix (block B S) G m 7224 := extend_exact size_eq exactE coh sub hslots p128 test128
  have p130 : Prefix (block B S) G m 7280 := extend_exact size_eq exactE coh sub hslots p129 test129
  have p131 : Prefix (block B S) G m 7336 := extend_exact size_eq exactE coh sub hslots p130 test130
  have p132 : Prefix (block B S) G m 7392 := extend_exact size_eq exactE coh sub hslots p131 test131
  have p133 : Prefix (block B S) G m 7448 := extend_exact size_eq exactE coh sub hslots p132 test132
  have p134 : Prefix (block B S) G m 7504 := extend_exact size_eq exactE coh sub hslots p133 test133
  have p135 : Prefix (block B S) G m 7560 := extend_exact size_eq exactE coh sub hslots p134 test134
  have p136 : Prefix (block B S) G m 7616 := extend_exact size_eq exactE coh sub hslots p135 test135
  have p137 : Prefix (block B S) G m 7672 := extend_exact size_eq exactE coh sub hslots p136 test136
  have p138 : Prefix (block B S) G m 7728 := extend_exact size_eq exactE coh sub hslots p137 test137
  have p139 : Prefix (block B S) G m 7784 := extend_exact size_eq exactE coh sub hslots p138 test138
  have p140 : Prefix (block B S) G m 7840 := extend_exact size_eq exactE coh sub hslots p139 test139
  have p141 : Prefix (block B S) G m 7896 := extend_exact size_eq exactE coh sub hslots p140 test140
  have p142 : Prefix (block B S) G m 7952 := extend_exact size_eq exactE coh sub hslots p141 test141
  have p143 : Prefix (block B S) G m 8008 := extend_exact size_eq exactE coh sub hslots p142 test142
  have p144 : Prefix (block B S) G m 8064 := extend_exact size_eq exactE coh sub hslots p143 test143
  exact p144
end ShanDenseSearch.Fano2426Cap012.F2426CapQ10
