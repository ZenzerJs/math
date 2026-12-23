import F2426CapQ9C40
import F2426CapQ9C41
import F2426CapQ9C42
import F2426CapQ9C43
import F2426CapQ9C44
import F2426CapQ9C45
import F2426CapQ9C46
import F2426CapQ9C47
import F2426CapQ9Join4

namespace ShanDenseSearch.Fano2426Cap012.F2426CapQ9
open Fano2424.DAG Fano2424.Fast Fano13 Fano12 Fano2426Numeric
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem prefixThrough4032 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) : Prefix (block B S) G m 4032 := by
  have p120 : Prefix (block B S) G m 3360 := prefixThrough3360 coh sub hslots
  have p121 : Prefix (block B S) G m 3388 := extend_exact size_eq exactE coh sub hslots p120 test120
  have p122 : Prefix (block B S) G m 3416 := extend_exact size_eq exactE coh sub hslots p121 test121
  have p123 : Prefix (block B S) G m 3444 := extend_exact size_eq exactE coh sub hslots p122 test122
  have p124 : Prefix (block B S) G m 3472 := extend_exact size_eq exactE coh sub hslots p123 test123
  have p125 : Prefix (block B S) G m 3500 := extend_exact size_eq exactE coh sub hslots p124 test124
  have p126 : Prefix (block B S) G m 3528 := extend_exact size_eq exactE coh sub hslots p125 test125
  have p127 : Prefix (block B S) G m 3556 := extend_exact size_eq exactE coh sub hslots p126 test126
  have p128 : Prefix (block B S) G m 3584 := extend_exact size_eq exactE coh sub hslots p127 test127
  have p129 : Prefix (block B S) G m 3612 := extend_exact size_eq exactE coh sub hslots p128 test128
  have p130 : Prefix (block B S) G m 3640 := extend_exact size_eq exactE coh sub hslots p129 test129
  have p131 : Prefix (block B S) G m 3668 := extend_exact size_eq exactE coh sub hslots p130 test130
  have p132 : Prefix (block B S) G m 3696 := extend_exact size_eq exactE coh sub hslots p131 test131
  have p133 : Prefix (block B S) G m 3724 := extend_exact size_eq exactE coh sub hslots p132 test132
  have p134 : Prefix (block B S) G m 3752 := extend_exact size_eq exactE coh sub hslots p133 test133
  have p135 : Prefix (block B S) G m 3780 := extend_exact size_eq exactE coh sub hslots p134 test134
  have p136 : Prefix (block B S) G m 3808 := extend_exact size_eq exactE coh sub hslots p135 test135
  have p137 : Prefix (block B S) G m 3836 := extend_exact size_eq exactE coh sub hslots p136 test136
  have p138 : Prefix (block B S) G m 3864 := extend_exact size_eq exactE coh sub hslots p137 test137
  have p139 : Prefix (block B S) G m 3892 := extend_exact size_eq exactE coh sub hslots p138 test138
  have p140 : Prefix (block B S) G m 3920 := extend_exact size_eq exactE coh sub hslots p139 test139
  have p141 : Prefix (block B S) G m 3948 := extend_exact size_eq exactE coh sub hslots p140 test140
  have p142 : Prefix (block B S) G m 3976 := extend_exact size_eq exactE coh sub hslots p141 test141
  have p143 : Prefix (block B S) G m 4004 := extend_exact size_eq exactE coh sub hslots p142 test142
  have p144 : Prefix (block B S) G m 4032 := extend_exact size_eq exactE coh sub hslots p143 test143
  exact p144
end ShanDenseSearch.Fano2426Cap012.F2426CapQ9
