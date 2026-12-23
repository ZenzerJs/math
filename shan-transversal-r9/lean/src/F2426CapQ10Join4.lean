import F2426CapQ10C32
import F2426CapQ10C33
import F2426CapQ10C34
import F2426CapQ10C35
import F2426CapQ10C36
import F2426CapQ10C37
import F2426CapQ10C38
import F2426CapQ10C39
import F2426CapQ10Join3

namespace ShanDenseSearch.Fano2426Cap012.F2426CapQ10
open Fano2424.DAG Fano2424.Fast Fano13 Fano12 Fano2426Numeric
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem prefixThrough6720 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) : Prefix (block B S) G m 6720 := by
  have p96 : Prefix (block B S) G m 5376 := prefixThrough5376 coh sub hslots
  have p97 : Prefix (block B S) G m 5432 := extend_exact size_eq exactE coh sub hslots p96 test96
  have p98 : Prefix (block B S) G m 5488 := extend_exact size_eq exactE coh sub hslots p97 test97
  have p99 : Prefix (block B S) G m 5544 := extend_exact size_eq exactE coh sub hslots p98 test98
  have p100 : Prefix (block B S) G m 5600 := extend_exact size_eq exactE coh sub hslots p99 test99
  have p101 : Prefix (block B S) G m 5656 := extend_exact size_eq exactE coh sub hslots p100 test100
  have p102 : Prefix (block B S) G m 5712 := extend_exact size_eq exactE coh sub hslots p101 test101
  have p103 : Prefix (block B S) G m 5768 := extend_exact size_eq exactE coh sub hslots p102 test102
  have p104 : Prefix (block B S) G m 5824 := extend_exact size_eq exactE coh sub hslots p103 test103
  have p105 : Prefix (block B S) G m 5880 := extend_exact size_eq exactE coh sub hslots p104 test104
  have p106 : Prefix (block B S) G m 5936 := extend_exact size_eq exactE coh sub hslots p105 test105
  have p107 : Prefix (block B S) G m 5992 := extend_exact size_eq exactE coh sub hslots p106 test106
  have p108 : Prefix (block B S) G m 6048 := extend_exact size_eq exactE coh sub hslots p107 test107
  have p109 : Prefix (block B S) G m 6104 := extend_exact size_eq exactE coh sub hslots p108 test108
  have p110 : Prefix (block B S) G m 6160 := extend_exact size_eq exactE coh sub hslots p109 test109
  have p111 : Prefix (block B S) G m 6216 := extend_exact size_eq exactE coh sub hslots p110 test110
  have p112 : Prefix (block B S) G m 6272 := extend_exact size_eq exactE coh sub hslots p111 test111
  have p113 : Prefix (block B S) G m 6328 := extend_exact size_eq exactE coh sub hslots p112 test112
  have p114 : Prefix (block B S) G m 6384 := extend_exact size_eq exactE coh sub hslots p113 test113
  have p115 : Prefix (block B S) G m 6440 := extend_exact size_eq exactE coh sub hslots p114 test114
  have p116 : Prefix (block B S) G m 6496 := extend_exact size_eq exactE coh sub hslots p115 test115
  have p117 : Prefix (block B S) G m 6552 := extend_exact size_eq exactE coh sub hslots p116 test116
  have p118 : Prefix (block B S) G m 6608 := extend_exact size_eq exactE coh sub hslots p117 test117
  have p119 : Prefix (block B S) G m 6664 := extend_exact size_eq exactE coh sub hslots p118 test118
  have p120 : Prefix (block B S) G m 6720 := extend_exact size_eq exactE coh sub hslots p119 test119
  exact p120
end ShanDenseSearch.Fano2426Cap012.F2426CapQ10
