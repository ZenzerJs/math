import F2426CapQ8C32
import F2426CapQ8C33
import F2426CapQ8C34
import F2426CapQ8C35
import F2426CapQ8C36
import F2426CapQ8C37
import F2426CapQ8C38
import F2426CapQ8C39
import F2426CapQ8Join3

namespace ShanDenseSearch.Fano2426Cap012.F2426CapQ8
open Fano2424.DAG Fano2424.Fast Fano13 Fano12 Fano2426Numeric
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem prefixThrough4800 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) : Prefix (block B S) G m 4800 := by
  have p96 : Prefix (block B S) G m 3840 := prefixThrough3840 coh sub hslots
  have p97 : Prefix (block B S) G m 3880 := extend_exact size_eq exactE coh sub hslots p96 test96
  have p98 : Prefix (block B S) G m 3920 := extend_exact size_eq exactE coh sub hslots p97 test97
  have p99 : Prefix (block B S) G m 3960 := extend_exact size_eq exactE coh sub hslots p98 test98
  have p100 : Prefix (block B S) G m 4000 := extend_exact size_eq exactE coh sub hslots p99 test99
  have p101 : Prefix (block B S) G m 4040 := extend_exact size_eq exactE coh sub hslots p100 test100
  have p102 : Prefix (block B S) G m 4080 := extend_exact size_eq exactE coh sub hslots p101 test101
  have p103 : Prefix (block B S) G m 4120 := extend_exact size_eq exactE coh sub hslots p102 test102
  have p104 : Prefix (block B S) G m 4160 := extend_exact size_eq exactE coh sub hslots p103 test103
  have p105 : Prefix (block B S) G m 4200 := extend_exact size_eq exactE coh sub hslots p104 test104
  have p106 : Prefix (block B S) G m 4240 := extend_exact size_eq exactE coh sub hslots p105 test105
  have p107 : Prefix (block B S) G m 4280 := extend_exact size_eq exactE coh sub hslots p106 test106
  have p108 : Prefix (block B S) G m 4320 := extend_exact size_eq exactE coh sub hslots p107 test107
  have p109 : Prefix (block B S) G m 4360 := extend_exact size_eq exactE coh sub hslots p108 test108
  have p110 : Prefix (block B S) G m 4400 := extend_exact size_eq exactE coh sub hslots p109 test109
  have p111 : Prefix (block B S) G m 4440 := extend_exact size_eq exactE coh sub hslots p110 test110
  have p112 : Prefix (block B S) G m 4480 := extend_exact size_eq exactE coh sub hslots p111 test111
  have p113 : Prefix (block B S) G m 4520 := extend_exact size_eq exactE coh sub hslots p112 test112
  have p114 : Prefix (block B S) G m 4560 := extend_exact size_eq exactE coh sub hslots p113 test113
  have p115 : Prefix (block B S) G m 4600 := extend_exact size_eq exactE coh sub hslots p114 test114
  have p116 : Prefix (block B S) G m 4640 := extend_exact size_eq exactE coh sub hslots p115 test115
  have p117 : Prefix (block B S) G m 4680 := extend_exact size_eq exactE coh sub hslots p116 test116
  have p118 : Prefix (block B S) G m 4720 := extend_exact size_eq exactE coh sub hslots p117 test117
  have p119 : Prefix (block B S) G m 4760 := extend_exact size_eq exactE coh sub hslots p118 test118
  have p120 : Prefix (block B S) G m 4800 := extend_exact size_eq exactE coh sub hslots p119 test119
  exact p120
end ShanDenseSearch.Fano2426Cap012.F2426CapQ8
