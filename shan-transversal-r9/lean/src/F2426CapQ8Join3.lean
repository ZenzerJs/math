import F2426CapQ8C24
import F2426CapQ8C25
import F2426CapQ8C26
import F2426CapQ8C27
import F2426CapQ8C28
import F2426CapQ8C29
import F2426CapQ8C30
import F2426CapQ8C31
import F2426CapQ8Join2

namespace ShanDenseSearch.Fano2426Cap012.F2426CapQ8
open Fano2424.DAG Fano2424.Fast Fano13 Fano12 Fano2426Numeric
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem prefixThrough3840 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) : Prefix (block B S) G m 3840 := by
  have p72 : Prefix (block B S) G m 2880 := prefixThrough2880 coh sub hslots
  have p73 : Prefix (block B S) G m 2920 := extend_exact size_eq exactE coh sub hslots p72 test72
  have p74 : Prefix (block B S) G m 2960 := extend_exact size_eq exactE coh sub hslots p73 test73
  have p75 : Prefix (block B S) G m 3000 := extend_exact size_eq exactE coh sub hslots p74 test74
  have p76 : Prefix (block B S) G m 3040 := extend_exact size_eq exactE coh sub hslots p75 test75
  have p77 : Prefix (block B S) G m 3080 := extend_exact size_eq exactE coh sub hslots p76 test76
  have p78 : Prefix (block B S) G m 3120 := extend_exact size_eq exactE coh sub hslots p77 test77
  have p79 : Prefix (block B S) G m 3160 := extend_exact size_eq exactE coh sub hslots p78 test78
  have p80 : Prefix (block B S) G m 3200 := extend_exact size_eq exactE coh sub hslots p79 test79
  have p81 : Prefix (block B S) G m 3240 := extend_exact size_eq exactE coh sub hslots p80 test80
  have p82 : Prefix (block B S) G m 3280 := extend_exact size_eq exactE coh sub hslots p81 test81
  have p83 : Prefix (block B S) G m 3320 := extend_exact size_eq exactE coh sub hslots p82 test82
  have p84 : Prefix (block B S) G m 3360 := extend_exact size_eq exactE coh sub hslots p83 test83
  have p85 : Prefix (block B S) G m 3400 := extend_exact size_eq exactE coh sub hslots p84 test84
  have p86 : Prefix (block B S) G m 3440 := extend_exact size_eq exactE coh sub hslots p85 test85
  have p87 : Prefix (block B S) G m 3480 := extend_exact size_eq exactE coh sub hslots p86 test86
  have p88 : Prefix (block B S) G m 3520 := extend_exact size_eq exactE coh sub hslots p87 test87
  have p89 : Prefix (block B S) G m 3560 := extend_exact size_eq exactE coh sub hslots p88 test88
  have p90 : Prefix (block B S) G m 3600 := extend_exact size_eq exactE coh sub hslots p89 test89
  have p91 : Prefix (block B S) G m 3640 := extend_exact size_eq exactE coh sub hslots p90 test90
  have p92 : Prefix (block B S) G m 3680 := extend_exact size_eq exactE coh sub hslots p91 test91
  have p93 : Prefix (block B S) G m 3720 := extend_exact size_eq exactE coh sub hslots p92 test92
  have p94 : Prefix (block B S) G m 3760 := extend_exact size_eq exactE coh sub hslots p93 test93
  have p95 : Prefix (block B S) G m 3800 := extend_exact size_eq exactE coh sub hslots p94 test94
  have p96 : Prefix (block B S) G m 3840 := extend_exact size_eq exactE coh sub hslots p95 test95
  exact p96
end ShanDenseSearch.Fano2426Cap012.F2426CapQ8
