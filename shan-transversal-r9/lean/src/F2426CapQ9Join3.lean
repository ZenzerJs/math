import F2426CapQ9C24
import F2426CapQ9C25
import F2426CapQ9C26
import F2426CapQ9C27
import F2426CapQ9C28
import F2426CapQ9C29
import F2426CapQ9C30
import F2426CapQ9C31
import F2426CapQ9Join2

namespace ShanDenseSearch.Fano2426Cap012.F2426CapQ9
open Fano2424.DAG Fano2424.Fast Fano13 Fano12 Fano2426Numeric
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem prefixThrough2688 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) : Prefix (block B S) G m 2688 := by
  have p72 : Prefix (block B S) G m 2016 := prefixThrough2016 coh sub hslots
  have p73 : Prefix (block B S) G m 2044 := extend_exact size_eq exactE coh sub hslots p72 test72
  have p74 : Prefix (block B S) G m 2072 := extend_exact size_eq exactE coh sub hslots p73 test73
  have p75 : Prefix (block B S) G m 2100 := extend_exact size_eq exactE coh sub hslots p74 test74
  have p76 : Prefix (block B S) G m 2128 := extend_exact size_eq exactE coh sub hslots p75 test75
  have p77 : Prefix (block B S) G m 2156 := extend_exact size_eq exactE coh sub hslots p76 test76
  have p78 : Prefix (block B S) G m 2184 := extend_exact size_eq exactE coh sub hslots p77 test77
  have p79 : Prefix (block B S) G m 2212 := extend_exact size_eq exactE coh sub hslots p78 test78
  have p80 : Prefix (block B S) G m 2240 := extend_exact size_eq exactE coh sub hslots p79 test79
  have p81 : Prefix (block B S) G m 2268 := extend_exact size_eq exactE coh sub hslots p80 test80
  have p82 : Prefix (block B S) G m 2296 := extend_exact size_eq exactE coh sub hslots p81 test81
  have p83 : Prefix (block B S) G m 2324 := extend_exact size_eq exactE coh sub hslots p82 test82
  have p84 : Prefix (block B S) G m 2352 := extend_exact size_eq exactE coh sub hslots p83 test83
  have p85 : Prefix (block B S) G m 2380 := extend_exact size_eq exactE coh sub hslots p84 test84
  have p86 : Prefix (block B S) G m 2408 := extend_exact size_eq exactE coh sub hslots p85 test85
  have p87 : Prefix (block B S) G m 2436 := extend_exact size_eq exactE coh sub hslots p86 test86
  have p88 : Prefix (block B S) G m 2464 := extend_exact size_eq exactE coh sub hslots p87 test87
  have p89 : Prefix (block B S) G m 2492 := extend_exact size_eq exactE coh sub hslots p88 test88
  have p90 : Prefix (block B S) G m 2520 := extend_exact size_eq exactE coh sub hslots p89 test89
  have p91 : Prefix (block B S) G m 2548 := extend_exact size_eq exactE coh sub hslots p90 test90
  have p92 : Prefix (block B S) G m 2576 := extend_exact size_eq exactE coh sub hslots p91 test91
  have p93 : Prefix (block B S) G m 2604 := extend_exact size_eq exactE coh sub hslots p92 test92
  have p94 : Prefix (block B S) G m 2632 := extend_exact size_eq exactE coh sub hslots p93 test93
  have p95 : Prefix (block B S) G m 2660 := extend_exact size_eq exactE coh sub hslots p94 test94
  have p96 : Prefix (block B S) G m 2688 := extend_exact size_eq exactE coh sub hslots p95 test95
  exact p96
end ShanDenseSearch.Fano2426Cap012.F2426CapQ9
