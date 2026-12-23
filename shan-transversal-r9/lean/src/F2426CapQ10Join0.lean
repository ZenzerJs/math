import F2426CapQ10C0
import F2426CapQ10C1
import F2426CapQ10C2
import F2426CapQ10C3
import F2426CapQ10C4
import F2426CapQ10C5
import F2426CapQ10C6
import F2426CapQ10C7

namespace ShanDenseSearch.Fano2426Cap012.F2426CapQ10
open Fano2424.DAG Fano2424.Fast Fano13 Fano12 Fano2426Numeric
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem prefixThrough1344 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) : Prefix (block B S) G m 1344 := by
  have p0 : Prefix (block B S) G m 0 := by intro i hi; omega
  have p1 : Prefix (block B S) G m 56 := extend_exact size_eq exactE coh sub hslots p0 test0
  have p2 : Prefix (block B S) G m 112 := extend_exact size_eq exactE coh sub hslots p1 test1
  have p3 : Prefix (block B S) G m 168 := extend_exact size_eq exactE coh sub hslots p2 test2
  have p4 : Prefix (block B S) G m 224 := extend_exact size_eq exactE coh sub hslots p3 test3
  have p5 : Prefix (block B S) G m 280 := extend_exact size_eq exactE coh sub hslots p4 test4
  have p6 : Prefix (block B S) G m 336 := extend_exact size_eq exactE coh sub hslots p5 test5
  have p7 : Prefix (block B S) G m 392 := extend_exact size_eq exactE coh sub hslots p6 test6
  have p8 : Prefix (block B S) G m 448 := extend_exact size_eq exactE coh sub hslots p7 test7
  have p9 : Prefix (block B S) G m 504 := extend_exact size_eq exactE coh sub hslots p8 test8
  have p10 : Prefix (block B S) G m 560 := extend_exact size_eq exactE coh sub hslots p9 test9
  have p11 : Prefix (block B S) G m 616 := extend_exact size_eq exactE coh sub hslots p10 test10
  have p12 : Prefix (block B S) G m 672 := extend_exact size_eq exactE coh sub hslots p11 test11
  have p13 : Prefix (block B S) G m 728 := extend_exact size_eq exactE coh sub hslots p12 test12
  have p14 : Prefix (block B S) G m 784 := extend_exact size_eq exactE coh sub hslots p13 test13
  have p15 : Prefix (block B S) G m 840 := extend_exact size_eq exactE coh sub hslots p14 test14
  have p16 : Prefix (block B S) G m 896 := extend_exact size_eq exactE coh sub hslots p15 test15
  have p17 : Prefix (block B S) G m 952 := extend_exact size_eq exactE coh sub hslots p16 test16
  have p18 : Prefix (block B S) G m 1008 := extend_exact size_eq exactE coh sub hslots p17 test17
  have p19 : Prefix (block B S) G m 1064 := extend_exact size_eq exactE coh sub hslots p18 test18
  have p20 : Prefix (block B S) G m 1120 := extend_exact size_eq exactE coh sub hslots p19 test19
  have p21 : Prefix (block B S) G m 1176 := extend_exact size_eq exactE coh sub hslots p20 test20
  have p22 : Prefix (block B S) G m 1232 := extend_exact size_eq exactE coh sub hslots p21 test21
  have p23 : Prefix (block B S) G m 1288 := extend_exact size_eq exactE coh sub hslots p22 test22
  have p24 : Prefix (block B S) G m 1344 := extend_exact size_eq exactE coh sub hslots p23 test23
  exact p24
end ShanDenseSearch.Fano2426Cap012.F2426CapQ10
