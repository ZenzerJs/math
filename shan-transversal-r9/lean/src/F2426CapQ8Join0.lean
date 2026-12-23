import F2426CapQ8C0
import F2426CapQ8C1
import F2426CapQ8C2
import F2426CapQ8C3
import F2426CapQ8C4
import F2426CapQ8C5
import F2426CapQ8C6
import F2426CapQ8C7

namespace ShanDenseSearch.Fano2426Cap012.F2426CapQ8
open Fano2424.DAG Fano2424.Fast Fano13 Fano12 Fano2426Numeric
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem prefixThrough960 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) : Prefix (block B S) G m 960 := by
  have p0 : Prefix (block B S) G m 0 := by intro i hi; omega
  have p1 : Prefix (block B S) G m 40 := extend_exact size_eq exactE coh sub hslots p0 test0
  have p2 : Prefix (block B S) G m 80 := extend_exact size_eq exactE coh sub hslots p1 test1
  have p3 : Prefix (block B S) G m 120 := extend_exact size_eq exactE coh sub hslots p2 test2
  have p4 : Prefix (block B S) G m 160 := extend_exact size_eq exactE coh sub hslots p3 test3
  have p5 : Prefix (block B S) G m 200 := extend_exact size_eq exactE coh sub hslots p4 test4
  have p6 : Prefix (block B S) G m 240 := extend_exact size_eq exactE coh sub hslots p5 test5
  have p7 : Prefix (block B S) G m 280 := extend_exact size_eq exactE coh sub hslots p6 test6
  have p8 : Prefix (block B S) G m 320 := extend_exact size_eq exactE coh sub hslots p7 test7
  have p9 : Prefix (block B S) G m 360 := extend_exact size_eq exactE coh sub hslots p8 test8
  have p10 : Prefix (block B S) G m 400 := extend_exact size_eq exactE coh sub hslots p9 test9
  have p11 : Prefix (block B S) G m 440 := extend_exact size_eq exactE coh sub hslots p10 test10
  have p12 : Prefix (block B S) G m 480 := extend_exact size_eq exactE coh sub hslots p11 test11
  have p13 : Prefix (block B S) G m 520 := extend_exact size_eq exactE coh sub hslots p12 test12
  have p14 : Prefix (block B S) G m 560 := extend_exact size_eq exactE coh sub hslots p13 test13
  have p15 : Prefix (block B S) G m 600 := extend_exact size_eq exactE coh sub hslots p14 test14
  have p16 : Prefix (block B S) G m 640 := extend_exact size_eq exactE coh sub hslots p15 test15
  have p17 : Prefix (block B S) G m 680 := extend_exact size_eq exactE coh sub hslots p16 test16
  have p18 : Prefix (block B S) G m 720 := extend_exact size_eq exactE coh sub hslots p17 test17
  have p19 : Prefix (block B S) G m 760 := extend_exact size_eq exactE coh sub hslots p18 test18
  have p20 : Prefix (block B S) G m 800 := extend_exact size_eq exactE coh sub hslots p19 test19
  have p21 : Prefix (block B S) G m 840 := extend_exact size_eq exactE coh sub hslots p20 test20
  have p22 : Prefix (block B S) G m 880 := extend_exact size_eq exactE coh sub hslots p21 test21
  have p23 : Prefix (block B S) G m 920 := extend_exact size_eq exactE coh sub hslots p22 test22
  have p24 : Prefix (block B S) G m 960 := extend_exact size_eq exactE coh sub hslots p23 test23
  exact p24
end ShanDenseSearch.Fano2426Cap012.F2426CapQ8
