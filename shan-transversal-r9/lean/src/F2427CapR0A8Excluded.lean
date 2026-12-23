import F2427CapR0A8C0
import F2427CapR0A8C1
import F2427CapR0A8C2
import F2427CapR0A8C3
import F2427CapR0A8C4
import F2427CapR0A8C5
import F2427CapR0A8C6
import F2427CapR0A8C7
import F2427CapR0A8C8
import F2427CapR0A8C9
import F2427CapR0A8C10
import F2427CapR0A8C11
import F2427CapR0A8C12
import F2427CapR0A8C13
import F2427CapR0A8C14

namespace ShanDenseSearch.Fano2427Census.F2427CapR0A8
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem excluded {H : List Mask} (coh : Coherent 4 H) (hit : Hits B A H)
    (hsub : ShanDenseSearch.Fano2423Orbit.seed ⊆ H) : False := by
  have hh := ShanDenseSearch.Fano2427Census.h7_physical hit
  have hsub' := ShanDenseSearch.Fano2427Census.seed_eq.symm ▸ hsub
  have p0 : Prefix (block B A) H m 0 := by intro k hk; omega
  have p1 : Prefix (block B A) H m 64 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p0 test0
  have p2 : Prefix (block B A) H m 128 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p1 test1
  have p3 : Prefix (block B A) H m 192 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p2 test2
  have p4 : Prefix (block B A) H m 256 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p3 test3
  have p5 : Prefix (block B A) H m 320 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p4 test4
  have p6 : Prefix (block B A) H m 384 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p5 test5
  have p7 : Prefix (block B A) H m 448 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p6 test6
  have p8 : Prefix (block B A) H m 512 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p7 test7
  have p9 : Prefix (block B A) H m 576 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p8 test8
  have p10 : Prefix (block B A) H m 640 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p9 test9
  have p11 : Prefix (block B A) H m 704 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p10 test10
  have p12 : Prefix (block B A) H m 768 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p11 test11
  have p13 : Prefix (block B A) H m 832 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p12 test12
  have p14 : Prefix (block B A) H m 896 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p13 test13
  have p15 : Prefix (block B A) H m 960 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p14 test14
  have p16 : Prefix (block B A) H m 1024 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p15 test15
  have p17 : Prefix (block B A) H m 1088 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p16 test16
  have p18 : Prefix (block B A) H m 1152 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p17 test17
  have p19 : Prefix (block B A) H m 1216 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p18 test18
  have p20 : Prefix (block B A) H m 1280 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p19 test19
  have p21 : Prefix (block B A) H m 1344 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p20 test20
  have p22 : Prefix (block B A) H m 1408 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p21 test21
  have p23 : Prefix (block B A) H m 1472 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p22 test22
  have p24 : Prefix (block B A) H m 1536 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p23 test23
  have p25 : Prefix (block B A) H m 1600 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p24 test24
  have p26 : Prefix (block B A) H m 1664 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p25 test25
  have p27 : Prefix (block B A) H m 1728 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p26 test26
  have p28 : Prefix (block B A) H m 1792 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p27 test27
  have p29 : Prefix (block B A) H m 1856 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p28 test28
  have p30 : Prefix (block B A) H m 1920 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p29 test29
  have p31 : Prefix (block B A) H m 1984 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p30 test30
  have p32 : Prefix (block B A) H m 2048 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p31 test31
  have p33 : Prefix (block B A) H m 2112 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p32 test32
  have p34 : Prefix (block B A) H m 2176 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p33 test33
  have p35 : Prefix (block B A) H m 2240 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p34 test34
  have p36 : Prefix (block B A) H m 2304 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p35 test35
  have p37 : Prefix (block B A) H m 2368 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p36 test36
  have p38 : Prefix (block B A) H m 2432 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p37 test37
  have p39 : Prefix (block B A) H m 2496 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p38 test38
  have p40 : Prefix (block B A) H m 2560 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p39 test39
  have p41 : Prefix (block B A) H m 2624 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p40 test40
  have p42 : Prefix (block B A) H m 2688 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p41 test41
  have p43 : Prefix (block B A) H m 2752 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p42 test42
  have p44 : Prefix (block B A) H m 2816 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p43 test43
  have p45 : Prefix (block B A) H m 2880 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p44 test44
  have p46 : Prefix (block B A) H m 2944 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p45 test45
  have p47 : Prefix (block B A) H m 3008 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p46 test46
  have p48 : Prefix (block B A) H m 3072 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p47 test47
  have p49 : Prefix (block B A) H m 3136 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p48 test48
  have p50 : Prefix (block B A) H m 3200 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p49 test49
  have p51 : Prefix (block B A) H m 3264 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p50 test50
  have p52 : Prefix (block B A) H m 3328 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p51 test51
  have p53 : Prefix (block B A) H m 3392 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p52 test52
  have p54 : Prefix (block B A) H m 3456 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p53 test53
  have p55 : Prefix (block B A) H m 3520 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p54 test54
  have p56 : Prefix (block B A) H m 3584 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p55 test55
  have p57 : Prefix (block B A) H m 3648 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p56 test56
  have p58 : Prefix (block B A) H m 3675 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=27) checkedE coh hsub' hh p57 test57
  exact noFull_of_zero (p58 3674 (by decide)) (by decide +kernel)
#print axioms excluded

end ShanDenseSearch.Fano2427Census.F2427CapR0A8
