import FSparse5C0
import FSparse5C1
import FSparse5C2
import FSparse5C3
import FSparse5C4
import FSparse5C5
import FSparse5C6
import FSparse5C7
import FSparse5C8
import FSparse5C9
import FSparse5C10
import FSparse5C11
import FSparse5C12
import FSparse5C13
import FSparse5C14
import FSparse5C15
import FSparse5C16
import FSparse5C17
import FSparse5C18
import FSparse5C19
import FSparse5C20
import FSparse5C21
import FSparse5C22
import FSparse5C23
import FSparse5C24
import FSparse5C25
import FSparse5C26
import FSparse5C27
import FSparse5C28
import FSparse5C29
import FSparse5C30
import FSparse5C31
import FSparse5C32
import FSparse5C33
import FSparse5C34
import FSparse5C35
import FSparse5C36
import FSparse5C37
import FSparse5C38
import FSparse5C39
import FSparse5C40
import FSparse5C41
import FSparse5C42
import FSparse5C43
import FSparse5C44
import FSparse5C45
import FSparse5C46
import FSparse5C47
import FSparse5C48
import FSparse5C49
import FSparse5C50
import FSparse5C51
import FSparse5C52
import FSparse5C53
import FSparse5C54
import FSparse5C55
import FSparse5C56
import FSparse5C57
import FSparse5C58
import FSparse5C59
import FSparse5C60
import FSparse5C61
import FSparse5C62
import FSparse5C63
import FSparse5C64
import FSparse5C65
import FSparse5C66
import FSparse5C67
import FSparse5C68
import FSparse5C69
import FSparse5C70
import FSparse5C71
import FSparse5C72
import FSparse5C73
import FSparse5C74
import FSparse5C75
import FSparse5C76

namespace ShanDenseSearch.Fano2425Compress.FSparse5
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem excluded {H : List Mask} (coh : Coherent 4 H) (hit : Hits B A H)
    (hsub : ShanDenseSearch.Fano2423Orbit.seed ⊆ H) : False := by
  have hh := ShanDenseSearch.Fano2526.h7_physical hit
  have hsub' := ShanDenseSearch.Fano2526.compact_seed_eq.symm ▸ hsub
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
  have p58 : Prefix (block B A) H m 3712 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p57 test57
  have p59 : Prefix (block B A) H m 3776 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p58 test58
  have p60 : Prefix (block B A) H m 3840 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p59 test59
  have p61 : Prefix (block B A) H m 3904 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p60 test60
  have p62 : Prefix (block B A) H m 3968 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p61 test61
  have p63 : Prefix (block B A) H m 4032 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p62 test62
  have p64 : Prefix (block B A) H m 4096 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p63 test63
  have p65 : Prefix (block B A) H m 4160 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p64 test64
  have p66 : Prefix (block B A) H m 4224 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p65 test65
  have p67 : Prefix (block B A) H m 4288 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p66 test66
  have p68 : Prefix (block B A) H m 4352 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p67 test67
  have p69 : Prefix (block B A) H m 4416 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p68 test68
  have p70 : Prefix (block B A) H m 4480 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p69 test69
  have p71 : Prefix (block B A) H m 4544 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p70 test70
  have p72 : Prefix (block B A) H m 4608 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p71 test71
  have p73 : Prefix (block B A) H m 4672 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p72 test72
  have p74 : Prefix (block B A) H m 4736 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p73 test73
  have p75 : Prefix (block B A) H m 4800 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p74 test74
  have p76 : Prefix (block B A) H m 4864 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p75 test75
  have p77 : Prefix (block B A) H m 4928 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p76 test76
  have p78 : Prefix (block B A) H m 4992 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p77 test77
  have p79 : Prefix (block B A) H m 5056 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p78 test78
  have p80 : Prefix (block B A) H m 5120 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p79 test79
  have p81 : Prefix (block B A) H m 5184 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p80 test80
  have p82 : Prefix (block B A) H m 5248 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p81 test81
  have p83 : Prefix (block B A) H m 5312 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p82 test82
  have p84 : Prefix (block B A) H m 5376 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p83 test83
  have p85 : Prefix (block B A) H m 5440 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p84 test84
  have p86 : Prefix (block B A) H m 5504 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p85 test85
  have p87 : Prefix (block B A) H m 5568 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p86 test86
  have p88 : Prefix (block B A) H m 5632 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p87 test87
  have p89 : Prefix (block B A) H m 5696 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p88 test88
  have p90 : Prefix (block B A) H m 5760 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p89 test89
  have p91 : Prefix (block B A) H m 5824 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p90 test90
  have p92 : Prefix (block B A) H m 5888 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p91 test91
  have p93 : Prefix (block B A) H m 5952 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p92 test92
  have p94 : Prefix (block B A) H m 6016 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p93 test93
  have p95 : Prefix (block B A) H m 6080 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p94 test94
  have p96 : Prefix (block B A) H m 6144 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p95 test95
  have p97 : Prefix (block B A) H m 6208 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p96 test96
  have p98 : Prefix (block B A) H m 6272 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p97 test97
  have p99 : Prefix (block B A) H m 6336 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p98 test98
  have p100 : Prefix (block B A) H m 6400 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p99 test99
  have p101 : Prefix (block B A) H m 6464 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p100 test100
  have p102 : Prefix (block B A) H m 6528 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p101 test101
  have p103 : Prefix (block B A) H m 6592 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p102 test102
  have p104 : Prefix (block B A) H m 6656 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p103 test103
  have p105 : Prefix (block B A) H m 6720 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p104 test104
  have p106 : Prefix (block B A) H m 6784 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p105 test105
  have p107 : Prefix (block B A) H m 6848 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p106 test106
  have p108 : Prefix (block B A) H m 6912 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p107 test107
  have p109 : Prefix (block B A) H m 6976 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p108 test108
  have p110 : Prefix (block B A) H m 7040 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p109 test109
  have p111 : Prefix (block B A) H m 7104 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p110 test110
  have p112 : Prefix (block B A) H m 7168 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p111 test111
  have p113 : Prefix (block B A) H m 7232 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p112 test112
  have p114 : Prefix (block B A) H m 7296 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p113 test113
  have p115 : Prefix (block B A) H m 7360 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p114 test114
  have p116 : Prefix (block B A) H m 7424 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p115 test115
  have p117 : Prefix (block B A) H m 7488 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p116 test116
  have p118 : Prefix (block B A) H m 7552 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p117 test117
  have p119 : Prefix (block B A) H m 7616 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p118 test118
  have p120 : Prefix (block B A) H m 7680 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p119 test119
  have p121 : Prefix (block B A) H m 7744 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p120 test120
  have p122 : Prefix (block B A) H m 7808 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p121 test121
  have p123 : Prefix (block B A) H m 7872 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p122 test122
  have p124 : Prefix (block B A) H m 7936 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p123 test123
  have p125 : Prefix (block B A) H m 8000 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p124 test124
  have p126 : Prefix (block B A) H m 8064 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p125 test125
  have p127 : Prefix (block B A) H m 8128 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p126 test126
  have p128 : Prefix (block B A) H m 8192 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p127 test127
  have p129 : Prefix (block B A) H m 8256 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p128 test128
  have p130 : Prefix (block B A) H m 8320 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p129 test129
  have p131 : Prefix (block B A) H m 8384 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p130 test130
  have p132 : Prefix (block B A) H m 8448 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p131 test131
  have p133 : Prefix (block B A) H m 8512 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p132 test132
  have p134 : Prefix (block B A) H m 8576 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p133 test133
  have p135 : Prefix (block B A) H m 8640 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p134 test134
  have p136 : Prefix (block B A) H m 8704 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p135 test135
  have p137 : Prefix (block B A) H m 8768 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p136 test136
  have p138 : Prefix (block B A) H m 8832 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p137 test137
  have p139 : Prefix (block B A) H m 8896 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p138 test138
  have p140 : Prefix (block B A) H m 8960 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p139 test139
  have p141 : Prefix (block B A) H m 9024 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p140 test140
  have p142 : Prefix (block B A) H m 9088 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p141 test141
  have p143 : Prefix (block B A) H m 9152 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p142 test142
  have p144 : Prefix (block B A) H m 9216 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p143 test143
  have p145 : Prefix (block B A) H m 9280 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p144 test144
  have p146 : Prefix (block B A) H m 9344 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p145 test145
  have p147 : Prefix (block B A) H m 9408 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p146 test146
  have p148 : Prefix (block B A) H m 9472 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p147 test147
  have p149 : Prefix (block B A) H m 9536 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p148 test148
  have p150 : Prefix (block B A) H m 9600 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p149 test149
  have p151 : Prefix (block B A) H m 9664 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p150 test150
  have p152 : Prefix (block B A) H m 9728 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p151 test151
  have p153 : Prefix (block B A) H m 9792 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p152 test152
  have p154 : Prefix (block B A) H m 9856 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p153 test153
  have p155 : Prefix (block B A) H m 9920 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p154 test154
  have p156 : Prefix (block B A) H m 9984 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p155 test155
  have p157 : Prefix (block B A) H m 10048 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p156 test156
  have p158 : Prefix (block B A) H m 10112 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p157 test157
  have p159 : Prefix (block B A) H m 10176 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p158 test158
  have p160 : Prefix (block B A) H m 10240 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p159 test159
  have p161 : Prefix (block B A) H m 10304 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p160 test160
  have p162 : Prefix (block B A) H m 10368 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p161 test161
  have p163 : Prefix (block B A) H m 10432 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p162 test162
  have p164 : Prefix (block B A) H m 10496 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p163 test163
  have p165 : Prefix (block B A) H m 10560 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p164 test164
  have p166 : Prefix (block B A) H m 10624 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p165 test165
  have p167 : Prefix (block B A) H m 10688 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p166 test166
  have p168 : Prefix (block B A) H m 10752 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p167 test167
  have p169 : Prefix (block B A) H m 10816 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p168 test168
  have p170 : Prefix (block B A) H m 10880 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p169 test169
  have p171 : Prefix (block B A) H m 10944 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p170 test170
  have p172 : Prefix (block B A) H m 11008 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p171 test171
  have p173 : Prefix (block B A) H m 11072 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p172 test172
  have p174 : Prefix (block B A) H m 11136 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p173 test173
  have p175 : Prefix (block B A) H m 11200 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p174 test174
  have p176 : Prefix (block B A) H m 11264 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p175 test175
  have p177 : Prefix (block B A) H m 11328 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p176 test176
  have p178 : Prefix (block B A) H m 11392 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p177 test177
  have p179 : Prefix (block B A) H m 11456 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p178 test178
  have p180 : Prefix (block B A) H m 11520 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p179 test179
  have p181 : Prefix (block B A) H m 11584 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p180 test180
  have p182 : Prefix (block B A) H m 11648 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p181 test181
  have p183 : Prefix (block B A) H m 11712 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p182 test182
  have p184 : Prefix (block B A) H m 11776 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p183 test183
  have p185 : Prefix (block B A) H m 11840 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p184 test184
  have p186 : Prefix (block B A) H m 11904 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p185 test185
  have p187 : Prefix (block B A) H m 11968 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p186 test186
  have p188 : Prefix (block B A) H m 12032 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p187 test187
  have p189 : Prefix (block B A) H m 12096 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p188 test188
  have p190 : Prefix (block B A) H m 12160 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p189 test189
  have p191 : Prefix (block B A) H m 12224 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p190 test190
  have p192 : Prefix (block B A) H m 12288 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p191 test191
  have p193 : Prefix (block B A) H m 12352 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p192 test192
  have p194 : Prefix (block B A) H m 12416 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p193 test193
  have p195 : Prefix (block B A) H m 12480 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p194 test194
  have p196 : Prefix (block B A) H m 12544 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p195 test195
  have p197 : Prefix (block B A) H m 12608 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p196 test196
  have p198 : Prefix (block B A) H m 12672 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p197 test197
  have p199 : Prefix (block B A) H m 12736 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p198 test198
  have p200 : Prefix (block B A) H m 12800 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p199 test199
  have p201 : Prefix (block B A) H m 12864 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p200 test200
  have p202 : Prefix (block B A) H m 12928 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p201 test201
  have p203 : Prefix (block B A) H m 12992 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p202 test202
  have p204 : Prefix (block B A) H m 13056 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p203 test203
  have p205 : Prefix (block B A) H m 13120 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p204 test204
  have p206 : Prefix (block B A) H m 13184 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p205 test205
  have p207 : Prefix (block B A) H m 13248 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p206 test206
  have p208 : Prefix (block B A) H m 13312 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p207 test207
  have p209 : Prefix (block B A) H m 13376 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p208 test208
  have p210 : Prefix (block B A) H m 13440 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p209 test209
  have p211 : Prefix (block B A) H m 13504 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p210 test210
  have p212 : Prefix (block B A) H m 13568 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p211 test211
  have p213 : Prefix (block B A) H m 13632 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p212 test212
  have p214 : Prefix (block B A) H m 13696 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p213 test213
  have p215 : Prefix (block B A) H m 13760 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p214 test214
  have p216 : Prefix (block B A) H m 13824 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p215 test215
  have p217 : Prefix (block B A) H m 13888 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p216 test216
  have p218 : Prefix (block B A) H m 13952 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p217 test217
  have p219 : Prefix (block B A) H m 14016 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p218 test218
  have p220 : Prefix (block B A) H m 14080 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p219 test219
  have p221 : Prefix (block B A) H m 14144 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p220 test220
  have p222 : Prefix (block B A) H m 14208 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p221 test221
  have p223 : Prefix (block B A) H m 14272 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p222 test222
  have p224 : Prefix (block B A) H m 14336 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p223 test223
  have p225 : Prefix (block B A) H m 14400 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p224 test224
  have p226 : Prefix (block B A) H m 14464 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p225 test225
  have p227 : Prefix (block B A) H m 14528 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p226 test226
  have p228 : Prefix (block B A) H m 14592 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p227 test227
  have p229 : Prefix (block B A) H m 14656 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p228 test228
  have p230 : Prefix (block B A) H m 14720 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p229 test229
  have p231 : Prefix (block B A) H m 14784 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p230 test230
  have p232 : Prefix (block B A) H m 14848 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p231 test231
  have p233 : Prefix (block B A) H m 14912 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p232 test232
  have p234 : Prefix (block B A) H m 14976 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p233 test233
  have p235 : Prefix (block B A) H m 15040 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p234 test234
  have p236 : Prefix (block B A) H m 15104 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p235 test235
  have p237 : Prefix (block B A) H m 15168 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p236 test236
  have p238 : Prefix (block B A) H m 15232 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p237 test237
  have p239 : Prefix (block B A) H m 15296 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p238 test238
  have p240 : Prefix (block B A) H m 15360 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p239 test239
  have p241 : Prefix (block B A) H m 15424 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p240 test240
  have p242 : Prefix (block B A) H m 15488 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p241 test241
  have p243 : Prefix (block B A) H m 15552 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p242 test242
  have p244 : Prefix (block B A) H m 15616 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p243 test243
  have p245 : Prefix (block B A) H m 15680 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p244 test244
  have p246 : Prefix (block B A) H m 15744 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p245 test245
  have p247 : Prefix (block B A) H m 15808 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p246 test246
  have p248 : Prefix (block B A) H m 15872 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p247 test247
  have p249 : Prefix (block B A) H m 15936 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p248 test248
  have p250 : Prefix (block B A) H m 16000 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p249 test249
  have p251 : Prefix (block B A) H m 16064 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p250 test250
  have p252 : Prefix (block B A) H m 16128 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p251 test251
  have p253 : Prefix (block B A) H m 16192 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p252 test252
  have p254 : Prefix (block B A) H m 16256 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p253 test253
  have p255 : Prefix (block B A) H m 16320 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p254 test254
  have p256 : Prefix (block B A) H m 16384 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p255 test255
  have p257 : Prefix (block B A) H m 16448 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p256 test256
  have p258 : Prefix (block B A) H m 16512 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p257 test257
  have p259 : Prefix (block B A) H m 16576 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p258 test258
  have p260 : Prefix (block B A) H m 16640 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p259 test259
  have p261 : Prefix (block B A) H m 16704 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p260 test260
  have p262 : Prefix (block B A) H m 16768 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p261 test261
  have p263 : Prefix (block B A) H m 16832 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p262 test262
  have p264 : Prefix (block B A) H m 16896 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p263 test263
  have p265 : Prefix (block B A) H m 16960 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p264 test264
  have p266 : Prefix (block B A) H m 17024 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p265 test265
  have p267 : Prefix (block B A) H m 17088 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p266 test266
  have p268 : Prefix (block B A) H m 17152 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p267 test267
  have p269 : Prefix (block B A) H m 17216 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p268 test268
  have p270 : Prefix (block B A) H m 17280 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p269 test269
  have p271 : Prefix (block B A) H m 17344 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p270 test270
  have p272 : Prefix (block B A) H m 17408 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p271 test271
  have p273 : Prefix (block B A) H m 17472 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p272 test272
  have p274 : Prefix (block B A) H m 17536 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p273 test273
  have p275 : Prefix (block B A) H m 17600 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p274 test274
  have p276 : Prefix (block B A) H m 17664 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p275 test275
  have p277 : Prefix (block B A) H m 17728 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p276 test276
  have p278 : Prefix (block B A) H m 17792 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p277 test277
  have p279 : Prefix (block B A) H m 17856 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p278 test278
  have p280 : Prefix (block B A) H m 17920 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p279 test279
  have p281 : Prefix (block B A) H m 17984 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p280 test280
  have p282 : Prefix (block B A) H m 18048 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p281 test281
  have p283 : Prefix (block B A) H m 18112 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p282 test282
  have p284 : Prefix (block B A) H m 18176 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p283 test283
  have p285 : Prefix (block B A) H m 18240 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p284 test284
  have p286 : Prefix (block B A) H m 18304 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p285 test285
  have p287 : Prefix (block B A) H m 18368 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p286 test286
  have p288 : Prefix (block B A) H m 18432 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p287 test287
  have p289 : Prefix (block B A) H m 18496 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p288 test288
  have p290 : Prefix (block B A) H m 18560 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p289 test289
  have p291 : Prefix (block B A) H m 18624 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p290 test290
  have p292 : Prefix (block B A) H m 18688 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p291 test291
  have p293 : Prefix (block B A) H m 18752 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p292 test292
  have p294 : Prefix (block B A) H m 18816 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p293 test293
  have p295 : Prefix (block B A) H m 18880 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p294 test294
  have p296 : Prefix (block B A) H m 18944 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p295 test295
  have p297 : Prefix (block B A) H m 19008 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p296 test296
  have p298 : Prefix (block B A) H m 19072 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p297 test297
  have p299 : Prefix (block B A) H m 19136 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p298 test298
  have p300 : Prefix (block B A) H m 19200 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p299 test299
  have p301 : Prefix (block B A) H m 19264 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p300 test300
  have p302 : Prefix (block B A) H m 19328 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p301 test301
  have p303 : Prefix (block B A) H m 19392 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p302 test302
  have p304 : Prefix (block B A) H m 19456 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p303 test303
  have p305 : Prefix (block B A) H m 19520 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p304 test304
  have p306 : Prefix (block B A) H m 19584 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=64) checkedE coh hsub' hh p305 test305
  have p307 : Prefix (block B A) H m 19592 :=
    ShanDenseSearch.Fano2425Compress.CapFast.extend (len:=8) checkedE coh hsub' hh p306 test306
  exact noFull_of_zero (p307 19591 (by decide)) (by decide +kernel)
#print axioms excluded

end ShanDenseSearch.Fano2425Compress.FSparse5
