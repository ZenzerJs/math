import FSparse2C0
import FSparse2C1
import FSparse2C2
import FSparse2C3
import FSparse2C4
import FSparse2C5
import FSparse2C6
import FSparse2C7
import FSparse2C8
import FSparse2C9
import FSparse2C10
import FSparse2C11
import FSparse2C12
import FSparse2C13
import FSparse2C14
import FSparse2C15
import FSparse2C16
import FSparse2C17
import FSparse2C18
import FSparse2C19
import FSparse2C20
import FSparse2C21
import FSparse2C22
import FSparse2C23
import FSparse2C24
import FSparse2C25
import FSparse2C26
import FSparse2C27
import FSparse2C28
import FSparse2C29
import FSparse2C30
import FSparse2C31
import FSparse2C32
import FSparse2C33
import FSparse2C34
import FSparse2C35
import FSparse2C36
import FSparse2C37
import FSparse2C38
import FSparse2C39
import FSparse2C40
import FSparse2C41
import FSparse2C42
import FSparse2C43
import FSparse2C44
import FSparse2C45
import FSparse2C46
import FSparse2C47
import FSparse2C48

namespace ShanDenseSearch.Fano2425Compress.FSparse2
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem excluded {H : List Mask} (coh : Coherent 4 H) (hit : Hits B A H)
    (hsub : ShanDenseSearch.Fano2423Orbit.seed ⊆ H) : False := by
  have hh := ShanDenseSearch.Fano2526.h7_physical hit
  have hsub' := ShanDenseSearch.Fano2526.compact_seed_eq.symm ▸ hsub
  have p0 : Prefix (block B A) H m 0 := by intro k hk; omega
  have p1 : Prefix (block B A) H m 64 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p0 test0
  have p2 : Prefix (block B A) H m 128 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p1 test1
  have p3 : Prefix (block B A) H m 192 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p2 test2
  have p4 : Prefix (block B A) H m 256 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p3 test3
  have p5 : Prefix (block B A) H m 320 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p4 test4
  have p6 : Prefix (block B A) H m 384 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p5 test5
  have p7 : Prefix (block B A) H m 448 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p6 test6
  have p8 : Prefix (block B A) H m 512 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p7 test7
  have p9 : Prefix (block B A) H m 576 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p8 test8
  have p10 : Prefix (block B A) H m 640 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p9 test9
  have p11 : Prefix (block B A) H m 704 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p10 test10
  have p12 : Prefix (block B A) H m 768 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p11 test11
  have p13 : Prefix (block B A) H m 832 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p12 test12
  have p14 : Prefix (block B A) H m 896 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p13 test13
  have p15 : Prefix (block B A) H m 960 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p14 test14
  have p16 : Prefix (block B A) H m 1024 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p15 test15
  have p17 : Prefix (block B A) H m 1088 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p16 test16
  have p18 : Prefix (block B A) H m 1152 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p17 test17
  have p19 : Prefix (block B A) H m 1216 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p18 test18
  have p20 : Prefix (block B A) H m 1280 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p19 test19
  have p21 : Prefix (block B A) H m 1344 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p20 test20
  have p22 : Prefix (block B A) H m 1408 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p21 test21
  have p23 : Prefix (block B A) H m 1472 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p22 test22
  have p24 : Prefix (block B A) H m 1536 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p23 test23
  have p25 : Prefix (block B A) H m 1600 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p24 test24
  have p26 : Prefix (block B A) H m 1664 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p25 test25
  have p27 : Prefix (block B A) H m 1728 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p26 test26
  have p28 : Prefix (block B A) H m 1792 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p27 test27
  have p29 : Prefix (block B A) H m 1856 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p28 test28
  have p30 : Prefix (block B A) H m 1920 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p29 test29
  have p31 : Prefix (block B A) H m 1984 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p30 test30
  have p32 : Prefix (block B A) H m 2048 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p31 test31
  have p33 : Prefix (block B A) H m 2112 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p32 test32
  have p34 : Prefix (block B A) H m 2176 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p33 test33
  have p35 : Prefix (block B A) H m 2240 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p34 test34
  have p36 : Prefix (block B A) H m 2304 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p35 test35
  have p37 : Prefix (block B A) H m 2368 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p36 test36
  have p38 : Prefix (block B A) H m 2432 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p37 test37
  have p39 : Prefix (block B A) H m 2496 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p38 test38
  have p40 : Prefix (block B A) H m 2560 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p39 test39
  have p41 : Prefix (block B A) H m 2624 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p40 test40
  have p42 : Prefix (block B A) H m 2688 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p41 test41
  have p43 : Prefix (block B A) H m 2752 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p42 test42
  have p44 : Prefix (block B A) H m 2816 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p43 test43
  have p45 : Prefix (block B A) H m 2880 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p44 test44
  have p46 : Prefix (block B A) H m 2944 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p45 test45
  have p47 : Prefix (block B A) H m 3008 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p46 test46
  have p48 : Prefix (block B A) H m 3072 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p47 test47
  have p49 : Prefix (block B A) H m 3136 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p48 test48
  have p50 : Prefix (block B A) H m 3200 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p49 test49
  have p51 : Prefix (block B A) H m 3264 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p50 test50
  have p52 : Prefix (block B A) H m 3328 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p51 test51
  have p53 : Prefix (block B A) H m 3392 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p52 test52
  have p54 : Prefix (block B A) H m 3456 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p53 test53
  have p55 : Prefix (block B A) H m 3520 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p54 test54
  have p56 : Prefix (block B A) H m 3584 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p55 test55
  have p57 : Prefix (block B A) H m 3648 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p56 test56
  have p58 : Prefix (block B A) H m 3712 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p57 test57
  have p59 : Prefix (block B A) H m 3776 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p58 test58
  have p60 : Prefix (block B A) H m 3840 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p59 test59
  have p61 : Prefix (block B A) H m 3904 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p60 test60
  have p62 : Prefix (block B A) H m 3968 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p61 test61
  have p63 : Prefix (block B A) H m 4032 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p62 test62
  have p64 : Prefix (block B A) H m 4096 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p63 test63
  have p65 : Prefix (block B A) H m 4160 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p64 test64
  have p66 : Prefix (block B A) H m 4224 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p65 test65
  have p67 : Prefix (block B A) H m 4288 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p66 test66
  have p68 : Prefix (block B A) H m 4352 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p67 test67
  have p69 : Prefix (block B A) H m 4416 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p68 test68
  have p70 : Prefix (block B A) H m 4480 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p69 test69
  have p71 : Prefix (block B A) H m 4544 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p70 test70
  have p72 : Prefix (block B A) H m 4608 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p71 test71
  have p73 : Prefix (block B A) H m 4672 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p72 test72
  have p74 : Prefix (block B A) H m 4736 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p73 test73
  have p75 : Prefix (block B A) H m 4800 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p74 test74
  have p76 : Prefix (block B A) H m 4864 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p75 test75
  have p77 : Prefix (block B A) H m 4928 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p76 test76
  have p78 : Prefix (block B A) H m 4992 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p77 test77
  have p79 : Prefix (block B A) H m 5056 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p78 test78
  have p80 : Prefix (block B A) H m 5120 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p79 test79
  have p81 : Prefix (block B A) H m 5184 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p80 test80
  have p82 : Prefix (block B A) H m 5248 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p81 test81
  have p83 : Prefix (block B A) H m 5312 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p82 test82
  have p84 : Prefix (block B A) H m 5376 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p83 test83
  have p85 : Prefix (block B A) H m 5440 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p84 test84
  have p86 : Prefix (block B A) H m 5504 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p85 test85
  have p87 : Prefix (block B A) H m 5568 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p86 test86
  have p88 : Prefix (block B A) H m 5632 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p87 test87
  have p89 : Prefix (block B A) H m 5696 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p88 test88
  have p90 : Prefix (block B A) H m 5760 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p89 test89
  have p91 : Prefix (block B A) H m 5824 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p90 test90
  have p92 : Prefix (block B A) H m 5888 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p91 test91
  have p93 : Prefix (block B A) H m 5952 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p92 test92
  have p94 : Prefix (block B A) H m 6016 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p93 test93
  have p95 : Prefix (block B A) H m 6080 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p94 test94
  have p96 : Prefix (block B A) H m 6144 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p95 test95
  have p97 : Prefix (block B A) H m 6208 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p96 test96
  have p98 : Prefix (block B A) H m 6272 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p97 test97
  have p99 : Prefix (block B A) H m 6336 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p98 test98
  have p100 : Prefix (block B A) H m 6400 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p99 test99
  have p101 : Prefix (block B A) H m 6464 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p100 test100
  have p102 : Prefix (block B A) H m 6528 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p101 test101
  have p103 : Prefix (block B A) H m 6592 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p102 test102
  have p104 : Prefix (block B A) H m 6656 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p103 test103
  have p105 : Prefix (block B A) H m 6720 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p104 test104
  have p106 : Prefix (block B A) H m 6784 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p105 test105
  have p107 : Prefix (block B A) H m 6848 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p106 test106
  have p108 : Prefix (block B A) H m 6912 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p107 test107
  have p109 : Prefix (block B A) H m 6976 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p108 test108
  have p110 : Prefix (block B A) H m 7040 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p109 test109
  have p111 : Prefix (block B A) H m 7104 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p110 test110
  have p112 : Prefix (block B A) H m 7168 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p111 test111
  have p113 : Prefix (block B A) H m 7232 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p112 test112
  have p114 : Prefix (block B A) H m 7296 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p113 test113
  have p115 : Prefix (block B A) H m 7360 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p114 test114
  have p116 : Prefix (block B A) H m 7424 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p115 test115
  have p117 : Prefix (block B A) H m 7488 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p116 test116
  have p118 : Prefix (block B A) H m 7552 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p117 test117
  have p119 : Prefix (block B A) H m 7616 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p118 test118
  have p120 : Prefix (block B A) H m 7680 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p119 test119
  have p121 : Prefix (block B A) H m 7744 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p120 test120
  have p122 : Prefix (block B A) H m 7808 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p121 test121
  have p123 : Prefix (block B A) H m 7872 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p122 test122
  have p124 : Prefix (block B A) H m 7936 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p123 test123
  have p125 : Prefix (block B A) H m 8000 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p124 test124
  have p126 : Prefix (block B A) H m 8064 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p125 test125
  have p127 : Prefix (block B A) H m 8128 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p126 test126
  have p128 : Prefix (block B A) H m 8192 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p127 test127
  have p129 : Prefix (block B A) H m 8256 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p128 test128
  have p130 : Prefix (block B A) H m 8320 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p129 test129
  have p131 : Prefix (block B A) H m 8384 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p130 test130
  have p132 : Prefix (block B A) H m 8448 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p131 test131
  have p133 : Prefix (block B A) H m 8512 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p132 test132
  have p134 : Prefix (block B A) H m 8576 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p133 test133
  have p135 : Prefix (block B A) H m 8640 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p134 test134
  have p136 : Prefix (block B A) H m 8704 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p135 test135
  have p137 : Prefix (block B A) H m 8768 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p136 test136
  have p138 : Prefix (block B A) H m 8832 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p137 test137
  have p139 : Prefix (block B A) H m 8896 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p138 test138
  have p140 : Prefix (block B A) H m 8960 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p139 test139
  have p141 : Prefix (block B A) H m 9024 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p140 test140
  have p142 : Prefix (block B A) H m 9088 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p141 test141
  have p143 : Prefix (block B A) H m 9152 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p142 test142
  have p144 : Prefix (block B A) H m 9216 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p143 test143
  have p145 : Prefix (block B A) H m 9280 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p144 test144
  have p146 : Prefix (block B A) H m 9344 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p145 test145
  have p147 : Prefix (block B A) H m 9408 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p146 test146
  have p148 : Prefix (block B A) H m 9472 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p147 test147
  have p149 : Prefix (block B A) H m 9536 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p148 test148
  have p150 : Prefix (block B A) H m 9600 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p149 test149
  have p151 : Prefix (block B A) H m 9664 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p150 test150
  have p152 : Prefix (block B A) H m 9728 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p151 test151
  have p153 : Prefix (block B A) H m 9792 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p152 test152
  have p154 : Prefix (block B A) H m 9856 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p153 test153
  have p155 : Prefix (block B A) H m 9920 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p154 test154
  have p156 : Prefix (block B A) H m 9984 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p155 test155
  have p157 : Prefix (block B A) H m 10048 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p156 test156
  have p158 : Prefix (block B A) H m 10112 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p157 test157
  have p159 : Prefix (block B A) H m 10176 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p158 test158
  have p160 : Prefix (block B A) H m 10240 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p159 test159
  have p161 : Prefix (block B A) H m 10304 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p160 test160
  have p162 : Prefix (block B A) H m 10368 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p161 test161
  have p163 : Prefix (block B A) H m 10432 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p162 test162
  have p164 : Prefix (block B A) H m 10496 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p163 test163
  have p165 : Prefix (block B A) H m 10560 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p164 test164
  have p166 : Prefix (block B A) H m 10624 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p165 test165
  have p167 : Prefix (block B A) H m 10688 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p166 test166
  have p168 : Prefix (block B A) H m 10752 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p167 test167
  have p169 : Prefix (block B A) H m 10816 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p168 test168
  have p170 : Prefix (block B A) H m 10880 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p169 test169
  have p171 : Prefix (block B A) H m 10944 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p170 test170
  have p172 : Prefix (block B A) H m 11008 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p171 test171
  have p173 : Prefix (block B A) H m 11072 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p172 test172
  have p174 : Prefix (block B A) H m 11136 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p173 test173
  have p175 : Prefix (block B A) H m 11200 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p174 test174
  have p176 : Prefix (block B A) H m 11264 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p175 test175
  have p177 : Prefix (block B A) H m 11328 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p176 test176
  have p178 : Prefix (block B A) H m 11392 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p177 test177
  have p179 : Prefix (block B A) H m 11456 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p178 test178
  have p180 : Prefix (block B A) H m 11520 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p179 test179
  have p181 : Prefix (block B A) H m 11584 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p180 test180
  have p182 : Prefix (block B A) H m 11648 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p181 test181
  have p183 : Prefix (block B A) H m 11712 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p182 test182
  have p184 : Prefix (block B A) H m 11776 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p183 test183
  have p185 : Prefix (block B A) H m 11840 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p184 test184
  have p186 : Prefix (block B A) H m 11904 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p185 test185
  have p187 : Prefix (block B A) H m 11968 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p186 test186
  have p188 : Prefix (block B A) H m 12032 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p187 test187
  have p189 : Prefix (block B A) H m 12096 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p188 test188
  have p190 : Prefix (block B A) H m 12160 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p189 test189
  have p191 : Prefix (block B A) H m 12224 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p190 test190
  have p192 : Prefix (block B A) H m 12288 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh hsub' hh p191 test191
  have p193 : Prefix (block B A) H m 12345 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=57) checkedE coh hsub' hh p192 test192
  exact noFull_of_zero (p193 12344 (by decide)) (by decide +kernel)
#print axioms excluded

end ShanDenseSearch.Fano2425Compress.FSparse2
