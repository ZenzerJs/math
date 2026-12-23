import F2427Strong1C0
import F2427Strong1C1
import F2427Strong1C2
import F2427Strong1C3
import F2427Strong1C4
import F2427Strong1C5
import F2427Strong1C6
import F2427Strong1C7
import F2427Strong1C8
import F2427Strong1C9
import F2427Strong1C10
import F2427Strong1C11
import F2427Strong1C12
import F2427Strong1C13
import F2427Strong1C14
import F2427Strong1C15
import F2427Strong1C16
import F2427Strong1C17
import F2427Strong1C18
import F2427Strong1C19
import F2427Strong1C20
import F2427Strong1C21
import F2427Strong1C22
import F2427Strong1C23
import F2427Strong1C24
import F2427Strong1C25
import F2427Strong1C26
import F2427Strong1C27
import F2427Strong1C28
import F2427Strong1C29
import F2427Strong1C30
import F2427Strong1C31
import F2427Strong1C32
import F2427Strong1C33
import F2427Strong1C34
import F2427Strong1C35
import F2427Strong1C36
import F2427Strong1C37
import F2427Strong1C38
import F2427Strong1C39
import F2427Strong1C40
import F2427Strong1C41
import F2427Strong1C42

namespace ShanDenseSearch.Fano2427Strong17.F2427Strong1
open Fano2424.DAG Fano2424.Fast Fano13 Fano2427Design
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem excluded : Fano12.DomainExcluded B S := by
  intro H coh oldSeed hits
  have hseed : Fano2424.seed ⊆ H := Fano2427Census.seed_eq.symm ▸ oldSeed
  have allChoices := Fano2427Census.h7_physical hits
  have p0 : Prefix (block B S) H m 0 := by intro j hj; omega
  have p1 : Prefix (block B S) H m 64 := extend17 size17 exactE coh hseed allChoices p0 test0
  have p2 : Prefix (block B S) H m 128 := extend17 size17 exactE coh hseed allChoices p1 test1
  have p3 : Prefix (block B S) H m 192 := extend17 size17 exactE coh hseed allChoices p2 test2
  have p4 : Prefix (block B S) H m 256 := extend17 size17 exactE coh hseed allChoices p3 test3
  have p5 : Prefix (block B S) H m 320 := extend17 size17 exactE coh hseed allChoices p4 test4
  have p6 : Prefix (block B S) H m 384 := extend17 size17 exactE coh hseed allChoices p5 test5
  have p7 : Prefix (block B S) H m 448 := extend17 size17 exactE coh hseed allChoices p6 test6
  have p8 : Prefix (block B S) H m 512 := extend17 size17 exactE coh hseed allChoices p7 test7
  have p9 : Prefix (block B S) H m 576 := extend17 size17 exactE coh hseed allChoices p8 test8
  have p10 : Prefix (block B S) H m 640 := extend17 size17 exactE coh hseed allChoices p9 test9
  have p11 : Prefix (block B S) H m 704 := extend17 size17 exactE coh hseed allChoices p10 test10
  have p12 : Prefix (block B S) H m 768 := extend17 size17 exactE coh hseed allChoices p11 test11
  have p13 : Prefix (block B S) H m 832 := extend17 size17 exactE coh hseed allChoices p12 test12
  have p14 : Prefix (block B S) H m 896 := extend17 size17 exactE coh hseed allChoices p13 test13
  have p15 : Prefix (block B S) H m 960 := extend17 size17 exactE coh hseed allChoices p14 test14
  have p16 : Prefix (block B S) H m 1024 := extend17 size17 exactE coh hseed allChoices p15 test15
  have p17 : Prefix (block B S) H m 1088 := extend17 size17 exactE coh hseed allChoices p16 test16
  have p18 : Prefix (block B S) H m 1152 := extend17 size17 exactE coh hseed allChoices p17 test17
  have p19 : Prefix (block B S) H m 1216 := extend17 size17 exactE coh hseed allChoices p18 test18
  have p20 : Prefix (block B S) H m 1280 := extend17 size17 exactE coh hseed allChoices p19 test19
  have p21 : Prefix (block B S) H m 1344 := extend17 size17 exactE coh hseed allChoices p20 test20
  have p22 : Prefix (block B S) H m 1408 := extend17 size17 exactE coh hseed allChoices p21 test21
  have p23 : Prefix (block B S) H m 1472 := extend17 size17 exactE coh hseed allChoices p22 test22
  have p24 : Prefix (block B S) H m 1536 := extend17 size17 exactE coh hseed allChoices p23 test23
  have p25 : Prefix (block B S) H m 1600 := extend17 size17 exactE coh hseed allChoices p24 test24
  have p26 : Prefix (block B S) H m 1664 := extend17 size17 exactE coh hseed allChoices p25 test25
  have p27 : Prefix (block B S) H m 1728 := extend17 size17 exactE coh hseed allChoices p26 test26
  have p28 : Prefix (block B S) H m 1792 := extend17 size17 exactE coh hseed allChoices p27 test27
  have p29 : Prefix (block B S) H m 1856 := extend17 size17 exactE coh hseed allChoices p28 test28
  have p30 : Prefix (block B S) H m 1920 := extend17 size17 exactE coh hseed allChoices p29 test29
  have p31 : Prefix (block B S) H m 1984 := extend17 size17 exactE coh hseed allChoices p30 test30
  have p32 : Prefix (block B S) H m 2048 := extend17 size17 exactE coh hseed allChoices p31 test31
  have p33 : Prefix (block B S) H m 2112 := extend17 size17 exactE coh hseed allChoices p32 test32
  have p34 : Prefix (block B S) H m 2176 := extend17 size17 exactE coh hseed allChoices p33 test33
  have p35 : Prefix (block B S) H m 2240 := extend17 size17 exactE coh hseed allChoices p34 test34
  have p36 : Prefix (block B S) H m 2304 := extend17 size17 exactE coh hseed allChoices p35 test35
  have p37 : Prefix (block B S) H m 2368 := extend17 size17 exactE coh hseed allChoices p36 test36
  have p38 : Prefix (block B S) H m 2432 := extend17 size17 exactE coh hseed allChoices p37 test37
  have p39 : Prefix (block B S) H m 2496 := extend17 size17 exactE coh hseed allChoices p38 test38
  have p40 : Prefix (block B S) H m 2560 := extend17 size17 exactE coh hseed allChoices p39 test39
  have p41 : Prefix (block B S) H m 2624 := extend17 size17 exactE coh hseed allChoices p40 test40
  have p42 : Prefix (block B S) H m 2688 := extend17 size17 exactE coh hseed allChoices p41 test41
  have p43 : Prefix (block B S) H m 2752 := extend17 size17 exactE coh hseed allChoices p42 test42
  have p44 : Prefix (block B S) H m 2816 := extend17 size17 exactE coh hseed allChoices p43 test43
  have p45 : Prefix (block B S) H m 2880 := extend17 size17 exactE coh hseed allChoices p44 test44
  have p46 : Prefix (block B S) H m 2944 := extend17 size17 exactE coh hseed allChoices p45 test45
  have p47 : Prefix (block B S) H m 3008 := extend17 size17 exactE coh hseed allChoices p46 test46
  have p48 : Prefix (block B S) H m 3072 := extend17 size17 exactE coh hseed allChoices p47 test47
  have p49 : Prefix (block B S) H m 3136 := extend17 size17 exactE coh hseed allChoices p48 test48
  have p50 : Prefix (block B S) H m 3200 := extend17 size17 exactE coh hseed allChoices p49 test49
  have p51 : Prefix (block B S) H m 3264 := extend17 size17 exactE coh hseed allChoices p50 test50
  have p52 : Prefix (block B S) H m 3328 := extend17 size17 exactE coh hseed allChoices p51 test51
  have p53 : Prefix (block B S) H m 3392 := extend17 size17 exactE coh hseed allChoices p52 test52
  have p54 : Prefix (block B S) H m 3456 := extend17 size17 exactE coh hseed allChoices p53 test53
  have p55 : Prefix (block B S) H m 3520 := extend17 size17 exactE coh hseed allChoices p54 test54
  have p56 : Prefix (block B S) H m 3584 := extend17 size17 exactE coh hseed allChoices p55 test55
  have p57 : Prefix (block B S) H m 3648 := extend17 size17 exactE coh hseed allChoices p56 test56
  have p58 : Prefix (block B S) H m 3712 := extend17 size17 exactE coh hseed allChoices p57 test57
  have p59 : Prefix (block B S) H m 3776 := extend17 size17 exactE coh hseed allChoices p58 test58
  have p60 : Prefix (block B S) H m 3840 := extend17 size17 exactE coh hseed allChoices p59 test59
  have p61 : Prefix (block B S) H m 3904 := extend17 size17 exactE coh hseed allChoices p60 test60
  have p62 : Prefix (block B S) H m 3968 := extend17 size17 exactE coh hseed allChoices p61 test61
  have p63 : Prefix (block B S) H m 4032 := extend17 size17 exactE coh hseed allChoices p62 test62
  have p64 : Prefix (block B S) H m 4096 := extend17 size17 exactE coh hseed allChoices p63 test63
  have p65 : Prefix (block B S) H m 4160 := extend17 size17 exactE coh hseed allChoices p64 test64
  have p66 : Prefix (block B S) H m 4224 := extend17 size17 exactE coh hseed allChoices p65 test65
  have p67 : Prefix (block B S) H m 4288 := extend17 size17 exactE coh hseed allChoices p66 test66
  have p68 : Prefix (block B S) H m 4352 := extend17 size17 exactE coh hseed allChoices p67 test67
  have p69 : Prefix (block B S) H m 4416 := extend17 size17 exactE coh hseed allChoices p68 test68
  have p70 : Prefix (block B S) H m 4480 := extend17 size17 exactE coh hseed allChoices p69 test69
  have p71 : Prefix (block B S) H m 4544 := extend17 size17 exactE coh hseed allChoices p70 test70
  have p72 : Prefix (block B S) H m 4608 := extend17 size17 exactE coh hseed allChoices p71 test71
  have p73 : Prefix (block B S) H m 4672 := extend17 size17 exactE coh hseed allChoices p72 test72
  have p74 : Prefix (block B S) H m 4736 := extend17 size17 exactE coh hseed allChoices p73 test73
  have p75 : Prefix (block B S) H m 4800 := extend17 size17 exactE coh hseed allChoices p74 test74
  have p76 : Prefix (block B S) H m 4864 := extend17 size17 exactE coh hseed allChoices p75 test75
  have p77 : Prefix (block B S) H m 4928 := extend17 size17 exactE coh hseed allChoices p76 test76
  have p78 : Prefix (block B S) H m 4992 := extend17 size17 exactE coh hseed allChoices p77 test77
  have p79 : Prefix (block B S) H m 5056 := extend17 size17 exactE coh hseed allChoices p78 test78
  have p80 : Prefix (block B S) H m 5120 := extend17 size17 exactE coh hseed allChoices p79 test79
  have p81 : Prefix (block B S) H m 5184 := extend17 size17 exactE coh hseed allChoices p80 test80
  have p82 : Prefix (block B S) H m 5248 := extend17 size17 exactE coh hseed allChoices p81 test81
  have p83 : Prefix (block B S) H m 5312 := extend17 size17 exactE coh hseed allChoices p82 test82
  have p84 : Prefix (block B S) H m 5376 := extend17 size17 exactE coh hseed allChoices p83 test83
  have p85 : Prefix (block B S) H m 5440 := extend17 size17 exactE coh hseed allChoices p84 test84
  have p86 : Prefix (block B S) H m 5504 := extend17 size17 exactE coh hseed allChoices p85 test85
  have p87 : Prefix (block B S) H m 5568 := extend17 size17 exactE coh hseed allChoices p86 test86
  have p88 : Prefix (block B S) H m 5632 := extend17 size17 exactE coh hseed allChoices p87 test87
  have p89 : Prefix (block B S) H m 5696 := extend17 size17 exactE coh hseed allChoices p88 test88
  have p90 : Prefix (block B S) H m 5760 := extend17 size17 exactE coh hseed allChoices p89 test89
  have p91 : Prefix (block B S) H m 5824 := extend17 size17 exactE coh hseed allChoices p90 test90
  have p92 : Prefix (block B S) H m 5888 := extend17 size17 exactE coh hseed allChoices p91 test91
  have p93 : Prefix (block B S) H m 5952 := extend17 size17 exactE coh hseed allChoices p92 test92
  have p94 : Prefix (block B S) H m 6016 := extend17 size17 exactE coh hseed allChoices p93 test93
  have p95 : Prefix (block B S) H m 6080 := extend17 size17 exactE coh hseed allChoices p94 test94
  have p96 : Prefix (block B S) H m 6144 := extend17 size17 exactE coh hseed allChoices p95 test95
  have p97 : Prefix (block B S) H m 6208 := extend17 size17 exactE coh hseed allChoices p96 test96
  have p98 : Prefix (block B S) H m 6272 := extend17 size17 exactE coh hseed allChoices p97 test97
  have p99 : Prefix (block B S) H m 6336 := extend17 size17 exactE coh hseed allChoices p98 test98
  have p100 : Prefix (block B S) H m 6400 := extend17 size17 exactE coh hseed allChoices p99 test99
  have p101 : Prefix (block B S) H m 6464 := extend17 size17 exactE coh hseed allChoices p100 test100
  have p102 : Prefix (block B S) H m 6528 := extend17 size17 exactE coh hseed allChoices p101 test101
  have p103 : Prefix (block B S) H m 6592 := extend17 size17 exactE coh hseed allChoices p102 test102
  have p104 : Prefix (block B S) H m 6656 := extend17 size17 exactE coh hseed allChoices p103 test103
  have p105 : Prefix (block B S) H m 6720 := extend17 size17 exactE coh hseed allChoices p104 test104
  have p106 : Prefix (block B S) H m 6784 := extend17 size17 exactE coh hseed allChoices p105 test105
  have p107 : Prefix (block B S) H m 6848 := extend17 size17 exactE coh hseed allChoices p106 test106
  have p108 : Prefix (block B S) H m 6912 := extend17 size17 exactE coh hseed allChoices p107 test107
  have p109 : Prefix (block B S) H m 6976 := extend17 size17 exactE coh hseed allChoices p108 test108
  have p110 : Prefix (block B S) H m 7040 := extend17 size17 exactE coh hseed allChoices p109 test109
  have p111 : Prefix (block B S) H m 7104 := extend17 size17 exactE coh hseed allChoices p110 test110
  have p112 : Prefix (block B S) H m 7168 := extend17 size17 exactE coh hseed allChoices p111 test111
  have p113 : Prefix (block B S) H m 7232 := extend17 size17 exactE coh hseed allChoices p112 test112
  have p114 : Prefix (block B S) H m 7296 := extend17 size17 exactE coh hseed allChoices p113 test113
  have p115 : Prefix (block B S) H m 7360 := extend17 size17 exactE coh hseed allChoices p114 test114
  have p116 : Prefix (block B S) H m 7424 := extend17 size17 exactE coh hseed allChoices p115 test115
  have p117 : Prefix (block B S) H m 7488 := extend17 size17 exactE coh hseed allChoices p116 test116
  have p118 : Prefix (block B S) H m 7552 := extend17 size17 exactE coh hseed allChoices p117 test117
  have p119 : Prefix (block B S) H m 7616 := extend17 size17 exactE coh hseed allChoices p118 test118
  have p120 : Prefix (block B S) H m 7680 := extend17 size17 exactE coh hseed allChoices p119 test119
  have p121 : Prefix (block B S) H m 7744 := extend17 size17 exactE coh hseed allChoices p120 test120
  have p122 : Prefix (block B S) H m 7808 := extend17 size17 exactE coh hseed allChoices p121 test121
  have p123 : Prefix (block B S) H m 7872 := extend17 size17 exactE coh hseed allChoices p122 test122
  have p124 : Prefix (block B S) H m 7936 := extend17 size17 exactE coh hseed allChoices p123 test123
  have p125 : Prefix (block B S) H m 8000 := extend17 size17 exactE coh hseed allChoices p124 test124
  have p126 : Prefix (block B S) H m 8064 := extend17 size17 exactE coh hseed allChoices p125 test125
  have p127 : Prefix (block B S) H m 8128 := extend17 size17 exactE coh hseed allChoices p126 test126
  have p128 : Prefix (block B S) H m 8192 := extend17 size17 exactE coh hseed allChoices p127 test127
  have p129 : Prefix (block B S) H m 8212 := extend17 size17 exactE coh hseed allChoices p128 test128
  exact noFull_of_zero (p129 8211 (by decide)) (by decide +kernel)
#print axioms excluded
end ShanDenseSearch.Fano2427Strong17.F2427Strong1
