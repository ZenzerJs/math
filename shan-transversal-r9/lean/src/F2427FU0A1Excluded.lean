import F2427FU0A1C0
import F2427FU0A1C1
import F2427FU0A1C2
import F2427FU0A1C3
import F2427FU0A1C4
import F2427FU0A1C5
import F2427FU0A1C6
import F2427FU0A1C7
import F2427FU0A1C8
import F2427FU0A1C9
import F2427FU0A1C10
import F2427FU0A1C11
import F2427FU0A1C12
import F2427FU0A1C13
import F2427FU0A1C14
import F2427FU0A1C15
import F2427FU0A1C16
import F2427FU0A1C17
import F2427FU0A1C18
import F2427FU0A1C19
import F2427FU0A1C20
import F2427FU0A1C21
import F2427FU0A1C22
import F2427FU0A1C23
import F2427FU0A1C24
import F2427FU0A1C25
import F2427FU0A1C26
import F2427FU0A1C27
import F2427FU0A1C28
import F2427FU0A1C29
import F2427FU0A1C30
import F2427FU0A1C31
import F2427FU0A1C32
import F2427FU0A1C33
import F2427FU0A1C34
import F2427FU0A1C35
import F2427FU0A1C36
import F2427FU0A1C37
import F2427FU0A1C38
import F2427FU0A1C39
import F2427FU0A1C40
import F2427FU0A1C41
import F2427FU0A1C42
import F2427FU0A1C43
import F2427FU0A1C44
import F2427FU0A1C45
import F2427FU0A1C46
import F2427FU0A1C47
import F2427FU0A1C48
import F2427FU0A1C49
import F2427FU0A1C50
import F2427FU0A1C51
import F2427FU0A1C52
import F2427FU0A1C53
import F2427FU0A1C54
import F2427FU0A1C55
import F2427FU0A1C56
import F2427FU0A1C57
import F2427FU0A1C58
import F2427FU0A1C59
import F2427FU0A1C60
import F2427FU0A1C61
import F2427FU0A1C62
import F2427FU0A1C63
import F2427FU0A1C64
import F2427FU0A1C65
import F2427FU0A1C66
import F2427FU0A1C67
import F2427FU0A1C68
import F2427FU0A1C69
import F2427FU0A1C70
import F2427FU0A1C71
import F2427FU0A1C72
import F2427FU0A1C73
import F2427FU0A1C74
import F2427FU0A1C75
import F2427FU0A1C76
import F2427FU0A1C77
import F2427FU0A1C78
import F2427FU0A1C79
import F2427FU0A1C80
import F2427FU0A1C81
import F2427FU0A1C82
import F2427FU0A1C83
import F2427FU0A1C84
import F2427FU0A1C85
import F2427FU0A1C86
import F2427FU0A1C87
import F2427FU0A1C88
import F2427FU0A1C89
import F2427FU0A1C90
import F2427FU0A1C91
import F2427FU0A1C92
import F2427FU0A1C93
import F2427FU0A1C94
import F2427FU0A1C95
import F2427FU0A1C96

namespace ShanDenseSearch.Fano2427Weak0.F2427FU0A1
open Fano2424.DAG Fano2424.Fast Fano13 Fano2427Design
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem excluded : Fano12.DomainExcluded B S := by
  intro H coh oldSeed hits
  have hseed : Fano2424.seed ⊆ H := Fano2427Census.seed_eq.symm ▸ oldSeed
  have allChoices := Fano2427Census.h7_physical hits
  have p0 : Prefix (block B S) H m 0 := by intro j hj; omega
  have p1 : Prefix (block B S) H m 64 := extend16 size16 exactE coh hseed allChoices p0 test0
  have p2 : Prefix (block B S) H m 128 := extend16 size16 exactE coh hseed allChoices p1 test1
  have p3 : Prefix (block B S) H m 192 := extend16 size16 exactE coh hseed allChoices p2 test2
  have p4 : Prefix (block B S) H m 256 := extend16 size16 exactE coh hseed allChoices p3 test3
  have p5 : Prefix (block B S) H m 320 := extend16 size16 exactE coh hseed allChoices p4 test4
  have p6 : Prefix (block B S) H m 384 := extend16 size16 exactE coh hseed allChoices p5 test5
  have p7 : Prefix (block B S) H m 448 := extend16 size16 exactE coh hseed allChoices p6 test6
  have p8 : Prefix (block B S) H m 512 := extend16 size16 exactE coh hseed allChoices p7 test7
  have p9 : Prefix (block B S) H m 576 := extend16 size16 exactE coh hseed allChoices p8 test8
  have p10 : Prefix (block B S) H m 640 := extend16 size16 exactE coh hseed allChoices p9 test9
  have p11 : Prefix (block B S) H m 704 := extend16 size16 exactE coh hseed allChoices p10 test10
  have p12 : Prefix (block B S) H m 768 := extend16 size16 exactE coh hseed allChoices p11 test11
  have p13 : Prefix (block B S) H m 832 := extend16 size16 exactE coh hseed allChoices p12 test12
  have p14 : Prefix (block B S) H m 896 := extend16 size16 exactE coh hseed allChoices p13 test13
  have p15 : Prefix (block B S) H m 960 := extend16 size16 exactE coh hseed allChoices p14 test14
  have p16 : Prefix (block B S) H m 1024 := extend16 size16 exactE coh hseed allChoices p15 test15
  have p17 : Prefix (block B S) H m 1088 := extend16 size16 exactE coh hseed allChoices p16 test16
  have p18 : Prefix (block B S) H m 1152 := extend16 size16 exactE coh hseed allChoices p17 test17
  have p19 : Prefix (block B S) H m 1216 := extend16 size16 exactE coh hseed allChoices p18 test18
  have p20 : Prefix (block B S) H m 1280 := extend16 size16 exactE coh hseed allChoices p19 test19
  have p21 : Prefix (block B S) H m 1344 := extend16 size16 exactE coh hseed allChoices p20 test20
  have p22 : Prefix (block B S) H m 1408 := extend16 size16 exactE coh hseed allChoices p21 test21
  have p23 : Prefix (block B S) H m 1472 := extend16 size16 exactE coh hseed allChoices p22 test22
  have p24 : Prefix (block B S) H m 1536 := extend16 size16 exactE coh hseed allChoices p23 test23
  have p25 : Prefix (block B S) H m 1600 := extend16 size16 exactE coh hseed allChoices p24 test24
  have p26 : Prefix (block B S) H m 1664 := extend16 size16 exactE coh hseed allChoices p25 test25
  have p27 : Prefix (block B S) H m 1728 := extend16 size16 exactE coh hseed allChoices p26 test26
  have p28 : Prefix (block B S) H m 1792 := extend16 size16 exactE coh hseed allChoices p27 test27
  have p29 : Prefix (block B S) H m 1856 := extend16 size16 exactE coh hseed allChoices p28 test28
  have p30 : Prefix (block B S) H m 1920 := extend16 size16 exactE coh hseed allChoices p29 test29
  have p31 : Prefix (block B S) H m 1984 := extend16 size16 exactE coh hseed allChoices p30 test30
  have p32 : Prefix (block B S) H m 2048 := extend16 size16 exactE coh hseed allChoices p31 test31
  have p33 : Prefix (block B S) H m 2112 := extend16 size16 exactE coh hseed allChoices p32 test32
  have p34 : Prefix (block B S) H m 2176 := extend16 size16 exactE coh hseed allChoices p33 test33
  have p35 : Prefix (block B S) H m 2240 := extend16 size16 exactE coh hseed allChoices p34 test34
  have p36 : Prefix (block B S) H m 2304 := extend16 size16 exactE coh hseed allChoices p35 test35
  have p37 : Prefix (block B S) H m 2368 := extend16 size16 exactE coh hseed allChoices p36 test36
  have p38 : Prefix (block B S) H m 2432 := extend16 size16 exactE coh hseed allChoices p37 test37
  have p39 : Prefix (block B S) H m 2496 := extend16 size16 exactE coh hseed allChoices p38 test38
  have p40 : Prefix (block B S) H m 2560 := extend16 size16 exactE coh hseed allChoices p39 test39
  have p41 : Prefix (block B S) H m 2624 := extend16 size16 exactE coh hseed allChoices p40 test40
  have p42 : Prefix (block B S) H m 2688 := extend16 size16 exactE coh hseed allChoices p41 test41
  have p43 : Prefix (block B S) H m 2752 := extend16 size16 exactE coh hseed allChoices p42 test42
  have p44 : Prefix (block B S) H m 2816 := extend16 size16 exactE coh hseed allChoices p43 test43
  have p45 : Prefix (block B S) H m 2880 := extend16 size16 exactE coh hseed allChoices p44 test44
  have p46 : Prefix (block B S) H m 2944 := extend16 size16 exactE coh hseed allChoices p45 test45
  have p47 : Prefix (block B S) H m 3008 := extend16 size16 exactE coh hseed allChoices p46 test46
  have p48 : Prefix (block B S) H m 3072 := extend16 size16 exactE coh hseed allChoices p47 test47
  have p49 : Prefix (block B S) H m 3136 := extend16 size16 exactE coh hseed allChoices p48 test48
  have p50 : Prefix (block B S) H m 3200 := extend16 size16 exactE coh hseed allChoices p49 test49
  have p51 : Prefix (block B S) H m 3264 := extend16 size16 exactE coh hseed allChoices p50 test50
  have p52 : Prefix (block B S) H m 3328 := extend16 size16 exactE coh hseed allChoices p51 test51
  have p53 : Prefix (block B S) H m 3392 := extend16 size16 exactE coh hseed allChoices p52 test52
  have p54 : Prefix (block B S) H m 3456 := extend16 size16 exactE coh hseed allChoices p53 test53
  have p55 : Prefix (block B S) H m 3520 := extend16 size16 exactE coh hseed allChoices p54 test54
  have p56 : Prefix (block B S) H m 3584 := extend16 size16 exactE coh hseed allChoices p55 test55
  have p57 : Prefix (block B S) H m 3648 := extend16 size16 exactE coh hseed allChoices p56 test56
  have p58 : Prefix (block B S) H m 3712 := extend16 size16 exactE coh hseed allChoices p57 test57
  have p59 : Prefix (block B S) H m 3776 := extend16 size16 exactE coh hseed allChoices p58 test58
  have p60 : Prefix (block B S) H m 3840 := extend16 size16 exactE coh hseed allChoices p59 test59
  have p61 : Prefix (block B S) H m 3904 := extend16 size16 exactE coh hseed allChoices p60 test60
  have p62 : Prefix (block B S) H m 3968 := extend16 size16 exactE coh hseed allChoices p61 test61
  have p63 : Prefix (block B S) H m 4032 := extend16 size16 exactE coh hseed allChoices p62 test62
  have p64 : Prefix (block B S) H m 4096 := extend16 size16 exactE coh hseed allChoices p63 test63
  have p65 : Prefix (block B S) H m 4160 := extend16 size16 exactE coh hseed allChoices p64 test64
  have p66 : Prefix (block B S) H m 4224 := extend16 size16 exactE coh hseed allChoices p65 test65
  have p67 : Prefix (block B S) H m 4288 := extend16 size16 exactE coh hseed allChoices p66 test66
  have p68 : Prefix (block B S) H m 4352 := extend16 size16 exactE coh hseed allChoices p67 test67
  have p69 : Prefix (block B S) H m 4416 := extend16 size16 exactE coh hseed allChoices p68 test68
  have p70 : Prefix (block B S) H m 4480 := extend16 size16 exactE coh hseed allChoices p69 test69
  have p71 : Prefix (block B S) H m 4544 := extend16 size16 exactE coh hseed allChoices p70 test70
  have p72 : Prefix (block B S) H m 4608 := extend16 size16 exactE coh hseed allChoices p71 test71
  have p73 : Prefix (block B S) H m 4672 := extend16 size16 exactE coh hseed allChoices p72 test72
  have p74 : Prefix (block B S) H m 4736 := extend16 size16 exactE coh hseed allChoices p73 test73
  have p75 : Prefix (block B S) H m 4800 := extend16 size16 exactE coh hseed allChoices p74 test74
  have p76 : Prefix (block B S) H m 4864 := extend16 size16 exactE coh hseed allChoices p75 test75
  have p77 : Prefix (block B S) H m 4928 := extend16 size16 exactE coh hseed allChoices p76 test76
  have p78 : Prefix (block B S) H m 4992 := extend16 size16 exactE coh hseed allChoices p77 test77
  have p79 : Prefix (block B S) H m 5056 := extend16 size16 exactE coh hseed allChoices p78 test78
  have p80 : Prefix (block B S) H m 5120 := extend16 size16 exactE coh hseed allChoices p79 test79
  have p81 : Prefix (block B S) H m 5184 := extend16 size16 exactE coh hseed allChoices p80 test80
  have p82 : Prefix (block B S) H m 5248 := extend16 size16 exactE coh hseed allChoices p81 test81
  have p83 : Prefix (block B S) H m 5312 := extend16 size16 exactE coh hseed allChoices p82 test82
  have p84 : Prefix (block B S) H m 5376 := extend16 size16 exactE coh hseed allChoices p83 test83
  have p85 : Prefix (block B S) H m 5440 := extend16 size16 exactE coh hseed allChoices p84 test84
  have p86 : Prefix (block B S) H m 5504 := extend16 size16 exactE coh hseed allChoices p85 test85
  have p87 : Prefix (block B S) H m 5568 := extend16 size16 exactE coh hseed allChoices p86 test86
  have p88 : Prefix (block B S) H m 5632 := extend16 size16 exactE coh hseed allChoices p87 test87
  have p89 : Prefix (block B S) H m 5696 := extend16 size16 exactE coh hseed allChoices p88 test88
  have p90 : Prefix (block B S) H m 5760 := extend16 size16 exactE coh hseed allChoices p89 test89
  have p91 : Prefix (block B S) H m 5824 := extend16 size16 exactE coh hseed allChoices p90 test90
  have p92 : Prefix (block B S) H m 5888 := extend16 size16 exactE coh hseed allChoices p91 test91
  have p93 : Prefix (block B S) H m 5952 := extend16 size16 exactE coh hseed allChoices p92 test92
  have p94 : Prefix (block B S) H m 6016 := extend16 size16 exactE coh hseed allChoices p93 test93
  have p95 : Prefix (block B S) H m 6080 := extend16 size16 exactE coh hseed allChoices p94 test94
  have p96 : Prefix (block B S) H m 6144 := extend16 size16 exactE coh hseed allChoices p95 test95
  have p97 : Prefix (block B S) H m 6208 := extend16 size16 exactE coh hseed allChoices p96 test96
  have p98 : Prefix (block B S) H m 6272 := extend16 size16 exactE coh hseed allChoices p97 test97
  have p99 : Prefix (block B S) H m 6336 := extend16 size16 exactE coh hseed allChoices p98 test98
  have p100 : Prefix (block B S) H m 6400 := extend16 size16 exactE coh hseed allChoices p99 test99
  have p101 : Prefix (block B S) H m 6464 := extend16 size16 exactE coh hseed allChoices p100 test100
  have p102 : Prefix (block B S) H m 6528 := extend16 size16 exactE coh hseed allChoices p101 test101
  have p103 : Prefix (block B S) H m 6592 := extend16 size16 exactE coh hseed allChoices p102 test102
  have p104 : Prefix (block B S) H m 6656 := extend16 size16 exactE coh hseed allChoices p103 test103
  have p105 : Prefix (block B S) H m 6720 := extend16 size16 exactE coh hseed allChoices p104 test104
  have p106 : Prefix (block B S) H m 6784 := extend16 size16 exactE coh hseed allChoices p105 test105
  have p107 : Prefix (block B S) H m 6848 := extend16 size16 exactE coh hseed allChoices p106 test106
  have p108 : Prefix (block B S) H m 6912 := extend16 size16 exactE coh hseed allChoices p107 test107
  have p109 : Prefix (block B S) H m 6976 := extend16 size16 exactE coh hseed allChoices p108 test108
  have p110 : Prefix (block B S) H m 7040 := extend16 size16 exactE coh hseed allChoices p109 test109
  have p111 : Prefix (block B S) H m 7104 := extend16 size16 exactE coh hseed allChoices p110 test110
  have p112 : Prefix (block B S) H m 7168 := extend16 size16 exactE coh hseed allChoices p111 test111
  have p113 : Prefix (block B S) H m 7232 := extend16 size16 exactE coh hseed allChoices p112 test112
  have p114 : Prefix (block B S) H m 7296 := extend16 size16 exactE coh hseed allChoices p113 test113
  have p115 : Prefix (block B S) H m 7360 := extend16 size16 exactE coh hseed allChoices p114 test114
  have p116 : Prefix (block B S) H m 7424 := extend16 size16 exactE coh hseed allChoices p115 test115
  have p117 : Prefix (block B S) H m 7488 := extend16 size16 exactE coh hseed allChoices p116 test116
  have p118 : Prefix (block B S) H m 7552 := extend16 size16 exactE coh hseed allChoices p117 test117
  have p119 : Prefix (block B S) H m 7616 := extend16 size16 exactE coh hseed allChoices p118 test118
  have p120 : Prefix (block B S) H m 7680 := extend16 size16 exactE coh hseed allChoices p119 test119
  have p121 : Prefix (block B S) H m 7744 := extend16 size16 exactE coh hseed allChoices p120 test120
  have p122 : Prefix (block B S) H m 7808 := extend16 size16 exactE coh hseed allChoices p121 test121
  have p123 : Prefix (block B S) H m 7872 := extend16 size16 exactE coh hseed allChoices p122 test122
  have p124 : Prefix (block B S) H m 7936 := extend16 size16 exactE coh hseed allChoices p123 test123
  have p125 : Prefix (block B S) H m 8000 := extend16 size16 exactE coh hseed allChoices p124 test124
  have p126 : Prefix (block B S) H m 8064 := extend16 size16 exactE coh hseed allChoices p125 test125
  have p127 : Prefix (block B S) H m 8128 := extend16 size16 exactE coh hseed allChoices p126 test126
  have p128 : Prefix (block B S) H m 8192 := extend16 size16 exactE coh hseed allChoices p127 test127
  have p129 : Prefix (block B S) H m 8256 := extend16 size16 exactE coh hseed allChoices p128 test128
  have p130 : Prefix (block B S) H m 8320 := extend16 size16 exactE coh hseed allChoices p129 test129
  have p131 : Prefix (block B S) H m 8384 := extend16 size16 exactE coh hseed allChoices p130 test130
  have p132 : Prefix (block B S) H m 8448 := extend16 size16 exactE coh hseed allChoices p131 test131
  have p133 : Prefix (block B S) H m 8512 := extend16 size16 exactE coh hseed allChoices p132 test132
  have p134 : Prefix (block B S) H m 8576 := extend16 size16 exactE coh hseed allChoices p133 test133
  have p135 : Prefix (block B S) H m 8640 := extend16 size16 exactE coh hseed allChoices p134 test134
  have p136 : Prefix (block B S) H m 8704 := extend16 size16 exactE coh hseed allChoices p135 test135
  have p137 : Prefix (block B S) H m 8768 := extend16 size16 exactE coh hseed allChoices p136 test136
  have p138 : Prefix (block B S) H m 8832 := extend16 size16 exactE coh hseed allChoices p137 test137
  have p139 : Prefix (block B S) H m 8896 := extend16 size16 exactE coh hseed allChoices p138 test138
  have p140 : Prefix (block B S) H m 8960 := extend16 size16 exactE coh hseed allChoices p139 test139
  have p141 : Prefix (block B S) H m 9024 := extend16 size16 exactE coh hseed allChoices p140 test140
  have p142 : Prefix (block B S) H m 9088 := extend16 size16 exactE coh hseed allChoices p141 test141
  have p143 : Prefix (block B S) H m 9152 := extend16 size16 exactE coh hseed allChoices p142 test142
  have p144 : Prefix (block B S) H m 9216 := extend16 size16 exactE coh hseed allChoices p143 test143
  have p145 : Prefix (block B S) H m 9280 := extend16 size16 exactE coh hseed allChoices p144 test144
  have p146 : Prefix (block B S) H m 9344 := extend16 size16 exactE coh hseed allChoices p145 test145
  have p147 : Prefix (block B S) H m 9408 := extend16 size16 exactE coh hseed allChoices p146 test146
  have p148 : Prefix (block B S) H m 9472 := extend16 size16 exactE coh hseed allChoices p147 test147
  have p149 : Prefix (block B S) H m 9536 := extend16 size16 exactE coh hseed allChoices p148 test148
  have p150 : Prefix (block B S) H m 9600 := extend16 size16 exactE coh hseed allChoices p149 test149
  have p151 : Prefix (block B S) H m 9664 := extend16 size16 exactE coh hseed allChoices p150 test150
  have p152 : Prefix (block B S) H m 9728 := extend16 size16 exactE coh hseed allChoices p151 test151
  have p153 : Prefix (block B S) H m 9792 := extend16 size16 exactE coh hseed allChoices p152 test152
  have p154 : Prefix (block B S) H m 9856 := extend16 size16 exactE coh hseed allChoices p153 test153
  have p155 : Prefix (block B S) H m 9920 := extend16 size16 exactE coh hseed allChoices p154 test154
  have p156 : Prefix (block B S) H m 9984 := extend16 size16 exactE coh hseed allChoices p155 test155
  have p157 : Prefix (block B S) H m 10048 := extend16 size16 exactE coh hseed allChoices p156 test156
  have p158 : Prefix (block B S) H m 10112 := extend16 size16 exactE coh hseed allChoices p157 test157
  have p159 : Prefix (block B S) H m 10176 := extend16 size16 exactE coh hseed allChoices p158 test158
  have p160 : Prefix (block B S) H m 10240 := extend16 size16 exactE coh hseed allChoices p159 test159
  have p161 : Prefix (block B S) H m 10304 := extend16 size16 exactE coh hseed allChoices p160 test160
  have p162 : Prefix (block B S) H m 10368 := extend16 size16 exactE coh hseed allChoices p161 test161
  have p163 : Prefix (block B S) H m 10432 := extend16 size16 exactE coh hseed allChoices p162 test162
  have p164 : Prefix (block B S) H m 10496 := extend16 size16 exactE coh hseed allChoices p163 test163
  have p165 : Prefix (block B S) H m 10560 := extend16 size16 exactE coh hseed allChoices p164 test164
  have p166 : Prefix (block B S) H m 10624 := extend16 size16 exactE coh hseed allChoices p165 test165
  have p167 : Prefix (block B S) H m 10688 := extend16 size16 exactE coh hseed allChoices p166 test166
  have p168 : Prefix (block B S) H m 10752 := extend16 size16 exactE coh hseed allChoices p167 test167
  have p169 : Prefix (block B S) H m 10816 := extend16 size16 exactE coh hseed allChoices p168 test168
  have p170 : Prefix (block B S) H m 10880 := extend16 size16 exactE coh hseed allChoices p169 test169
  have p171 : Prefix (block B S) H m 10944 := extend16 size16 exactE coh hseed allChoices p170 test170
  have p172 : Prefix (block B S) H m 11008 := extend16 size16 exactE coh hseed allChoices p171 test171
  have p173 : Prefix (block B S) H m 11072 := extend16 size16 exactE coh hseed allChoices p172 test172
  have p174 : Prefix (block B S) H m 11136 := extend16 size16 exactE coh hseed allChoices p173 test173
  have p175 : Prefix (block B S) H m 11200 := extend16 size16 exactE coh hseed allChoices p174 test174
  have p176 : Prefix (block B S) H m 11264 := extend16 size16 exactE coh hseed allChoices p175 test175
  have p177 : Prefix (block B S) H m 11328 := extend16 size16 exactE coh hseed allChoices p176 test176
  have p178 : Prefix (block B S) H m 11392 := extend16 size16 exactE coh hseed allChoices p177 test177
  have p179 : Prefix (block B S) H m 11456 := extend16 size16 exactE coh hseed allChoices p178 test178
  have p180 : Prefix (block B S) H m 11520 := extend16 size16 exactE coh hseed allChoices p179 test179
  have p181 : Prefix (block B S) H m 11584 := extend16 size16 exactE coh hseed allChoices p180 test180
  have p182 : Prefix (block B S) H m 11648 := extend16 size16 exactE coh hseed allChoices p181 test181
  have p183 : Prefix (block B S) H m 11712 := extend16 size16 exactE coh hseed allChoices p182 test182
  have p184 : Prefix (block B S) H m 11776 := extend16 size16 exactE coh hseed allChoices p183 test183
  have p185 : Prefix (block B S) H m 11840 := extend16 size16 exactE coh hseed allChoices p184 test184
  have p186 : Prefix (block B S) H m 11904 := extend16 size16 exactE coh hseed allChoices p185 test185
  have p187 : Prefix (block B S) H m 11968 := extend16 size16 exactE coh hseed allChoices p186 test186
  have p188 : Prefix (block B S) H m 12032 := extend16 size16 exactE coh hseed allChoices p187 test187
  have p189 : Prefix (block B S) H m 12096 := extend16 size16 exactE coh hseed allChoices p188 test188
  have p190 : Prefix (block B S) H m 12160 := extend16 size16 exactE coh hseed allChoices p189 test189
  have p191 : Prefix (block B S) H m 12224 := extend16 size16 exactE coh hseed allChoices p190 test190
  have p192 : Prefix (block B S) H m 12288 := extend16 size16 exactE coh hseed allChoices p191 test191
  have p193 : Prefix (block B S) H m 12352 := extend16 size16 exactE coh hseed allChoices p192 test192
  have p194 : Prefix (block B S) H m 12416 := extend16 size16 exactE coh hseed allChoices p193 test193
  have p195 : Prefix (block B S) H m 12480 := extend16 size16 exactE coh hseed allChoices p194 test194
  have p196 : Prefix (block B S) H m 12544 := extend16 size16 exactE coh hseed allChoices p195 test195
  have p197 : Prefix (block B S) H m 12608 := extend16 size16 exactE coh hseed allChoices p196 test196
  have p198 : Prefix (block B S) H m 12672 := extend16 size16 exactE coh hseed allChoices p197 test197
  have p199 : Prefix (block B S) H m 12736 := extend16 size16 exactE coh hseed allChoices p198 test198
  have p200 : Prefix (block B S) H m 12800 := extend16 size16 exactE coh hseed allChoices p199 test199
  have p201 : Prefix (block B S) H m 12864 := extend16 size16 exactE coh hseed allChoices p200 test200
  have p202 : Prefix (block B S) H m 12928 := extend16 size16 exactE coh hseed allChoices p201 test201
  have p203 : Prefix (block B S) H m 12992 := extend16 size16 exactE coh hseed allChoices p202 test202
  have p204 : Prefix (block B S) H m 13056 := extend16 size16 exactE coh hseed allChoices p203 test203
  have p205 : Prefix (block B S) H m 13120 := extend16 size16 exactE coh hseed allChoices p204 test204
  have p206 : Prefix (block B S) H m 13184 := extend16 size16 exactE coh hseed allChoices p205 test205
  have p207 : Prefix (block B S) H m 13248 := extend16 size16 exactE coh hseed allChoices p206 test206
  have p208 : Prefix (block B S) H m 13312 := extend16 size16 exactE coh hseed allChoices p207 test207
  have p209 : Prefix (block B S) H m 13376 := extend16 size16 exactE coh hseed allChoices p208 test208
  have p210 : Prefix (block B S) H m 13440 := extend16 size16 exactE coh hseed allChoices p209 test209
  have p211 : Prefix (block B S) H m 13504 := extend16 size16 exactE coh hseed allChoices p210 test210
  have p212 : Prefix (block B S) H m 13568 := extend16 size16 exactE coh hseed allChoices p211 test211
  have p213 : Prefix (block B S) H m 13632 := extend16 size16 exactE coh hseed allChoices p212 test212
  have p214 : Prefix (block B S) H m 13696 := extend16 size16 exactE coh hseed allChoices p213 test213
  have p215 : Prefix (block B S) H m 13760 := extend16 size16 exactE coh hseed allChoices p214 test214
  have p216 : Prefix (block B S) H m 13824 := extend16 size16 exactE coh hseed allChoices p215 test215
  have p217 : Prefix (block B S) H m 13888 := extend16 size16 exactE coh hseed allChoices p216 test216
  have p218 : Prefix (block B S) H m 13952 := extend16 size16 exactE coh hseed allChoices p217 test217
  have p219 : Prefix (block B S) H m 14016 := extend16 size16 exactE coh hseed allChoices p218 test218
  have p220 : Prefix (block B S) H m 14080 := extend16 size16 exactE coh hseed allChoices p219 test219
  have p221 : Prefix (block B S) H m 14144 := extend16 size16 exactE coh hseed allChoices p220 test220
  have p222 : Prefix (block B S) H m 14208 := extend16 size16 exactE coh hseed allChoices p221 test221
  have p223 : Prefix (block B S) H m 14272 := extend16 size16 exactE coh hseed allChoices p222 test222
  have p224 : Prefix (block B S) H m 14336 := extend16 size16 exactE coh hseed allChoices p223 test223
  have p225 : Prefix (block B S) H m 14400 := extend16 size16 exactE coh hseed allChoices p224 test224
  have p226 : Prefix (block B S) H m 14464 := extend16 size16 exactE coh hseed allChoices p225 test225
  have p227 : Prefix (block B S) H m 14528 := extend16 size16 exactE coh hseed allChoices p226 test226
  have p228 : Prefix (block B S) H m 14592 := extend16 size16 exactE coh hseed allChoices p227 test227
  have p229 : Prefix (block B S) H m 14656 := extend16 size16 exactE coh hseed allChoices p228 test228
  have p230 : Prefix (block B S) H m 14720 := extend16 size16 exactE coh hseed allChoices p229 test229
  have p231 : Prefix (block B S) H m 14784 := extend16 size16 exactE coh hseed allChoices p230 test230
  have p232 : Prefix (block B S) H m 14848 := extend16 size16 exactE coh hseed allChoices p231 test231
  have p233 : Prefix (block B S) H m 14912 := extend16 size16 exactE coh hseed allChoices p232 test232
  have p234 : Prefix (block B S) H m 14976 := extend16 size16 exactE coh hseed allChoices p233 test233
  have p235 : Prefix (block B S) H m 15040 := extend16 size16 exactE coh hseed allChoices p234 test234
  have p236 : Prefix (block B S) H m 15104 := extend16 size16 exactE coh hseed allChoices p235 test235
  have p237 : Prefix (block B S) H m 15168 := extend16 size16 exactE coh hseed allChoices p236 test236
  have p238 : Prefix (block B S) H m 15232 := extend16 size16 exactE coh hseed allChoices p237 test237
  have p239 : Prefix (block B S) H m 15296 := extend16 size16 exactE coh hseed allChoices p238 test238
  have p240 : Prefix (block B S) H m 15360 := extend16 size16 exactE coh hseed allChoices p239 test239
  have p241 : Prefix (block B S) H m 15424 := extend16 size16 exactE coh hseed allChoices p240 test240
  have p242 : Prefix (block B S) H m 15488 := extend16 size16 exactE coh hseed allChoices p241 test241
  have p243 : Prefix (block B S) H m 15552 := extend16 size16 exactE coh hseed allChoices p242 test242
  have p244 : Prefix (block B S) H m 15616 := extend16 size16 exactE coh hseed allChoices p243 test243
  have p245 : Prefix (block B S) H m 15680 := extend16 size16 exactE coh hseed allChoices p244 test244
  have p246 : Prefix (block B S) H m 15744 := extend16 size16 exactE coh hseed allChoices p245 test245
  have p247 : Prefix (block B S) H m 15808 := extend16 size16 exactE coh hseed allChoices p246 test246
  have p248 : Prefix (block B S) H m 15872 := extend16 size16 exactE coh hseed allChoices p247 test247
  have p249 : Prefix (block B S) H m 15936 := extend16 size16 exactE coh hseed allChoices p248 test248
  have p250 : Prefix (block B S) H m 16000 := extend16 size16 exactE coh hseed allChoices p249 test249
  have p251 : Prefix (block B S) H m 16064 := extend16 size16 exactE coh hseed allChoices p250 test250
  have p252 : Prefix (block B S) H m 16128 := extend16 size16 exactE coh hseed allChoices p251 test251
  have p253 : Prefix (block B S) H m 16192 := extend16 size16 exactE coh hseed allChoices p252 test252
  have p254 : Prefix (block B S) H m 16256 := extend16 size16 exactE coh hseed allChoices p253 test253
  have p255 : Prefix (block B S) H m 16320 := extend16 size16 exactE coh hseed allChoices p254 test254
  have p256 : Prefix (block B S) H m 16384 := extend16 size16 exactE coh hseed allChoices p255 test255
  have p257 : Prefix (block B S) H m 16448 := extend16 size16 exactE coh hseed allChoices p256 test256
  have p258 : Prefix (block B S) H m 16512 := extend16 size16 exactE coh hseed allChoices p257 test257
  have p259 : Prefix (block B S) H m 16576 := extend16 size16 exactE coh hseed allChoices p258 test258
  have p260 : Prefix (block B S) H m 16640 := extend16 size16 exactE coh hseed allChoices p259 test259
  have p261 : Prefix (block B S) H m 16704 := extend16 size16 exactE coh hseed allChoices p260 test260
  have p262 : Prefix (block B S) H m 16768 := extend16 size16 exactE coh hseed allChoices p261 test261
  have p263 : Prefix (block B S) H m 16832 := extend16 size16 exactE coh hseed allChoices p262 test262
  have p264 : Prefix (block B S) H m 16896 := extend16 size16 exactE coh hseed allChoices p263 test263
  have p265 : Prefix (block B S) H m 16960 := extend16 size16 exactE coh hseed allChoices p264 test264
  have p266 : Prefix (block B S) H m 17024 := extend16 size16 exactE coh hseed allChoices p265 test265
  have p267 : Prefix (block B S) H m 17088 := extend16 size16 exactE coh hseed allChoices p266 test266
  have p268 : Prefix (block B S) H m 17152 := extend16 size16 exactE coh hseed allChoices p267 test267
  have p269 : Prefix (block B S) H m 17216 := extend16 size16 exactE coh hseed allChoices p268 test268
  have p270 : Prefix (block B S) H m 17280 := extend16 size16 exactE coh hseed allChoices p269 test269
  have p271 : Prefix (block B S) H m 17344 := extend16 size16 exactE coh hseed allChoices p270 test270
  have p272 : Prefix (block B S) H m 17408 := extend16 size16 exactE coh hseed allChoices p271 test271
  have p273 : Prefix (block B S) H m 17472 := extend16 size16 exactE coh hseed allChoices p272 test272
  have p274 : Prefix (block B S) H m 17536 := extend16 size16 exactE coh hseed allChoices p273 test273
  have p275 : Prefix (block B S) H m 17600 := extend16 size16 exactE coh hseed allChoices p274 test274
  have p276 : Prefix (block B S) H m 17664 := extend16 size16 exactE coh hseed allChoices p275 test275
  have p277 : Prefix (block B S) H m 17728 := extend16 size16 exactE coh hseed allChoices p276 test276
  have p278 : Prefix (block B S) H m 17792 := extend16 size16 exactE coh hseed allChoices p277 test277
  have p279 : Prefix (block B S) H m 17856 := extend16 size16 exactE coh hseed allChoices p278 test278
  have p280 : Prefix (block B S) H m 17920 := extend16 size16 exactE coh hseed allChoices p279 test279
  have p281 : Prefix (block B S) H m 17984 := extend16 size16 exactE coh hseed allChoices p280 test280
  have p282 : Prefix (block B S) H m 18048 := extend16 size16 exactE coh hseed allChoices p281 test281
  have p283 : Prefix (block B S) H m 18112 := extend16 size16 exactE coh hseed allChoices p282 test282
  have p284 : Prefix (block B S) H m 18176 := extend16 size16 exactE coh hseed allChoices p283 test283
  have p285 : Prefix (block B S) H m 18240 := extend16 size16 exactE coh hseed allChoices p284 test284
  have p286 : Prefix (block B S) H m 18304 := extend16 size16 exactE coh hseed allChoices p285 test285
  have p287 : Prefix (block B S) H m 18368 := extend16 size16 exactE coh hseed allChoices p286 test286
  have p288 : Prefix (block B S) H m 18432 := extend16 size16 exactE coh hseed allChoices p287 test287
  have p289 : Prefix (block B S) H m 18442 := extend16 size16 exactE coh hseed allChoices p288 test288
  exact noFull_of_zero (p289 18441 (by decide)) (by decide +kernel)
#print axioms excluded
end ShanDenseSearch.Fano2427Weak0.F2427FU0A1
