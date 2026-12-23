import F2426CapQ0C0
import F2426CapQ0C1
import F2426CapQ0C2
import F2426CapQ0C3
import F2426CapQ0C4
import F2426CapQ0C5
import F2426CapQ0C6
import F2426CapQ0C7
import F2426CapQ0C8
import F2426CapQ0C9
import F2426CapQ0C10
import F2426CapQ0C11
import F2426CapQ0C12
import F2426CapQ0C13
import F2426CapQ0C14
import F2426CapQ0C15
import F2426CapQ0C16
import F2426CapQ0C17
import F2426CapQ0C18
import F2426CapQ0C19
import F2426CapQ0C20
import F2426CapQ0C21
import F2426CapQ0C22
import F2426CapQ0C23
import F2426CapQ0C24
import F2426CapQ0C25
import F2426CapQ0C26
import F2426CapQ0C27
import F2426CapQ0C28
import F2426CapQ0C29
import F2426CapQ0C30
import F2426CapQ0C31
import F2426CapQ0C32
import F2426CapQ0C33
import F2426CapQ0C34
import F2426CapQ0C35
import F2426CapQ0C36
import F2426CapQ0C37
import F2426CapQ0C38
import F2426CapQ0C39
import F2426CapQ0C40
import F2426CapQ0C41
import F2426CapQ0C42
import F2426CapQ0C43
import F2426CapQ0C44
import F2426CapQ0C45
import F2426CapQ0C46
import F2426CapQ0C47
import F2426CapQ0C48
import F2426CapQ0C49
import F2426CapQ0C50
import F2426CapQ0C51
import F2426CapQ0C52
import F2426CapQ0C53
import F2426CapQ0C54
import F2426CapQ0C55
import F2426CapQ0C56
import F2426CapQ0C57
import F2426CapQ0C58
import F2426CapQ0C59
import F2426CapQ0C60

namespace ShanDenseSearch.Fano2426Cap012.F2426CapQ0
open Fano2424.DAG Fano2424.Fast Fano13 Fano12 Fano2426Numeric
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem excluded : DomainExcluded B S := by
  refine @physical_of_empty_dead B S (m 11566) ?_ (by decide +kernel)
  intro G coh sub hslots
  have p0 : Prefix (block B S) G m 0 := by intro j hj; omega
  have p1 : Prefix (block B S) G m 64 := extend_exact size_eq exactE coh sub hslots p0 test0
  have p2 : Prefix (block B S) G m 128 := extend_exact size_eq exactE coh sub hslots p1 test1
  have p3 : Prefix (block B S) G m 192 := extend_exact size_eq exactE coh sub hslots p2 test2
  have p4 : Prefix (block B S) G m 256 := extend_exact size_eq exactE coh sub hslots p3 test3
  have p5 : Prefix (block B S) G m 320 := extend_exact size_eq exactE coh sub hslots p4 test4
  have p6 : Prefix (block B S) G m 384 := extend_exact size_eq exactE coh sub hslots p5 test5
  have p7 : Prefix (block B S) G m 448 := extend_exact size_eq exactE coh sub hslots p6 test6
  have p8 : Prefix (block B S) G m 512 := extend_exact size_eq exactE coh sub hslots p7 test7
  have p9 : Prefix (block B S) G m 576 := extend_exact size_eq exactE coh sub hslots p8 test8
  have p10 : Prefix (block B S) G m 640 := extend_exact size_eq exactE coh sub hslots p9 test9
  have p11 : Prefix (block B S) G m 704 := extend_exact size_eq exactE coh sub hslots p10 test10
  have p12 : Prefix (block B S) G m 768 := extend_exact size_eq exactE coh sub hslots p11 test11
  have p13 : Prefix (block B S) G m 832 := extend_exact size_eq exactE coh sub hslots p12 test12
  have p14 : Prefix (block B S) G m 896 := extend_exact size_eq exactE coh sub hslots p13 test13
  have p15 : Prefix (block B S) G m 960 := extend_exact size_eq exactE coh sub hslots p14 test14
  have p16 : Prefix (block B S) G m 1024 := extend_exact size_eq exactE coh sub hslots p15 test15
  have p17 : Prefix (block B S) G m 1088 := extend_exact size_eq exactE coh sub hslots p16 test16
  have p18 : Prefix (block B S) G m 1152 := extend_exact size_eq exactE coh sub hslots p17 test17
  have p19 : Prefix (block B S) G m 1216 := extend_exact size_eq exactE coh sub hslots p18 test18
  have p20 : Prefix (block B S) G m 1280 := extend_exact size_eq exactE coh sub hslots p19 test19
  have p21 : Prefix (block B S) G m 1344 := extend_exact size_eq exactE coh sub hslots p20 test20
  have p22 : Prefix (block B S) G m 1408 := extend_exact size_eq exactE coh sub hslots p21 test21
  have p23 : Prefix (block B S) G m 1472 := extend_exact size_eq exactE coh sub hslots p22 test22
  have p24 : Prefix (block B S) G m 1536 := extend_exact size_eq exactE coh sub hslots p23 test23
  have p25 : Prefix (block B S) G m 1600 := extend_exact size_eq exactE coh sub hslots p24 test24
  have p26 : Prefix (block B S) G m 1664 := extend_exact size_eq exactE coh sub hslots p25 test25
  have p27 : Prefix (block B S) G m 1728 := extend_exact size_eq exactE coh sub hslots p26 test26
  have p28 : Prefix (block B S) G m 1792 := extend_exact size_eq exactE coh sub hslots p27 test27
  have p29 : Prefix (block B S) G m 1856 := extend_exact size_eq exactE coh sub hslots p28 test28
  have p30 : Prefix (block B S) G m 1920 := extend_exact size_eq exactE coh sub hslots p29 test29
  have p31 : Prefix (block B S) G m 1984 := extend_exact size_eq exactE coh sub hslots p30 test30
  have p32 : Prefix (block B S) G m 2048 := extend_exact size_eq exactE coh sub hslots p31 test31
  have p33 : Prefix (block B S) G m 2112 := extend_exact size_eq exactE coh sub hslots p32 test32
  have p34 : Prefix (block B S) G m 2176 := extend_exact size_eq exactE coh sub hslots p33 test33
  have p35 : Prefix (block B S) G m 2240 := extend_exact size_eq exactE coh sub hslots p34 test34
  have p36 : Prefix (block B S) G m 2304 := extend_exact size_eq exactE coh sub hslots p35 test35
  have p37 : Prefix (block B S) G m 2368 := extend_exact size_eq exactE coh sub hslots p36 test36
  have p38 : Prefix (block B S) G m 2432 := extend_exact size_eq exactE coh sub hslots p37 test37
  have p39 : Prefix (block B S) G m 2496 := extend_exact size_eq exactE coh sub hslots p38 test38
  have p40 : Prefix (block B S) G m 2560 := extend_exact size_eq exactE coh sub hslots p39 test39
  have p41 : Prefix (block B S) G m 2624 := extend_exact size_eq exactE coh sub hslots p40 test40
  have p42 : Prefix (block B S) G m 2688 := extend_exact size_eq exactE coh sub hslots p41 test41
  have p43 : Prefix (block B S) G m 2752 := extend_exact size_eq exactE coh sub hslots p42 test42
  have p44 : Prefix (block B S) G m 2816 := extend_exact size_eq exactE coh sub hslots p43 test43
  have p45 : Prefix (block B S) G m 2880 := extend_exact size_eq exactE coh sub hslots p44 test44
  have p46 : Prefix (block B S) G m 2944 := extend_exact size_eq exactE coh sub hslots p45 test45
  have p47 : Prefix (block B S) G m 3008 := extend_exact size_eq exactE coh sub hslots p46 test46
  have p48 : Prefix (block B S) G m 3072 := extend_exact size_eq exactE coh sub hslots p47 test47
  have p49 : Prefix (block B S) G m 3136 := extend_exact size_eq exactE coh sub hslots p48 test48
  have p50 : Prefix (block B S) G m 3200 := extend_exact size_eq exactE coh sub hslots p49 test49
  have p51 : Prefix (block B S) G m 3264 := extend_exact size_eq exactE coh sub hslots p50 test50
  have p52 : Prefix (block B S) G m 3328 := extend_exact size_eq exactE coh sub hslots p51 test51
  have p53 : Prefix (block B S) G m 3392 := extend_exact size_eq exactE coh sub hslots p52 test52
  have p54 : Prefix (block B S) G m 3456 := extend_exact size_eq exactE coh sub hslots p53 test53
  have p55 : Prefix (block B S) G m 3520 := extend_exact size_eq exactE coh sub hslots p54 test54
  have p56 : Prefix (block B S) G m 3584 := extend_exact size_eq exactE coh sub hslots p55 test55
  have p57 : Prefix (block B S) G m 3648 := extend_exact size_eq exactE coh sub hslots p56 test56
  have p58 : Prefix (block B S) G m 3712 := extend_exact size_eq exactE coh sub hslots p57 test57
  have p59 : Prefix (block B S) G m 3776 := extend_exact size_eq exactE coh sub hslots p58 test58
  have p60 : Prefix (block B S) G m 3840 := extend_exact size_eq exactE coh sub hslots p59 test59
  have p61 : Prefix (block B S) G m 3904 := extend_exact size_eq exactE coh sub hslots p60 test60
  have p62 : Prefix (block B S) G m 3968 := extend_exact size_eq exactE coh sub hslots p61 test61
  have p63 : Prefix (block B S) G m 4032 := extend_exact size_eq exactE coh sub hslots p62 test62
  have p64 : Prefix (block B S) G m 4096 := extend_exact size_eq exactE coh sub hslots p63 test63
  have p65 : Prefix (block B S) G m 4160 := extend_exact size_eq exactE coh sub hslots p64 test64
  have p66 : Prefix (block B S) G m 4224 := extend_exact size_eq exactE coh sub hslots p65 test65
  have p67 : Prefix (block B S) G m 4288 := extend_exact size_eq exactE coh sub hslots p66 test66
  have p68 : Prefix (block B S) G m 4352 := extend_exact size_eq exactE coh sub hslots p67 test67
  have p69 : Prefix (block B S) G m 4416 := extend_exact size_eq exactE coh sub hslots p68 test68
  have p70 : Prefix (block B S) G m 4480 := extend_exact size_eq exactE coh sub hslots p69 test69
  have p71 : Prefix (block B S) G m 4544 := extend_exact size_eq exactE coh sub hslots p70 test70
  have p72 : Prefix (block B S) G m 4608 := extend_exact size_eq exactE coh sub hslots p71 test71
  have p73 : Prefix (block B S) G m 4672 := extend_exact size_eq exactE coh sub hslots p72 test72
  have p74 : Prefix (block B S) G m 4736 := extend_exact size_eq exactE coh sub hslots p73 test73
  have p75 : Prefix (block B S) G m 4800 := extend_exact size_eq exactE coh sub hslots p74 test74
  have p76 : Prefix (block B S) G m 4864 := extend_exact size_eq exactE coh sub hslots p75 test75
  have p77 : Prefix (block B S) G m 4928 := extend_exact size_eq exactE coh sub hslots p76 test76
  have p78 : Prefix (block B S) G m 4992 := extend_exact size_eq exactE coh sub hslots p77 test77
  have p79 : Prefix (block B S) G m 5056 := extend_exact size_eq exactE coh sub hslots p78 test78
  have p80 : Prefix (block B S) G m 5120 := extend_exact size_eq exactE coh sub hslots p79 test79
  have p81 : Prefix (block B S) G m 5184 := extend_exact size_eq exactE coh sub hslots p80 test80
  have p82 : Prefix (block B S) G m 5248 := extend_exact size_eq exactE coh sub hslots p81 test81
  have p83 : Prefix (block B S) G m 5312 := extend_exact size_eq exactE coh sub hslots p82 test82
  have p84 : Prefix (block B S) G m 5376 := extend_exact size_eq exactE coh sub hslots p83 test83
  have p85 : Prefix (block B S) G m 5440 := extend_exact size_eq exactE coh sub hslots p84 test84
  have p86 : Prefix (block B S) G m 5504 := extend_exact size_eq exactE coh sub hslots p85 test85
  have p87 : Prefix (block B S) G m 5568 := extend_exact size_eq exactE coh sub hslots p86 test86
  have p88 : Prefix (block B S) G m 5632 := extend_exact size_eq exactE coh sub hslots p87 test87
  have p89 : Prefix (block B S) G m 5696 := extend_exact size_eq exactE coh sub hslots p88 test88
  have p90 : Prefix (block B S) G m 5760 := extend_exact size_eq exactE coh sub hslots p89 test89
  have p91 : Prefix (block B S) G m 5824 := extend_exact size_eq exactE coh sub hslots p90 test90
  have p92 : Prefix (block B S) G m 5888 := extend_exact size_eq exactE coh sub hslots p91 test91
  have p93 : Prefix (block B S) G m 5952 := extend_exact size_eq exactE coh sub hslots p92 test92
  have p94 : Prefix (block B S) G m 6016 := extend_exact size_eq exactE coh sub hslots p93 test93
  have p95 : Prefix (block B S) G m 6080 := extend_exact size_eq exactE coh sub hslots p94 test94
  have p96 : Prefix (block B S) G m 6144 := extend_exact size_eq exactE coh sub hslots p95 test95
  have p97 : Prefix (block B S) G m 6208 := extend_exact size_eq exactE coh sub hslots p96 test96
  have p98 : Prefix (block B S) G m 6272 := extend_exact size_eq exactE coh sub hslots p97 test97
  have p99 : Prefix (block B S) G m 6336 := extend_exact size_eq exactE coh sub hslots p98 test98
  have p100 : Prefix (block B S) G m 6400 := extend_exact size_eq exactE coh sub hslots p99 test99
  have p101 : Prefix (block B S) G m 6464 := extend_exact size_eq exactE coh sub hslots p100 test100
  have p102 : Prefix (block B S) G m 6528 := extend_exact size_eq exactE coh sub hslots p101 test101
  have p103 : Prefix (block B S) G m 6592 := extend_exact size_eq exactE coh sub hslots p102 test102
  have p104 : Prefix (block B S) G m 6656 := extend_exact size_eq exactE coh sub hslots p103 test103
  have p105 : Prefix (block B S) G m 6720 := extend_exact size_eq exactE coh sub hslots p104 test104
  have p106 : Prefix (block B S) G m 6784 := extend_exact size_eq exactE coh sub hslots p105 test105
  have p107 : Prefix (block B S) G m 6848 := extend_exact size_eq exactE coh sub hslots p106 test106
  have p108 : Prefix (block B S) G m 6912 := extend_exact size_eq exactE coh sub hslots p107 test107
  have p109 : Prefix (block B S) G m 6976 := extend_exact size_eq exactE coh sub hslots p108 test108
  have p110 : Prefix (block B S) G m 7040 := extend_exact size_eq exactE coh sub hslots p109 test109
  have p111 : Prefix (block B S) G m 7104 := extend_exact size_eq exactE coh sub hslots p110 test110
  have p112 : Prefix (block B S) G m 7168 := extend_exact size_eq exactE coh sub hslots p111 test111
  have p113 : Prefix (block B S) G m 7232 := extend_exact size_eq exactE coh sub hslots p112 test112
  have p114 : Prefix (block B S) G m 7296 := extend_exact size_eq exactE coh sub hslots p113 test113
  have p115 : Prefix (block B S) G m 7360 := extend_exact size_eq exactE coh sub hslots p114 test114
  have p116 : Prefix (block B S) G m 7424 := extend_exact size_eq exactE coh sub hslots p115 test115
  have p117 : Prefix (block B S) G m 7488 := extend_exact size_eq exactE coh sub hslots p116 test116
  have p118 : Prefix (block B S) G m 7552 := extend_exact size_eq exactE coh sub hslots p117 test117
  have p119 : Prefix (block B S) G m 7616 := extend_exact size_eq exactE coh sub hslots p118 test118
  have p120 : Prefix (block B S) G m 7680 := extend_exact size_eq exactE coh sub hslots p119 test119
  have p121 : Prefix (block B S) G m 7744 := extend_exact size_eq exactE coh sub hslots p120 test120
  have p122 : Prefix (block B S) G m 7808 := extend_exact size_eq exactE coh sub hslots p121 test121
  have p123 : Prefix (block B S) G m 7872 := extend_exact size_eq exactE coh sub hslots p122 test122
  have p124 : Prefix (block B S) G m 7936 := extend_exact size_eq exactE coh sub hslots p123 test123
  have p125 : Prefix (block B S) G m 8000 := extend_exact size_eq exactE coh sub hslots p124 test124
  have p126 : Prefix (block B S) G m 8064 := extend_exact size_eq exactE coh sub hslots p125 test125
  have p127 : Prefix (block B S) G m 8128 := extend_exact size_eq exactE coh sub hslots p126 test126
  have p128 : Prefix (block B S) G m 8192 := extend_exact size_eq exactE coh sub hslots p127 test127
  have p129 : Prefix (block B S) G m 8256 := extend_exact size_eq exactE coh sub hslots p128 test128
  have p130 : Prefix (block B S) G m 8320 := extend_exact size_eq exactE coh sub hslots p129 test129
  have p131 : Prefix (block B S) G m 8384 := extend_exact size_eq exactE coh sub hslots p130 test130
  have p132 : Prefix (block B S) G m 8448 := extend_exact size_eq exactE coh sub hslots p131 test131
  have p133 : Prefix (block B S) G m 8512 := extend_exact size_eq exactE coh sub hslots p132 test132
  have p134 : Prefix (block B S) G m 8576 := extend_exact size_eq exactE coh sub hslots p133 test133
  have p135 : Prefix (block B S) G m 8640 := extend_exact size_eq exactE coh sub hslots p134 test134
  have p136 : Prefix (block B S) G m 8704 := extend_exact size_eq exactE coh sub hslots p135 test135
  have p137 : Prefix (block B S) G m 8768 := extend_exact size_eq exactE coh sub hslots p136 test136
  have p138 : Prefix (block B S) G m 8832 := extend_exact size_eq exactE coh sub hslots p137 test137
  have p139 : Prefix (block B S) G m 8896 := extend_exact size_eq exactE coh sub hslots p138 test138
  have p140 : Prefix (block B S) G m 8960 := extend_exact size_eq exactE coh sub hslots p139 test139
  have p141 : Prefix (block B S) G m 9024 := extend_exact size_eq exactE coh sub hslots p140 test140
  have p142 : Prefix (block B S) G m 9088 := extend_exact size_eq exactE coh sub hslots p141 test141
  have p143 : Prefix (block B S) G m 9152 := extend_exact size_eq exactE coh sub hslots p142 test142
  have p144 : Prefix (block B S) G m 9216 := extend_exact size_eq exactE coh sub hslots p143 test143
  have p145 : Prefix (block B S) G m 9280 := extend_exact size_eq exactE coh sub hslots p144 test144
  have p146 : Prefix (block B S) G m 9344 := extend_exact size_eq exactE coh sub hslots p145 test145
  have p147 : Prefix (block B S) G m 9408 := extend_exact size_eq exactE coh sub hslots p146 test146
  have p148 : Prefix (block B S) G m 9472 := extend_exact size_eq exactE coh sub hslots p147 test147
  have p149 : Prefix (block B S) G m 9536 := extend_exact size_eq exactE coh sub hslots p148 test148
  have p150 : Prefix (block B S) G m 9600 := extend_exact size_eq exactE coh sub hslots p149 test149
  have p151 : Prefix (block B S) G m 9664 := extend_exact size_eq exactE coh sub hslots p150 test150
  have p152 : Prefix (block B S) G m 9728 := extend_exact size_eq exactE coh sub hslots p151 test151
  have p153 : Prefix (block B S) G m 9792 := extend_exact size_eq exactE coh sub hslots p152 test152
  have p154 : Prefix (block B S) G m 9856 := extend_exact size_eq exactE coh sub hslots p153 test153
  have p155 : Prefix (block B S) G m 9920 := extend_exact size_eq exactE coh sub hslots p154 test154
  have p156 : Prefix (block B S) G m 9984 := extend_exact size_eq exactE coh sub hslots p155 test155
  have p157 : Prefix (block B S) G m 10048 := extend_exact size_eq exactE coh sub hslots p156 test156
  have p158 : Prefix (block B S) G m 10112 := extend_exact size_eq exactE coh sub hslots p157 test157
  have p159 : Prefix (block B S) G m 10176 := extend_exact size_eq exactE coh sub hslots p158 test158
  have p160 : Prefix (block B S) G m 10240 := extend_exact size_eq exactE coh sub hslots p159 test159
  have p161 : Prefix (block B S) G m 10304 := extend_exact size_eq exactE coh sub hslots p160 test160
  have p162 : Prefix (block B S) G m 10368 := extend_exact size_eq exactE coh sub hslots p161 test161
  have p163 : Prefix (block B S) G m 10432 := extend_exact size_eq exactE coh sub hslots p162 test162
  have p164 : Prefix (block B S) G m 10496 := extend_exact size_eq exactE coh sub hslots p163 test163
  have p165 : Prefix (block B S) G m 10560 := extend_exact size_eq exactE coh sub hslots p164 test164
  have p166 : Prefix (block B S) G m 10624 := extend_exact size_eq exactE coh sub hslots p165 test165
  have p167 : Prefix (block B S) G m 10688 := extend_exact size_eq exactE coh sub hslots p166 test166
  have p168 : Prefix (block B S) G m 10752 := extend_exact size_eq exactE coh sub hslots p167 test167
  have p169 : Prefix (block B S) G m 10816 := extend_exact size_eq exactE coh sub hslots p168 test168
  have p170 : Prefix (block B S) G m 10880 := extend_exact size_eq exactE coh sub hslots p169 test169
  have p171 : Prefix (block B S) G m 10944 := extend_exact size_eq exactE coh sub hslots p170 test170
  have p172 : Prefix (block B S) G m 11008 := extend_exact size_eq exactE coh sub hslots p171 test171
  have p173 : Prefix (block B S) G m 11072 := extend_exact size_eq exactE coh sub hslots p172 test172
  have p174 : Prefix (block B S) G m 11136 := extend_exact size_eq exactE coh sub hslots p173 test173
  have p175 : Prefix (block B S) G m 11200 := extend_exact size_eq exactE coh sub hslots p174 test174
  have p176 : Prefix (block B S) G m 11264 := extend_exact size_eq exactE coh sub hslots p175 test175
  have p177 : Prefix (block B S) G m 11328 := extend_exact size_eq exactE coh sub hslots p176 test176
  have p178 : Prefix (block B S) G m 11392 := extend_exact size_eq exactE coh sub hslots p177 test177
  have p179 : Prefix (block B S) G m 11456 := extend_exact size_eq exactE coh sub hslots p178 test178
  have p180 : Prefix (block B S) G m 11520 := extend_exact size_eq exactE coh sub hslots p179 test179
  have p181 : Prefix (block B S) G m 11567 := extend_exact size_eq exactE coh sub hslots p180 test180
  exact p181 11566 (by decide)
theorem excluded_on_roster : DomainExcluded Fano2426Compact.compactRoster[0].1 Fano2426Compact.compactRoster[0].2 := by
  rw [literal_eq]
  exact excluded
#print excluded_on_roster
#print axioms excluded_on_roster
end ShanDenseSearch.Fano2426Cap012.F2426CapQ0
