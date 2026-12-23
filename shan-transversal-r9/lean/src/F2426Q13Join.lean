import F2426Q13C0
import F2426Q13C1
import F2426Q13C2
import F2426Q13C3
import F2426Q13C4
import F2426Q13C5
import F2426Q13C6
import F2426Q13C7
import F2426Q13C8
import F2426Q13C9
import F2426Q13C10
import F2426Q13C11
import F2426Q13C12
import F2426Q13C13
import F2426Q13C14
import F2426Q13C15
import F2426Q13C16
import F2426Q13C17
import F2426Q13C18
import F2426Q13C19
import F2426Q13C20
import F2426Q13C21
import F2426Q13C22
import F2426Q13C23
import F2426Q13C24
import F2426Q13C25
import F2426Q13C26
import F2426Q13C27
import F2426Q13C28
import F2426Q13C29
import F2426Q13C30
import F2426Q13C31
import F2426Q13C32
import F2426Q13C33
import F2426Q13C34
import F2426Q13C35
import F2426Q13C36
import F2426Q13C37
import F2426Q13C38
import F2426Q13C39
import F2426Q13C40
import F2426Q13C41
import F2426Q13C42
import F2426Q13C43
import F2426Q13C44
import F2426Q13C45
import F2426Q13C46
import F2426Q13C47
namespace ShanDenseSearch.Fano2426Numeric.Q13
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem ordinal13 : DomainExcluded B S := by
  refine @physical_of_empty_dead B S (m 9104) ?_ (by decide +kernel)
  intro G coh sub hslots
  have pf0 : Prefix (block B S) G m 0 := by intro j hj; omega
  have pf1 : Prefix (block B S) G m 64 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf0 pass0
  have pf2 : Prefix (block B S) G m 128 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf1 pass1
  have pf3 : Prefix (block B S) G m 192 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf2 pass2
  have pf4 : Prefix (block B S) G m 256 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf3 pass3
  have pf5 : Prefix (block B S) G m 320 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf4 pass4
  have pf6 : Prefix (block B S) G m 384 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf5 pass5
  have pf7 : Prefix (block B S) G m 448 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf6 pass6
  have pf8 : Prefix (block B S) G m 512 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf7 pass7
  have pf9 : Prefix (block B S) G m 576 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf8 pass8
  have pf10 : Prefix (block B S) G m 640 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf9 pass9
  have pf11 : Prefix (block B S) G m 704 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf10 pass10
  have pf12 : Prefix (block B S) G m 768 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf11 pass11
  have pf13 : Prefix (block B S) G m 832 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf12 pass12
  have pf14 : Prefix (block B S) G m 896 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf13 pass13
  have pf15 : Prefix (block B S) G m 960 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf14 pass14
  have pf16 : Prefix (block B S) G m 1024 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf15 pass15
  have pf17 : Prefix (block B S) G m 1088 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf16 pass16
  have pf18 : Prefix (block B S) G m 1152 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf17 pass17
  have pf19 : Prefix (block B S) G m 1216 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf18 pass18
  have pf20 : Prefix (block B S) G m 1280 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf19 pass19
  have pf21 : Prefix (block B S) G m 1344 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf20 pass20
  have pf22 : Prefix (block B S) G m 1408 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf21 pass21
  have pf23 : Prefix (block B S) G m 1472 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf22 pass22
  have pf24 : Prefix (block B S) G m 1536 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf23 pass23
  have pf25 : Prefix (block B S) G m 1600 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf24 pass24
  have pf26 : Prefix (block B S) G m 1664 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf25 pass25
  have pf27 : Prefix (block B S) G m 1728 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf26 pass26
  have pf28 : Prefix (block B S) G m 1792 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf27 pass27
  have pf29 : Prefix (block B S) G m 1856 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf28 pass28
  have pf30 : Prefix (block B S) G m 1920 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf29 pass29
  have pf31 : Prefix (block B S) G m 1984 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf30 pass30
  have pf32 : Prefix (block B S) G m 2048 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf31 pass31
  have pf33 : Prefix (block B S) G m 2112 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf32 pass32
  have pf34 : Prefix (block B S) G m 2176 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf33 pass33
  have pf35 : Prefix (block B S) G m 2240 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf34 pass34
  have pf36 : Prefix (block B S) G m 2304 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf35 pass35
  have pf37 : Prefix (block B S) G m 2368 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf36 pass36
  have pf38 : Prefix (block B S) G m 2432 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf37 pass37
  have pf39 : Prefix (block B S) G m 2496 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf38 pass38
  have pf40 : Prefix (block B S) G m 2560 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf39 pass39
  have pf41 : Prefix (block B S) G m 2624 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf40 pass40
  have pf42 : Prefix (block B S) G m 2688 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf41 pass41
  have pf43 : Prefix (block B S) G m 2752 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf42 pass42
  have pf44 : Prefix (block B S) G m 2816 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf43 pass43
  have pf45 : Prefix (block B S) G m 2880 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf44 pass44
  have pf46 : Prefix (block B S) G m 2944 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf45 pass45
  have pf47 : Prefix (block B S) G m 3008 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf46 pass46
  have pf48 : Prefix (block B S) G m 3072 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf47 pass47
  have pf49 : Prefix (block B S) G m 3136 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf48 pass48
  have pf50 : Prefix (block B S) G m 3200 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf49 pass49
  have pf51 : Prefix (block B S) G m 3264 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf50 pass50
  have pf52 : Prefix (block B S) G m 3328 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf51 pass51
  have pf53 : Prefix (block B S) G m 3392 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf52 pass52
  have pf54 : Prefix (block B S) G m 3456 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf53 pass53
  have pf55 : Prefix (block B S) G m 3520 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf54 pass54
  have pf56 : Prefix (block B S) G m 3584 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf55 pass55
  have pf57 : Prefix (block B S) G m 3648 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf56 pass56
  have pf58 : Prefix (block B S) G m 3712 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf57 pass57
  have pf59 : Prefix (block B S) G m 3776 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf58 pass58
  have pf60 : Prefix (block B S) G m 3840 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf59 pass59
  have pf61 : Prefix (block B S) G m 3904 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf60 pass60
  have pf62 : Prefix (block B S) G m 3968 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf61 pass61
  have pf63 : Prefix (block B S) G m 4032 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf62 pass62
  have pf64 : Prefix (block B S) G m 4096 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf63 pass63
  have pf65 : Prefix (block B S) G m 4160 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf64 pass64
  have pf66 : Prefix (block B S) G m 4224 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf65 pass65
  have pf67 : Prefix (block B S) G m 4288 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf66 pass66
  have pf68 : Prefix (block B S) G m 4352 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf67 pass67
  have pf69 : Prefix (block B S) G m 4416 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf68 pass68
  have pf70 : Prefix (block B S) G m 4480 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf69 pass69
  have pf71 : Prefix (block B S) G m 4544 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf70 pass70
  have pf72 : Prefix (block B S) G m 4608 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf71 pass71
  have pf73 : Prefix (block B S) G m 4672 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf72 pass72
  have pf74 : Prefix (block B S) G m 4736 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf73 pass73
  have pf75 : Prefix (block B S) G m 4800 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf74 pass74
  have pf76 : Prefix (block B S) G m 4864 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf75 pass75
  have pf77 : Prefix (block B S) G m 4928 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf76 pass76
  have pf78 : Prefix (block B S) G m 4992 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf77 pass77
  have pf79 : Prefix (block B S) G m 5056 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf78 pass78
  have pf80 : Prefix (block B S) G m 5120 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf79 pass79
  have pf81 : Prefix (block B S) G m 5184 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf80 pass80
  have pf82 : Prefix (block B S) G m 5248 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf81 pass81
  have pf83 : Prefix (block B S) G m 5312 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf82 pass82
  have pf84 : Prefix (block B S) G m 5376 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf83 pass83
  have pf85 : Prefix (block B S) G m 5440 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf84 pass84
  have pf86 : Prefix (block B S) G m 5504 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf85 pass85
  have pf87 : Prefix (block B S) G m 5568 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf86 pass86
  have pf88 : Prefix (block B S) G m 5632 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf87 pass87
  have pf89 : Prefix (block B S) G m 5696 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf88 pass88
  have pf90 : Prefix (block B S) G m 5760 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf89 pass89
  have pf91 : Prefix (block B S) G m 5824 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf90 pass90
  have pf92 : Prefix (block B S) G m 5888 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf91 pass91
  have pf93 : Prefix (block B S) G m 5952 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf92 pass92
  have pf94 : Prefix (block B S) G m 6016 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf93 pass93
  have pf95 : Prefix (block B S) G m 6080 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf94 pass94
  have pf96 : Prefix (block B S) G m 6144 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf95 pass95
  have pf97 : Prefix (block B S) G m 6208 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf96 pass96
  have pf98 : Prefix (block B S) G m 6272 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf97 pass97
  have pf99 : Prefix (block B S) G m 6336 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf98 pass98
  have pf100 : Prefix (block B S) G m 6400 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf99 pass99
  have pf101 : Prefix (block B S) G m 6464 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf100 pass100
  have pf102 : Prefix (block B S) G m 6528 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf101 pass101
  have pf103 : Prefix (block B S) G m 6592 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf102 pass102
  have pf104 : Prefix (block B S) G m 6656 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf103 pass103
  have pf105 : Prefix (block B S) G m 6720 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf104 pass104
  have pf106 : Prefix (block B S) G m 6784 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf105 pass105
  have pf107 : Prefix (block B S) G m 6848 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf106 pass106
  have pf108 : Prefix (block B S) G m 6912 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf107 pass107
  have pf109 : Prefix (block B S) G m 6976 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf108 pass108
  have pf110 : Prefix (block B S) G m 7040 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf109 pass109
  have pf111 : Prefix (block B S) G m 7104 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf110 pass110
  have pf112 : Prefix (block B S) G m 7168 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf111 pass111
  have pf113 : Prefix (block B S) G m 7232 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf112 pass112
  have pf114 : Prefix (block B S) G m 7296 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf113 pass113
  have pf115 : Prefix (block B S) G m 7360 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf114 pass114
  have pf116 : Prefix (block B S) G m 7424 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf115 pass115
  have pf117 : Prefix (block B S) G m 7488 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf116 pass116
  have pf118 : Prefix (block B S) G m 7552 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf117 pass117
  have pf119 : Prefix (block B S) G m 7616 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf118 pass118
  have pf120 : Prefix (block B S) G m 7680 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf119 pass119
  have pf121 : Prefix (block B S) G m 7744 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf120 pass120
  have pf122 : Prefix (block B S) G m 7808 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf121 pass121
  have pf123 : Prefix (block B S) G m 7872 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf122 pass122
  have pf124 : Prefix (block B S) G m 7936 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf123 pass123
  have pf125 : Prefix (block B S) G m 8000 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf124 pass124
  have pf126 : Prefix (block B S) G m 8064 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf125 pass125
  have pf127 : Prefix (block B S) G m 8128 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf126 pass126
  have pf128 : Prefix (block B S) G m 8192 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf127 pass127
  have pf129 : Prefix (block B S) G m 8256 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf128 pass128
  have pf130 : Prefix (block B S) G m 8320 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf129 pass129
  have pf131 : Prefix (block B S) G m 8384 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf130 pass130
  have pf132 : Prefix (block B S) G m 8448 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf131 pass131
  have pf133 : Prefix (block B S) G m 8512 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf132 pass132
  have pf134 : Prefix (block B S) G m 8576 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf133 pass133
  have pf135 : Prefix (block B S) G m 8640 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf134 pass134
  have pf136 : Prefix (block B S) G m 8704 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf135 pass135
  have pf137 : Prefix (block B S) G m 8768 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf136 pass136
  have pf138 : Prefix (block B S) G m 8832 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf137 pass137
  have pf139 : Prefix (block B S) G m 8896 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf138 pass138
  have pf140 : Prefix (block B S) G m 8960 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf139 pass139
  have pf141 : Prefix (block B S) G m 9024 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf140 pass140
  have pf142 : Prefix (block B S) G m 9088 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf141 pass141
  have pf143 : Prefix (block B S) G m 9105 :=
    Fano2424.Fast.extend (len:=17) eok coh sub hslots pf142 pass142
  exact pf143 9104 (by decide)
theorem ordinal13_matches_roster :
    Fano2426Compact.compactRoster[13] = (B,S) := by decide +kernel

theorem ordinal13_on_compact_roster :
    DomainExcluded Fano2426Compact.compactRoster[13].1 Fano2426Compact.compactRoster[13].2 := by
  rw [ordinal13_matches_roster]
  exact ordinal13

#print axioms ordinal13_matches_roster
#print ordinal13_on_compact_roster
#print axioms ordinal13_on_compact_roster
end ShanDenseSearch.Fano2426Numeric.Q13
