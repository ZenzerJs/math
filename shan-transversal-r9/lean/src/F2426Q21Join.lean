import F2426Q21C0
import F2426Q21C1
import F2426Q21C2
import F2426Q21C3
import F2426Q21C4
import F2426Q21C5
import F2426Q21C6
import F2426Q21C7
import F2426Q21C8
import F2426Q21C9
import F2426Q21C10
import F2426Q21C11
import F2426Q21C12
import F2426Q21C13
import F2426Q21C14
import F2426Q21C15
import F2426Q21C16
import F2426Q21C17
import F2426Q21C18
import F2426Q21C19
import F2426Q21C20
import F2426Q21C21
import F2426Q21C22
import F2426Q21C23
import F2426Q21C24
import F2426Q21C25
import F2426Q21C26
import F2426Q21C27
import F2426Q21C28
import F2426Q21C29
import F2426Q21C30
import F2426Q21C31
import F2426Q21C32
import F2426Q21C33
import F2426Q21C34
import F2426Q21C35
import F2426Q21C36
import F2426Q21C37
import F2426Q21C38
import F2426Q21C39
import F2426Q21C40
import F2426Q21C41
import F2426Q21C42
import F2426Q21C43
import F2426Q21C44
import F2426Q21C45
import F2426Q21C46
import F2426Q21C47
import F2426Q21C48
import F2426Q21C49
import F2426Q21C50
import F2426Q21C51
import F2426Q21C52
import F2426Q21C53
import F2426Q21C54
import F2426Q21C55
import F2426Q21C56
import F2426Q21C57
import F2426Q21C58
import F2426Q21C59
import F2426Q21C60
import F2426Q21C61
import F2426Q21C62
import F2426Q21C63
import F2426Q21C64
import F2426Q21C65
import F2426Q21C66
import F2426Q21C67
import F2426Q21C68
import F2426Q21C69
import F2426Q21C70
import F2426Q21C71
import F2426Q21C72
import F2426Q21C73
import F2426Q21C74
import F2426Q21C75
import F2426Q21C76
import F2426Q21C77
import F2426Q21C78
import F2426Q21C79
import F2426Q21C80
import F2426Q21C81
import F2426Q21C82
import F2426Q21C83
import F2426Q21C84
import F2426Q21C85
import F2426Q21C86
import F2426Q21C87
import F2426Q21C88
import F2426Q21C89
import F2426Q21C90
import F2426Q21C91
import F2426Q21C92
import F2426Q21C93
import F2426Q21C94
import F2426Q21C95
import F2426Q21C96
import F2426Q21C97
import F2426Q21C98
import F2426Q21C99
import F2426Q21C100
import F2426Q21C101
import F2426Q21C102
import F2426Q21C103
import F2426Q21C104
import F2426Q21C105
import F2426Q21C106
import F2426Q21C107
import F2426Q21C108
import F2426Q21C109
namespace ShanDenseSearch.Fano2426Numeric.Q21
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem ordinal21 : DomainExcluded B S := by
  refine @physical_of_empty_dead B S (m 16770) ?_ (by decide +kernel)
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
  have pf143 : Prefix (block B S) G m 9152 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf142 pass142
  have pf144 : Prefix (block B S) G m 9216 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf143 pass143
  have pf145 : Prefix (block B S) G m 9280 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf144 pass144
  have pf146 : Prefix (block B S) G m 9344 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf145 pass145
  have pf147 : Prefix (block B S) G m 9408 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf146 pass146
  have pf148 : Prefix (block B S) G m 9472 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf147 pass147
  have pf149 : Prefix (block B S) G m 9536 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf148 pass148
  have pf150 : Prefix (block B S) G m 9600 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf149 pass149
  have pf151 : Prefix (block B S) G m 9664 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf150 pass150
  have pf152 : Prefix (block B S) G m 9728 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf151 pass151
  have pf153 : Prefix (block B S) G m 9792 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf152 pass152
  have pf154 : Prefix (block B S) G m 9856 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf153 pass153
  have pf155 : Prefix (block B S) G m 9920 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf154 pass154
  have pf156 : Prefix (block B S) G m 9984 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf155 pass155
  have pf157 : Prefix (block B S) G m 10048 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf156 pass156
  have pf158 : Prefix (block B S) G m 10112 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf157 pass157
  have pf159 : Prefix (block B S) G m 10176 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf158 pass158
  have pf160 : Prefix (block B S) G m 10240 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf159 pass159
  have pf161 : Prefix (block B S) G m 10304 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf160 pass160
  have pf162 : Prefix (block B S) G m 10368 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf161 pass161
  have pf163 : Prefix (block B S) G m 10432 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf162 pass162
  have pf164 : Prefix (block B S) G m 10496 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf163 pass163
  have pf165 : Prefix (block B S) G m 10560 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf164 pass164
  have pf166 : Prefix (block B S) G m 10624 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf165 pass165
  have pf167 : Prefix (block B S) G m 10688 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf166 pass166
  have pf168 : Prefix (block B S) G m 10752 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf167 pass167
  have pf169 : Prefix (block B S) G m 10816 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf168 pass168
  have pf170 : Prefix (block B S) G m 10880 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf169 pass169
  have pf171 : Prefix (block B S) G m 10944 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf170 pass170
  have pf172 : Prefix (block B S) G m 11008 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf171 pass171
  have pf173 : Prefix (block B S) G m 11072 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf172 pass172
  have pf174 : Prefix (block B S) G m 11136 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf173 pass173
  have pf175 : Prefix (block B S) G m 11200 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf174 pass174
  have pf176 : Prefix (block B S) G m 11264 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf175 pass175
  have pf177 : Prefix (block B S) G m 11328 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf176 pass176
  have pf178 : Prefix (block B S) G m 11392 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf177 pass177
  have pf179 : Prefix (block B S) G m 11456 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf178 pass178
  have pf180 : Prefix (block B S) G m 11520 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf179 pass179
  have pf181 : Prefix (block B S) G m 11584 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf180 pass180
  have pf182 : Prefix (block B S) G m 11648 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf181 pass181
  have pf183 : Prefix (block B S) G m 11712 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf182 pass182
  have pf184 : Prefix (block B S) G m 11776 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf183 pass183
  have pf185 : Prefix (block B S) G m 11840 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf184 pass184
  have pf186 : Prefix (block B S) G m 11904 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf185 pass185
  have pf187 : Prefix (block B S) G m 11968 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf186 pass186
  have pf188 : Prefix (block B S) G m 12032 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf187 pass187
  have pf189 : Prefix (block B S) G m 12096 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf188 pass188
  have pf190 : Prefix (block B S) G m 12160 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf189 pass189
  have pf191 : Prefix (block B S) G m 12224 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf190 pass190
  have pf192 : Prefix (block B S) G m 12288 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf191 pass191
  have pf193 : Prefix (block B S) G m 12352 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf192 pass192
  have pf194 : Prefix (block B S) G m 12416 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf193 pass193
  have pf195 : Prefix (block B S) G m 12480 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf194 pass194
  have pf196 : Prefix (block B S) G m 12544 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf195 pass195
  have pf197 : Prefix (block B S) G m 12608 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf196 pass196
  have pf198 : Prefix (block B S) G m 12672 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf197 pass197
  have pf199 : Prefix (block B S) G m 12736 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf198 pass198
  have pf200 : Prefix (block B S) G m 12800 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf199 pass199
  have pf201 : Prefix (block B S) G m 12864 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf200 pass200
  have pf202 : Prefix (block B S) G m 12928 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf201 pass201
  have pf203 : Prefix (block B S) G m 12992 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf202 pass202
  have pf204 : Prefix (block B S) G m 13056 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf203 pass203
  have pf205 : Prefix (block B S) G m 13120 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf204 pass204
  have pf206 : Prefix (block B S) G m 13184 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf205 pass205
  have pf207 : Prefix (block B S) G m 13248 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf206 pass206
  have pf208 : Prefix (block B S) G m 13312 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf207 pass207
  have pf209 : Prefix (block B S) G m 13376 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf208 pass208
  have pf210 : Prefix (block B S) G m 13440 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf209 pass209
  have pf211 : Prefix (block B S) G m 13504 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf210 pass210
  have pf212 : Prefix (block B S) G m 13568 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf211 pass211
  have pf213 : Prefix (block B S) G m 13632 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf212 pass212
  have pf214 : Prefix (block B S) G m 13696 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf213 pass213
  have pf215 : Prefix (block B S) G m 13760 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf214 pass214
  have pf216 : Prefix (block B S) G m 13824 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf215 pass215
  have pf217 : Prefix (block B S) G m 13888 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf216 pass216
  have pf218 : Prefix (block B S) G m 13952 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf217 pass217
  have pf219 : Prefix (block B S) G m 14016 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf218 pass218
  have pf220 : Prefix (block B S) G m 14080 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf219 pass219
  have pf221 : Prefix (block B S) G m 14144 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf220 pass220
  have pf222 : Prefix (block B S) G m 14208 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf221 pass221
  have pf223 : Prefix (block B S) G m 14272 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf222 pass222
  have pf224 : Prefix (block B S) G m 14336 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf223 pass223
  have pf225 : Prefix (block B S) G m 14400 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf224 pass224
  have pf226 : Prefix (block B S) G m 14464 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf225 pass225
  have pf227 : Prefix (block B S) G m 14528 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf226 pass226
  have pf228 : Prefix (block B S) G m 14592 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf227 pass227
  have pf229 : Prefix (block B S) G m 14656 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf228 pass228
  have pf230 : Prefix (block B S) G m 14720 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf229 pass229
  have pf231 : Prefix (block B S) G m 14784 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf230 pass230
  have pf232 : Prefix (block B S) G m 14848 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf231 pass231
  have pf233 : Prefix (block B S) G m 14912 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf232 pass232
  have pf234 : Prefix (block B S) G m 14976 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf233 pass233
  have pf235 : Prefix (block B S) G m 15040 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf234 pass234
  have pf236 : Prefix (block B S) G m 15104 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf235 pass235
  have pf237 : Prefix (block B S) G m 15168 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf236 pass236
  have pf238 : Prefix (block B S) G m 15232 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf237 pass237
  have pf239 : Prefix (block B S) G m 15296 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf238 pass238
  have pf240 : Prefix (block B S) G m 15360 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf239 pass239
  have pf241 : Prefix (block B S) G m 15424 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf240 pass240
  have pf242 : Prefix (block B S) G m 15488 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf241 pass241
  have pf243 : Prefix (block B S) G m 15552 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf242 pass242
  have pf244 : Prefix (block B S) G m 15616 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf243 pass243
  have pf245 : Prefix (block B S) G m 15680 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf244 pass244
  have pf246 : Prefix (block B S) G m 15744 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf245 pass245
  have pf247 : Prefix (block B S) G m 15808 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf246 pass246
  have pf248 : Prefix (block B S) G m 15872 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf247 pass247
  have pf249 : Prefix (block B S) G m 15936 :=
    Fano2424.Fast.extend (len:=64) eok coh sub hslots pf248 pass248
  have pf250 : Prefix (block B S) G m 15952 :=
    Fano2424.Fast.extend (len:=16) eok coh sub hslots pf249 pass249
  have pf251 : Prefix (block B S) G m 15968 :=
    Fano2424.Fast.extend (len:=16) eok coh sub hslots pf250 pass250
  have pf252 : Prefix (block B S) G m 15984 :=
    Fano2424.Fast.extend (len:=16) eok coh sub hslots pf251 pass251
  have pf253 : Prefix (block B S) G m 16000 :=
    Fano2424.Fast.extend (len:=16) eok coh sub hslots pf252 pass252
  have pf254 : Prefix (block B S) G m 16016 :=
    Fano2424.Fast.extend (len:=16) eok coh sub hslots pf253 pass253
  have pf255 : Prefix (block B S) G m 16032 :=
    Fano2424.Fast.extend (len:=16) eok coh sub hslots pf254 pass254
  have pf256 : Prefix (block B S) G m 16048 :=
    Fano2424.Fast.extend (len:=16) eok coh sub hslots pf255 pass255
  have pf257 : Prefix (block B S) G m 16064 :=
    Fano2424.Fast.extend (len:=16) eok coh sub hslots pf256 pass256
  have pf258 : Prefix (block B S) G m 16080 :=
    Fano2424.Fast.extend (len:=16) eok coh sub hslots pf257 pass257
  have pf259 : Prefix (block B S) G m 16096 :=
    Fano2424.Fast.extend (len:=16) eok coh sub hslots pf258 pass258
  have pf260 : Prefix (block B S) G m 16112 :=
    Fano2424.Fast.extend (len:=16) eok coh sub hslots pf259 pass259
  have pf261 : Prefix (block B S) G m 16128 :=
    Fano2424.Fast.extend (len:=16) eok coh sub hslots pf260 pass260
  have pf262 : Prefix (block B S) G m 16144 :=
    Fano2424.Fast.extend (len:=16) eok coh sub hslots pf261 pass261
  have pf263 : Prefix (block B S) G m 16160 :=
    Fano2424.Fast.extend (len:=16) eok coh sub hslots pf262 pass262
  have pf264 : Prefix (block B S) G m 16176 :=
    Fano2424.Fast.extend (len:=16) eok coh sub hslots pf263 pass263
  have pf265 : Prefix (block B S) G m 16192 :=
    Fano2424.Fast.extend (len:=16) eok coh sub hslots pf264 pass264
  have pf266 : Prefix (block B S) G m 16208 :=
    Fano2424.Fast.extend (len:=16) eok coh sub hslots pf265 pass265
  have pf267 : Prefix (block B S) G m 16224 :=
    Fano2424.Fast.extend (len:=16) eok coh sub hslots pf266 pass266
  have pf268 : Prefix (block B S) G m 16240 :=
    Fano2424.Fast.extend (len:=16) eok coh sub hslots pf267 pass267
  have pf269 : Prefix (block B S) G m 16256 :=
    Fano2424.Fast.extend (len:=16) eok coh sub hslots pf268 pass268
  have pf270 : Prefix (block B S) G m 16272 :=
    Fano2424.Fast.extend (len:=16) eok coh sub hslots pf269 pass269
  have pf271 : Prefix (block B S) G m 16288 :=
    Fano2424.Fast.extend (len:=16) eok coh sub hslots pf270 pass270
  have pf272 : Prefix (block B S) G m 16304 :=
    Fano2424.Fast.extend (len:=16) eok coh sub hslots pf271 pass271
  have pf273 : Prefix (block B S) G m 16320 :=
    Fano2424.Fast.extend (len:=16) eok coh sub hslots pf272 pass272
  have pf274 : Prefix (block B S) G m 16336 :=
    Fano2424.Fast.extend (len:=16) eok coh sub hslots pf273 pass273
  have pf275 : Prefix (block B S) G m 16352 :=
    Fano2424.Fast.extend (len:=16) eok coh sub hslots pf274 pass274
  have pf276 : Prefix (block B S) G m 16368 :=
    Fano2424.Fast.extend (len:=16) eok coh sub hslots pf275 pass275
  have pf277 : Prefix (block B S) G m 16384 :=
    Fano2424.Fast.extend (len:=16) eok coh sub hslots pf276 pass276
  have pf278 : Prefix (block B S) G m 16400 :=
    Fano2424.Fast.extend (len:=16) eok coh sub hslots pf277 pass277
  have pf279 : Prefix (block B S) G m 16416 :=
    Fano2424.Fast.extend (len:=16) eok coh sub hslots pf278 pass278
  have pf280 : Prefix (block B S) G m 16432 :=
    Fano2424.Fast.extend (len:=16) eok coh sub hslots pf279 pass279
  have pf281 : Prefix (block B S) G m 16448 :=
    Fano2424.Fast.extend (len:=16) eok coh sub hslots pf280 pass280
  have pf282 : Prefix (block B S) G m 16464 :=
    Fano2424.Fast.extend (len:=16) eok coh sub hslots pf281 pass281
  have pf283 : Prefix (block B S) G m 16480 :=
    Fano2424.Fast.extend (len:=16) eok coh sub hslots pf282 pass282
  have pf284 : Prefix (block B S) G m 16496 :=
    Fano2424.Fast.extend (len:=16) eok coh sub hslots pf283 pass283
  have pf285 : Prefix (block B S) G m 16512 :=
    Fano2424.Fast.extend (len:=16) eok coh sub hslots pf284 pass284
  have pf286 : Prefix (block B S) G m 16528 :=
    Fano2424.Fast.extend (len:=16) eok coh sub hslots pf285 pass285
  have pf287 : Prefix (block B S) G m 16544 :=
    Fano2424.Fast.extend (len:=16) eok coh sub hslots pf286 pass286
  have pf288 : Prefix (block B S) G m 16560 :=
    Fano2424.Fast.extend (len:=16) eok coh sub hslots pf287 pass287
  have pf289 : Prefix (block B S) G m 16576 :=
    Fano2424.Fast.extend (len:=16) eok coh sub hslots pf288 pass288
  have pf290 : Prefix (block B S) G m 16592 :=
    Fano2424.Fast.extend (len:=16) eok coh sub hslots pf289 pass289
  have pf291 : Prefix (block B S) G m 16608 :=
    Fano2424.Fast.extend (len:=16) eok coh sub hslots pf290 pass290
  have pf292 : Prefix (block B S) G m 16624 :=
    Fano2424.Fast.extend (len:=16) eok coh sub hslots pf291 pass291
  have pf293 : Prefix (block B S) G m 16640 :=
    Fano2424.Fast.extend (len:=16) eok coh sub hslots pf292 pass292
  have pf294 : Prefix (block B S) G m 16656 :=
    Fano2424.Fast.extend (len:=16) eok coh sub hslots pf293 pass293
  have pf295 : Prefix (block B S) G m 16672 :=
    Fano2424.Fast.extend (len:=16) eok coh sub hslots pf294 pass294
  have pf296 : Prefix (block B S) G m 16688 :=
    Fano2424.Fast.extend (len:=16) eok coh sub hslots pf295 pass295
  have pf297 : Prefix (block B S) G m 16704 :=
    Fano2424.Fast.extend (len:=16) eok coh sub hslots pf296 pass296
  have pf298 : Prefix (block B S) G m 16720 :=
    Fano2424.Fast.extend (len:=16) eok coh sub hslots pf297 pass297
  have pf299 : Prefix (block B S) G m 16736 :=
    Fano2424.Fast.extend (len:=16) eok coh sub hslots pf298 pass298
  have pf300 : Prefix (block B S) G m 16752 :=
    Fano2424.Fast.extend (len:=16) eok coh sub hslots pf299 pass299
  have pf301 : Prefix (block B S) G m 16768 :=
    Fano2424.Fast.extend (len:=16) eok coh sub hslots pf300 pass300
  have pf302 : Prefix (block B S) G m 16771 :=
    Fano2424.Fast.extend (len:=3) eok coh sub hslots pf301 pass301
  exact pf302 16770 (by decide)
theorem ordinal21_matches_roster :
    Fano2426Compact.compactRoster[21] = (B,S) := by decide +kernel

theorem ordinal21_on_compact_roster :
    DomainExcluded Fano2426Compact.compactRoster[21].1 Fano2426Compact.compactRoster[21].2 := by
  rw [ordinal21_matches_roster]
  exact ordinal21

#print axioms ordinal21_matches_roster
#print ordinal21_on_compact_roster
#print axioms ordinal21_on_compact_roster
end ShanDenseSearch.Fano2426Numeric.Q21
