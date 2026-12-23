import F2526R1A2C0
import F2526R1A2C1
import F2526R1A2C2
import F2526R1A2C3
import F2526R1A2C4
import F2526R1A2C5
import F2526R1A2C6
import F2526R1A2C7
import F2526R1A2C8
import F2526R1A2C9
import F2526R1A2C10
import F2526R1A2C11
import F2526R1A2C12
import F2526R1A2C13
import F2526R1A2C14
import F2526R1A2C15
import F2526R1A2C16
import F2526R1A2C17
import F2526R1A2C18
import F2526R1A2C19
import F2526R1A2C20
import F2526R1A2C21
import F2526R1A2C22
import F2526R1A2C23
import F2526R1A2C24
import F2526R1A2C25
import F2526R1A2C26
import F2526R1A2C27
import F2526R1A2C28
import F2526R1A2C29
import F2526R1A2C30
import F2526R1A2C31
import F2526R1A2C32
import F2526R1A2C33
import F2526R1A2C34
import F2526R1A2C35
import F2526R1A2C36
import F2526R1A2C37
import F2526R1A2C38
import F2526R1A2C39
import F2526R1A2C40
import F2526R1A2C41
import F2526R1A2C42
import F2526R1A2C43
import F2526R1A2C44
import F2526R1A2C45
import F2526R1A2C46
import F2526R1A2C47
import F2526R1A2C48
import F2526R1A2C49
import F2526R1A2C50
import F2526R1A2C51
import F2526R1A2C52
import F2526R1A2C53
import F2526R1A2C54
import F2526R1A2C55
import F2526R1A2C56
import F2526R1A2C57
import F2526R1A2C58
import F2526R1A2C59
import F2526R1A2C60
import F2526R1A2C61
import F2526R1A2C62
import F2526R1A2C63
import F2526R1A2C64
import F2526R1A2C65
import F2526R1A2C66
import F2526R1A2C67
import F2526R1A2C68
import F2526R1A2C69
import F2526R1A2C70
import F2526R1A2C71
import F2526R1A2C72
import F2526R1A2C73
import F2526R1A2C74
import F2526R1A2C75
import F2526R1A2C76
import F2526R1A2C77
import F2526R1A2C78
import F2526R1A2C79
import F2526R1A2C80
import F2526R1A2C81
import F2526R1A2C82
import F2526R1A2C83
import F2526R1A2C84
import F2526R1A2C85
import F2526R1A2C86
import F2526R1A2C87
import F2526R1A2C88
import F2526R1A2C89
import F2526R1A2C90
import F2526R1A2C91
import F2526R1A2C92
import F2526R1A2C93
import F2526R1A2C94
import F2526R1A2C95
import F2526R1A2C96
import F2526R1A2C97
import F2526R1A2C98
import F2526R1A2C99
import F2526R1A2C100
import F2526R1A2C101
import F2526R1A2C102
import F2526R1A2C103
import F2526R1A2C104
import F2526R1A2C105
import F2526R1A2C106
import F2526R1A2C107
import F2526R1A2C108
import F2526R1A2C109
import F2526R1A2C110
import F2526R1A2C111
import F2526R1A2C112
import F2526R1A2C113
import F2526R1A2C114
import F2526R1A2C115
import F2526R1A2C116
import F2526R1A2C117
import F2526R1A2C118
import F2526R1A2C119
import F2526R1A2C120
import F2526R1A2C121
import F2526R1A2C122
import F2526R1A2C123
import F2526R1A2C124
import F2526R1A2C125
import F2526R1A2C126
import F2526R1A2C127
import F2526R1A2C128
import F2526R1A2C129
import F2526R1A2C130
import F2526R1A2C131
import F2526R1A2C132
import F2526R1A2C133
import F2526R1A2C134
import F2526R1A2C135
import F2526R1A2C136
import F2526R1A2C137
import F2526R1A2C138
import F2526R1A2C139
import F2526R1A2C140
import F2526R1A2C141
import F2526R1A2C142
import F2526R1A2C143
import F2526R1A2C144
import F2526R1A2C145
import F2526R1A2C146
import F2526R1A2C147
import F2526R1A2C148
import F2526R1A2C149
namespace ShanDenseSearch.Fano2526.F2526R1A2
open ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
open ShanDenseSearch.Fano13
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem excluded {H : List Mask} (coh : Coherent 4 H) (hits : Hits B S H) (sub : ShanDenseSearch.Fano2424.seed ⊆ H) : False := by
  have hElig := h7_physical hits
  have h0 : Prefix (block B S) H m 0 := by intro j hj; omega
  have h1 : Prefix (block B S) H m 48 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h0 pass0
  have h2 : Prefix (block B S) H m 96 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h1 pass1
  have h3 : Prefix (block B S) H m 144 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h2 pass2
  have h4 : Prefix (block B S) H m 192 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h3 pass3
  have h5 : Prefix (block B S) H m 240 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h4 pass4
  have h6 : Prefix (block B S) H m 288 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h5 pass5
  have h7 : Prefix (block B S) H m 336 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h6 pass6
  have h8 : Prefix (block B S) H m 384 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h7 pass7
  have h9 : Prefix (block B S) H m 432 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h8 pass8
  have h10 : Prefix (block B S) H m 480 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h9 pass9
  have h11 : Prefix (block B S) H m 528 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h10 pass10
  have h12 : Prefix (block B S) H m 576 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h11 pass11
  have h13 : Prefix (block B S) H m 624 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h12 pass12
  have h14 : Prefix (block B S) H m 672 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h13 pass13
  have h15 : Prefix (block B S) H m 720 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h14 pass14
  have h16 : Prefix (block B S) H m 768 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h15 pass15
  have h17 : Prefix (block B S) H m 816 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h16 pass16
  have h18 : Prefix (block B S) H m 864 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h17 pass17
  have h19 : Prefix (block B S) H m 912 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h18 pass18
  have h20 : Prefix (block B S) H m 960 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h19 pass19
  have h21 : Prefix (block B S) H m 1008 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h20 pass20
  have h22 : Prefix (block B S) H m 1056 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h21 pass21
  have h23 : Prefix (block B S) H m 1104 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h22 pass22
  have h24 : Prefix (block B S) H m 1152 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h23 pass23
  have h25 : Prefix (block B S) H m 1200 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h24 pass24
  have h26 : Prefix (block B S) H m 1248 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h25 pass25
  have h27 : Prefix (block B S) H m 1296 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h26 pass26
  have h28 : Prefix (block B S) H m 1344 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h27 pass27
  have h29 : Prefix (block B S) H m 1392 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h28 pass28
  have h30 : Prefix (block B S) H m 1440 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h29 pass29
  have h31 : Prefix (block B S) H m 1488 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h30 pass30
  have h32 : Prefix (block B S) H m 1536 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h31 pass31
  have h33 : Prefix (block B S) H m 1584 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h32 pass32
  have h34 : Prefix (block B S) H m 1632 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h33 pass33
  have h35 : Prefix (block B S) H m 1680 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h34 pass34
  have h36 : Prefix (block B S) H m 1728 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h35 pass35
  have h37 : Prefix (block B S) H m 1776 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h36 pass36
  have h38 : Prefix (block B S) H m 1824 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h37 pass37
  have h39 : Prefix (block B S) H m 1872 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h38 pass38
  have h40 : Prefix (block B S) H m 1920 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h39 pass39
  have h41 : Prefix (block B S) H m 1968 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h40 pass40
  have h42 : Prefix (block B S) H m 2016 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h41 pass41
  have h43 : Prefix (block B S) H m 2064 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h42 pass42
  have h44 : Prefix (block B S) H m 2112 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h43 pass43
  have h45 : Prefix (block B S) H m 2160 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h44 pass44
  have h46 : Prefix (block B S) H m 2208 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h45 pass45
  have h47 : Prefix (block B S) H m 2256 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h46 pass46
  have h48 : Prefix (block B S) H m 2304 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h47 pass47
  have h49 : Prefix (block B S) H m 2352 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h48 pass48
  have h50 : Prefix (block B S) H m 2400 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h49 pass49
  have h51 : Prefix (block B S) H m 2448 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h50 pass50
  have h52 : Prefix (block B S) H m 2496 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h51 pass51
  have h53 : Prefix (block B S) H m 2544 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h52 pass52
  have h54 : Prefix (block B S) H m 2592 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h53 pass53
  have h55 : Prefix (block B S) H m 2640 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h54 pass54
  have h56 : Prefix (block B S) H m 2688 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h55 pass55
  have h57 : Prefix (block B S) H m 2736 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h56 pass56
  have h58 : Prefix (block B S) H m 2784 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h57 pass57
  have h59 : Prefix (block B S) H m 2832 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h58 pass58
  have h60 : Prefix (block B S) H m 2880 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h59 pass59
  have h61 : Prefix (block B S) H m 2928 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h60 pass60
  have h62 : Prefix (block B S) H m 2976 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h61 pass61
  have h63 : Prefix (block B S) H m 3024 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h62 pass62
  have h64 : Prefix (block B S) H m 3072 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h63 pass63
  have h65 : Prefix (block B S) H m 3120 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h64 pass64
  have h66 : Prefix (block B S) H m 3168 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h65 pass65
  have h67 : Prefix (block B S) H m 3216 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h66 pass66
  have h68 : Prefix (block B S) H m 3264 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h67 pass67
  have h69 : Prefix (block B S) H m 3312 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h68 pass68
  have h70 : Prefix (block B S) H m 3360 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h69 pass69
  have h71 : Prefix (block B S) H m 3408 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h70 pass70
  have h72 : Prefix (block B S) H m 3456 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h71 pass71
  have h73 : Prefix (block B S) H m 3504 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h72 pass72
  have h74 : Prefix (block B S) H m 3552 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h73 pass73
  have h75 : Prefix (block B S) H m 3600 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h74 pass74
  have h76 : Prefix (block B S) H m 3648 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h75 pass75
  have h77 : Prefix (block B S) H m 3696 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h76 pass76
  have h78 : Prefix (block B S) H m 3744 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h77 pass77
  have h79 : Prefix (block B S) H m 3792 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h78 pass78
  have h80 : Prefix (block B S) H m 3840 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h79 pass79
  have h81 : Prefix (block B S) H m 3888 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h80 pass80
  have h82 : Prefix (block B S) H m 3936 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h81 pass81
  have h83 : Prefix (block B S) H m 3984 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h82 pass82
  have h84 : Prefix (block B S) H m 4032 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h83 pass83
  have h85 : Prefix (block B S) H m 4080 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h84 pass84
  have h86 : Prefix (block B S) H m 4128 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h85 pass85
  have h87 : Prefix (block B S) H m 4176 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h86 pass86
  have h88 : Prefix (block B S) H m 4224 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h87 pass87
  have h89 : Prefix (block B S) H m 4272 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h88 pass88
  have h90 : Prefix (block B S) H m 4320 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h89 pass89
  have h91 : Prefix (block B S) H m 4368 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h90 pass90
  have h92 : Prefix (block B S) H m 4416 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h91 pass91
  have h93 : Prefix (block B S) H m 4464 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h92 pass92
  have h94 : Prefix (block B S) H m 4512 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h93 pass93
  have h95 : Prefix (block B S) H m 4560 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h94 pass94
  have h96 : Prefix (block B S) H m 4608 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h95 pass95
  have h97 : Prefix (block B S) H m 4656 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h96 pass96
  have h98 : Prefix (block B S) H m 4704 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h97 pass97
  have h99 : Prefix (block B S) H m 4752 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h98 pass98
  have h100 : Prefix (block B S) H m 4800 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h99 pass99
  have h101 : Prefix (block B S) H m 4848 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h100 pass100
  have h102 : Prefix (block B S) H m 4896 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h101 pass101
  have h103 : Prefix (block B S) H m 4944 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h102 pass102
  have h104 : Prefix (block B S) H m 4992 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h103 pass103
  have h105 : Prefix (block B S) H m 5040 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h104 pass104
  have h106 : Prefix (block B S) H m 5088 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h105 pass105
  have h107 : Prefix (block B S) H m 5136 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h106 pass106
  have h108 : Prefix (block B S) H m 5184 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h107 pass107
  have h109 : Prefix (block B S) H m 5232 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h108 pass108
  have h110 : Prefix (block B S) H m 5280 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h109 pass109
  have h111 : Prefix (block B S) H m 5328 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h110 pass110
  have h112 : Prefix (block B S) H m 5376 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h111 pass111
  have h113 : Prefix (block B S) H m 5424 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h112 pass112
  have h114 : Prefix (block B S) H m 5472 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h113 pass113
  have h115 : Prefix (block B S) H m 5520 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h114 pass114
  have h116 : Prefix (block B S) H m 5568 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h115 pass115
  have h117 : Prefix (block B S) H m 5616 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h116 pass116
  have h118 : Prefix (block B S) H m 5664 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h117 pass117
  have h119 : Prefix (block B S) H m 5712 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h118 pass118
  have h120 : Prefix (block B S) H m 5760 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h119 pass119
  have h121 : Prefix (block B S) H m 5808 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h120 pass120
  have h122 : Prefix (block B S) H m 5856 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h121 pass121
  have h123 : Prefix (block B S) H m 5904 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h122 pass122
  have h124 : Prefix (block B S) H m 5952 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h123 pass123
  have h125 : Prefix (block B S) H m 6000 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h124 pass124
  have h126 : Prefix (block B S) H m 6048 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h125 pass125
  have h127 : Prefix (block B S) H m 6096 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h126 pass126
  have h128 : Prefix (block B S) H m 6144 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h127 pass127
  have h129 : Prefix (block B S) H m 6192 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h128 pass128
  have h130 : Prefix (block B S) H m 6240 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h129 pass129
  have h131 : Prefix (block B S) H m 6288 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h130 pass130
  have h132 : Prefix (block B S) H m 6336 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h131 pass131
  have h133 : Prefix (block B S) H m 6384 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h132 pass132
  have h134 : Prefix (block B S) H m 6432 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h133 pass133
  have h135 : Prefix (block B S) H m 6480 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h134 pass134
  have h136 : Prefix (block B S) H m 6528 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h135 pass135
  have h137 : Prefix (block B S) H m 6576 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h136 pass136
  have h138 : Prefix (block B S) H m 6624 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h137 pass137
  have h139 : Prefix (block B S) H m 6672 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h138 pass138
  have h140 : Prefix (block B S) H m 6720 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h139 pass139
  have h141 : Prefix (block B S) H m 6768 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h140 pass140
  have h142 : Prefix (block B S) H m 6816 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h141 pass141
  have h143 : Prefix (block B S) H m 6864 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h142 pass142
  have h144 : Prefix (block B S) H m 6912 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h143 pass143
  have h145 : Prefix (block B S) H m 6960 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h144 pass144
  have h146 : Prefix (block B S) H m 7008 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h145 pass145
  have h147 : Prefix (block B S) H m 7056 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h146 pass146
  have h148 : Prefix (block B S) H m 7104 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h147 pass147
  have h149 : Prefix (block B S) H m 7152 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h148 pass148
  have h150 : Prefix (block B S) H m 7200 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h149 pass149
  have h151 : Prefix (block B S) H m 7248 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h150 pass150
  have h152 : Prefix (block B S) H m 7296 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h151 pass151
  have h153 : Prefix (block B S) H m 7344 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h152 pass152
  have h154 : Prefix (block B S) H m 7392 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h153 pass153
  have h155 : Prefix (block B S) H m 7440 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h154 pass154
  have h156 : Prefix (block B S) H m 7488 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h155 pass155
  have h157 : Prefix (block B S) H m 7536 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h156 pass156
  have h158 : Prefix (block B S) H m 7584 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h157 pass157
  have h159 : Prefix (block B S) H m 7632 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h158 pass158
  have h160 : Prefix (block B S) H m 7680 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h159 pass159
  have h161 : Prefix (block B S) H m 7728 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h160 pass160
  have h162 : Prefix (block B S) H m 7776 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h161 pass161
  have h163 : Prefix (block B S) H m 7824 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h162 pass162
  have h164 : Prefix (block B S) H m 7872 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h163 pass163
  have h165 : Prefix (block B S) H m 7920 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h164 pass164
  have h166 : Prefix (block B S) H m 7968 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h165 pass165
  have h167 : Prefix (block B S) H m 8016 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h166 pass166
  have h168 : Prefix (block B S) H m 8064 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h167 pass167
  have h169 : Prefix (block B S) H m 8112 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h168 pass168
  have h170 : Prefix (block B S) H m 8160 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h169 pass169
  have h171 : Prefix (block B S) H m 8208 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h170 pass170
  have h172 : Prefix (block B S) H m 8256 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h171 pass171
  have h173 : Prefix (block B S) H m 8304 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h172 pass172
  have h174 : Prefix (block B S) H m 8352 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h173 pass173
  have h175 : Prefix (block B S) H m 8400 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h174 pass174
  have h176 : Prefix (block B S) H m 8448 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h175 pass175
  have h177 : Prefix (block B S) H m 8496 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h176 pass176
  have h178 : Prefix (block B S) H m 8544 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h177 pass177
  have h179 : Prefix (block B S) H m 8592 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h178 pass178
  have h180 : Prefix (block B S) H m 8640 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h179 pass179
  have h181 : Prefix (block B S) H m 8688 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h180 pass180
  have h182 : Prefix (block B S) H m 8736 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h181 pass181
  have h183 : Prefix (block B S) H m 8784 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h182 pass182
  have h184 : Prefix (block B S) H m 8832 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h183 pass183
  have h185 : Prefix (block B S) H m 8880 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h184 pass184
  have h186 : Prefix (block B S) H m 8928 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h185 pass185
  have h187 : Prefix (block B S) H m 8976 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h186 pass186
  have h188 : Prefix (block B S) H m 9024 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h187 pass187
  have h189 : Prefix (block B S) H m 9072 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h188 pass188
  have h190 : Prefix (block B S) H m 9120 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h189 pass189
  have h191 : Prefix (block B S) H m 9168 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h190 pass190
  have h192 : Prefix (block B S) H m 9216 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h191 pass191
  have h193 : Prefix (block B S) H m 9264 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h192 pass192
  have h194 : Prefix (block B S) H m 9312 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h193 pass193
  have h195 : Prefix (block B S) H m 9360 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h194 pass194
  have h196 : Prefix (block B S) H m 9408 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h195 pass195
  have h197 : Prefix (block B S) H m 9456 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h196 pass196
  have h198 : Prefix (block B S) H m 9504 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h197 pass197
  have h199 : Prefix (block B S) H m 9552 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h198 pass198
  have h200 : Prefix (block B S) H m 9600 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h199 pass199
  have h201 : Prefix (block B S) H m 9648 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h200 pass200
  have h202 : Prefix (block B S) H m 9696 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h201 pass201
  have h203 : Prefix (block B S) H m 9744 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h202 pass202
  have h204 : Prefix (block B S) H m 9792 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h203 pass203
  have h205 : Prefix (block B S) H m 9840 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h204 pass204
  have h206 : Prefix (block B S) H m 9888 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h205 pass205
  have h207 : Prefix (block B S) H m 9936 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h206 pass206
  have h208 : Prefix (block B S) H m 9984 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h207 pass207
  have h209 : Prefix (block B S) H m 10032 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h208 pass208
  have h210 : Prefix (block B S) H m 10080 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h209 pass209
  have h211 : Prefix (block B S) H m 10128 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h210 pass210
  have h212 : Prefix (block B S) H m 10176 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h211 pass211
  have h213 : Prefix (block B S) H m 10224 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h212 pass212
  have h214 : Prefix (block B S) H m 10272 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h213 pass213
  have h215 : Prefix (block B S) H m 10320 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h214 pass214
  have h216 : Prefix (block B S) H m 10368 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h215 pass215
  have h217 : Prefix (block B S) H m 10416 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h216 pass216
  have h218 : Prefix (block B S) H m 10464 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h217 pass217
  have h219 : Prefix (block B S) H m 10512 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h218 pass218
  have h220 : Prefix (block B S) H m 10560 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h219 pass219
  have h221 : Prefix (block B S) H m 10608 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h220 pass220
  have h222 : Prefix (block B S) H m 10656 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h221 pass221
  have h223 : Prefix (block B S) H m 10704 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h222 pass222
  have h224 : Prefix (block B S) H m 10752 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h223 pass223
  have h225 : Prefix (block B S) H m 10800 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h224 pass224
  have h226 : Prefix (block B S) H m 10848 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h225 pass225
  have h227 : Prefix (block B S) H m 10896 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h226 pass226
  have h228 : Prefix (block B S) H m 10944 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h227 pass227
  have h229 : Prefix (block B S) H m 10992 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h228 pass228
  have h230 : Prefix (block B S) H m 11040 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h229 pass229
  have h231 : Prefix (block B S) H m 11088 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h230 pass230
  have h232 : Prefix (block B S) H m 11136 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h231 pass231
  have h233 : Prefix (block B S) H m 11184 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h232 pass232
  have h234 : Prefix (block B S) H m 11232 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h233 pass233
  have h235 : Prefix (block B S) H m 11280 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h234 pass234
  have h236 : Prefix (block B S) H m 11328 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h235 pass235
  have h237 : Prefix (block B S) H m 11376 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h236 pass236
  have h238 : Prefix (block B S) H m 11424 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h237 pass237
  have h239 : Prefix (block B S) H m 11472 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h238 pass238
  have h240 : Prefix (block B S) H m 11520 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h239 pass239
  have h241 : Prefix (block B S) H m 11568 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h240 pass240
  have h242 : Prefix (block B S) H m 11616 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h241 pass241
  have h243 : Prefix (block B S) H m 11664 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h242 pass242
  have h244 : Prefix (block B S) H m 11712 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h243 pass243
  have h245 : Prefix (block B S) H m 11760 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h244 pass244
  have h246 : Prefix (block B S) H m 11808 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h245 pass245
  have h247 : Prefix (block B S) H m 11856 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h246 pass246
  have h248 : Prefix (block B S) H m 11904 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h247 pass247
  have h249 : Prefix (block B S) H m 11952 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h248 pass248
  have h250 : Prefix (block B S) H m 12000 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h249 pass249
  have h251 : Prefix (block B S) H m 12048 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h250 pass250
  have h252 : Prefix (block B S) H m 12096 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h251 pass251
  have h253 : Prefix (block B S) H m 12144 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h252 pass252
  have h254 : Prefix (block B S) H m 12192 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h253 pass253
  have h255 : Prefix (block B S) H m 12240 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h254 pass254
  have h256 : Prefix (block B S) H m 12288 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h255 pass255
  have h257 : Prefix (block B S) H m 12336 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h256 pass256
  have h258 : Prefix (block B S) H m 12384 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h257 pass257
  have h259 : Prefix (block B S) H m 12432 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h258 pass258
  have h260 : Prefix (block B S) H m 12480 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h259 pass259
  have h261 : Prefix (block B S) H m 12528 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h260 pass260
  have h262 : Prefix (block B S) H m 12576 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h261 pass261
  have h263 : Prefix (block B S) H m 12624 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h262 pass262
  have h264 : Prefix (block B S) H m 12672 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h263 pass263
  have h265 : Prefix (block B S) H m 12720 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h264 pass264
  have h266 : Prefix (block B S) H m 12768 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h265 pass265
  have h267 : Prefix (block B S) H m 12816 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h266 pass266
  have h268 : Prefix (block B S) H m 12864 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h267 pass267
  have h269 : Prefix (block B S) H m 12912 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h268 pass268
  have h270 : Prefix (block B S) H m 12960 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h269 pass269
  have h271 : Prefix (block B S) H m 13008 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h270 pass270
  have h272 : Prefix (block B S) H m 13056 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h271 pass271
  have h273 : Prefix (block B S) H m 13104 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h272 pass272
  have h274 : Prefix (block B S) H m 13152 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h273 pass273
  have h275 : Prefix (block B S) H m 13200 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h274 pass274
  have h276 : Prefix (block B S) H m 13248 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h275 pass275
  have h277 : Prefix (block B S) H m 13296 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h276 pass276
  have h278 : Prefix (block B S) H m 13344 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h277 pass277
  have h279 : Prefix (block B S) H m 13392 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h278 pass278
  have h280 : Prefix (block B S) H m 13440 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h279 pass279
  have h281 : Prefix (block B S) H m 13488 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h280 pass280
  have h282 : Prefix (block B S) H m 13536 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h281 pass281
  have h283 : Prefix (block B S) H m 13584 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h282 pass282
  have h284 : Prefix (block B S) H m 13632 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h283 pass283
  have h285 : Prefix (block B S) H m 13680 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h284 pass284
  have h286 : Prefix (block B S) H m 13728 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h285 pass285
  have h287 : Prefix (block B S) H m 13776 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h286 pass286
  have h288 : Prefix (block B S) H m 13824 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h287 pass287
  have h289 : Prefix (block B S) H m 13872 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h288 pass288
  have h290 : Prefix (block B S) H m 13920 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h289 pass289
  have h291 : Prefix (block B S) H m 13968 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h290 pass290
  have h292 : Prefix (block B S) H m 14016 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h291 pass291
  have h293 : Prefix (block B S) H m 14064 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h292 pass292
  have h294 : Prefix (block B S) H m 14112 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h293 pass293
  have h295 : Prefix (block B S) H m 14160 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h294 pass294
  have h296 : Prefix (block B S) H m 14208 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h295 pass295
  have h297 : Prefix (block B S) H m 14256 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h296 pass296
  have h298 : Prefix (block B S) H m 14304 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h297 pass297
  have h299 : Prefix (block B S) H m 14352 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub hElig h298 pass298
  have h300 : Prefix (block B S) H m 14385 := ShanDenseSearch.Fano2424.Fast.extend (len:=33) eok coh sub hElig h299 pass299
  exact noFull_of_zero (h300 14384 (by decide)) (by decide +kernel)
#print axioms excluded
end ShanDenseSearch.Fano2526.F2526R1A2
