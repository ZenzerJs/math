import F2526R1A3C22
import F2526R1A3C23
import F2526R1A3C24
import F2526R1A3C25
import F2526R1A3C26
import F2526R1A3C27
import F2526R1A3C28
import F2526R1A3C29
import F2526R1A3C30
import F2526R1A3C31
import F2526R1A3C32
import F2526R1A3C33
import F2526R1A3C34
import F2526R1A3C35
import F2526R1A3C36
import F2526R1A3C37
import F2526R1A3C38
namespace ShanDenseSearch.Fano2526.F2526R1A3
open ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
open ShanDenseSearch.Fano13
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem excluded {H : List Mask} (coh : Coherent 4 H) (hits : Hits B S H) (sub : ShanDenseSearch.Fano2424.seed ⊆ H) : False := by
  have h7 := h7_physical hits
  have h92 : Prefix (block B S) H m 11776 := p91 coh sub h7
  have h93 : Prefix (block B S) H m 11904 := ShanDenseSearch.Fano2424.Fast.extend (len:=128) eok coh sub h7 h92 pass92
  have h94 : Prefix (block B S) H m 12032 := ShanDenseSearch.Fano2424.Fast.extend (len:=128) eok coh sub h7 h93 pass93
  have h95 : Prefix (block B S) H m 12160 := ShanDenseSearch.Fano2424.Fast.extend (len:=128) eok coh sub h7 h94 pass94
  have h96 : Prefix (block B S) H m 12288 := ShanDenseSearch.Fano2424.Fast.extend (len:=128) eok coh sub h7 h95 pass95
  have h97 : Prefix (block B S) H m 12416 := ShanDenseSearch.Fano2424.Fast.extend (len:=128) eok coh sub h7 h96 pass96
  have h98 : Prefix (block B S) H m 12544 := ShanDenseSearch.Fano2424.Fast.extend (len:=128) eok coh sub h7 h97 pass97
  have h99 : Prefix (block B S) H m 12672 := ShanDenseSearch.Fano2424.Fast.extend (len:=128) eok coh sub h7 h98 pass98
  have h100 : Prefix (block B S) H m 12800 := ShanDenseSearch.Fano2424.Fast.extend (len:=128) eok coh sub h7 h99 pass99
  have h101 : Prefix (block B S) H m 12928 := ShanDenseSearch.Fano2424.Fast.extend (len:=128) eok coh sub h7 h100 pass100
  have h102 : Prefix (block B S) H m 13056 := ShanDenseSearch.Fano2424.Fast.extend (len:=128) eok coh sub h7 h101 pass101
  have h103 : Prefix (block B S) H m 13184 := ShanDenseSearch.Fano2424.Fast.extend (len:=128) eok coh sub h7 h102 pass102
  have h104 : Prefix (block B S) H m 13312 := ShanDenseSearch.Fano2424.Fast.extend (len:=128) eok coh sub h7 h103 pass103
  have h105 : Prefix (block B S) H m 13360 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub h7 h104 pass104
  have h106 : Prefix (block B S) H m 13408 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub h7 h105 pass105
  have h107 : Prefix (block B S) H m 13456 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub h7 h106 pass106
  have h108 : Prefix (block B S) H m 13504 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub h7 h107 pass107
  have h109 : Prefix (block B S) H m 13552 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub h7 h108 pass108
  have h110 : Prefix (block B S) H m 13600 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub h7 h109 pass109
  have h111 : Prefix (block B S) H m 13648 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub h7 h110 pass110
  have h112 : Prefix (block B S) H m 13696 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub h7 h111 pass111
  have h113 : Prefix (block B S) H m 13744 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub h7 h112 pass112
  have h114 : Prefix (block B S) H m 13792 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub h7 h113 pass113
  have h115 : Prefix (block B S) H m 13840 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub h7 h114 pass114
  have h116 : Prefix (block B S) H m 13888 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub h7 h115 pass115
  have h117 : Prefix (block B S) H m 13936 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub h7 h116 pass116
  have h118 : Prefix (block B S) H m 13984 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub h7 h117 pass117
  have h119 : Prefix (block B S) H m 14032 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub h7 h118 pass118
  have h120 : Prefix (block B S) H m 14080 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub h7 h119 pass119
  have h121 : Prefix (block B S) H m 14128 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub h7 h120 pass120
  have h122 : Prefix (block B S) H m 14176 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub h7 h121 pass121
  have h123 : Prefix (block B S) H m 14224 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub h7 h122 pass122
  have h124 : Prefix (block B S) H m 14272 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub h7 h123 pass123
  have h125 : Prefix (block B S) H m 14320 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub h7 h124 pass124
  have h126 : Prefix (block B S) H m 14368 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub h7 h125 pass125
  have h127 : Prefix (block B S) H m 14416 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub h7 h126 pass126
  have h128 : Prefix (block B S) H m 14464 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub h7 h127 pass127
  have h129 : Prefix (block B S) H m 14512 := ShanDenseSearch.Fano2424.Fast.extend (len:=48) eok coh sub h7 h128 pass128
  have h130 : Prefix (block B S) H m 14548 := ShanDenseSearch.Fano2424.Fast.extend (len:=36) eok coh sub h7 h129 pass129
  exact noFull_of_zero (h130 14547 (by decide)) (by decide +kernel)
#print axioms excluded
end ShanDenseSearch.Fano2526.F2526R1A3
