import FSparse10C24
import FSparse10C25
import FSparse10C26
import FSparse10C27
import FSparse10C28
import FSparse10C29
import FSparse10Join3

namespace ShanDenseSearch.Fano2425Compress.FSparse10
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough7680 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 7680 := by
  have p6144 : Prefix (block B A) H m 6144 := prefixThrough6144 coh sub hh
  have p6208 : Prefix (block B A) H m 6208 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p6144 test96
  have p6272 : Prefix (block B A) H m 6272 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p6208 test97
  have p6336 : Prefix (block B A) H m 6336 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p6272 test98
  have p6400 : Prefix (block B A) H m 6400 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p6336 test99
  have p6464 : Prefix (block B A) H m 6464 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p6400 test100
  have p6528 : Prefix (block B A) H m 6528 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p6464 test101
  have p6592 : Prefix (block B A) H m 6592 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p6528 test102
  have p6656 : Prefix (block B A) H m 6656 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p6592 test103
  have p6720 : Prefix (block B A) H m 6720 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p6656 test104
  have p6784 : Prefix (block B A) H m 6784 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p6720 test105
  have p6848 : Prefix (block B A) H m 6848 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p6784 test106
  have p6912 : Prefix (block B A) H m 6912 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p6848 test107
  have p6976 : Prefix (block B A) H m 6976 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p6912 test108
  have p7040 : Prefix (block B A) H m 7040 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p6976 test109
  have p7104 : Prefix (block B A) H m 7104 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p7040 test110
  have p7168 : Prefix (block B A) H m 7168 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p7104 test111
  have p7232 : Prefix (block B A) H m 7232 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p7168 test112
  have p7296 : Prefix (block B A) H m 7296 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p7232 test113
  have p7360 : Prefix (block B A) H m 7360 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p7296 test114
  have p7424 : Prefix (block B A) H m 7424 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p7360 test115
  have p7488 : Prefix (block B A) H m 7488 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p7424 test116
  have p7552 : Prefix (block B A) H m 7552 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p7488 test117
  have p7616 : Prefix (block B A) H m 7616 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p7552 test118
  have p7680 : Prefix (block B A) H m 7680 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p7616 test119
  exact p7680

end ShanDenseSearch.Fano2425Compress.FSparse10
