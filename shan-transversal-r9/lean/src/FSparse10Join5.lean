import FSparse10C30
import FSparse10C31
import FSparse10C32
import FSparse10C33
import FSparse10C34
import FSparse10C35
import FSparse10Join4

namespace ShanDenseSearch.Fano2425Compress.FSparse10
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough9216 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 9216 := by
  have p7680 : Prefix (block B A) H m 7680 := prefixThrough7680 coh sub hh
  have p7744 : Prefix (block B A) H m 7744 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p7680 test120
  have p7808 : Prefix (block B A) H m 7808 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p7744 test121
  have p7872 : Prefix (block B A) H m 7872 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p7808 test122
  have p7936 : Prefix (block B A) H m 7936 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p7872 test123
  have p8000 : Prefix (block B A) H m 8000 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p7936 test124
  have p8064 : Prefix (block B A) H m 8064 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p8000 test125
  have p8128 : Prefix (block B A) H m 8128 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p8064 test126
  have p8192 : Prefix (block B A) H m 8192 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p8128 test127
  have p8256 : Prefix (block B A) H m 8256 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p8192 test128
  have p8320 : Prefix (block B A) H m 8320 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p8256 test129
  have p8384 : Prefix (block B A) H m 8384 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p8320 test130
  have p8448 : Prefix (block B A) H m 8448 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p8384 test131
  have p8512 : Prefix (block B A) H m 8512 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p8448 test132
  have p8576 : Prefix (block B A) H m 8576 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p8512 test133
  have p8640 : Prefix (block B A) H m 8640 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p8576 test134
  have p8704 : Prefix (block B A) H m 8704 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p8640 test135
  have p8768 : Prefix (block B A) H m 8768 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p8704 test136
  have p8832 : Prefix (block B A) H m 8832 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p8768 test137
  have p8896 : Prefix (block B A) H m 8896 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p8832 test138
  have p8960 : Prefix (block B A) H m 8960 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p8896 test139
  have p9024 : Prefix (block B A) H m 9024 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p8960 test140
  have p9088 : Prefix (block B A) H m 9088 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p9024 test141
  have p9152 : Prefix (block B A) H m 9152 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p9088 test142
  have p9216 : Prefix (block B A) H m 9216 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p9152 test143
  exact p9216

end ShanDenseSearch.Fano2425Compress.FSparse10
