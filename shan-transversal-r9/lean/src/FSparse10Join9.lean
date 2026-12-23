import FSparse10C54
import FSparse10C55
import FSparse10C56
import FSparse10C57
import FSparse10C58
import FSparse10C59
import FSparse10Join8

namespace ShanDenseSearch.Fano2425Compress.FSparse10
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough15360 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 15360 := by
  have p13824 : Prefix (block B A) H m 13824 := prefixThrough13824 coh sub hh
  have p13888 : Prefix (block B A) H m 13888 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p13824 test216
  have p13952 : Prefix (block B A) H m 13952 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p13888 test217
  have p14016 : Prefix (block B A) H m 14016 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p13952 test218
  have p14080 : Prefix (block B A) H m 14080 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p14016 test219
  have p14144 : Prefix (block B A) H m 14144 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p14080 test220
  have p14208 : Prefix (block B A) H m 14208 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p14144 test221
  have p14272 : Prefix (block B A) H m 14272 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p14208 test222
  have p14336 : Prefix (block B A) H m 14336 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p14272 test223
  have p14400 : Prefix (block B A) H m 14400 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p14336 test224
  have p14464 : Prefix (block B A) H m 14464 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p14400 test225
  have p14528 : Prefix (block B A) H m 14528 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p14464 test226
  have p14592 : Prefix (block B A) H m 14592 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p14528 test227
  have p14656 : Prefix (block B A) H m 14656 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p14592 test228
  have p14720 : Prefix (block B A) H m 14720 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p14656 test229
  have p14784 : Prefix (block B A) H m 14784 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p14720 test230
  have p14848 : Prefix (block B A) H m 14848 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p14784 test231
  have p14912 : Prefix (block B A) H m 14912 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p14848 test232
  have p14976 : Prefix (block B A) H m 14976 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p14912 test233
  have p15040 : Prefix (block B A) H m 15040 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p14976 test234
  have p15104 : Prefix (block B A) H m 15104 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p15040 test235
  have p15168 : Prefix (block B A) H m 15168 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p15104 test236
  have p15232 : Prefix (block B A) H m 15232 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p15168 test237
  have p15296 : Prefix (block B A) H m 15296 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p15232 test238
  have p15360 : Prefix (block B A) H m 15360 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p15296 test239
  exact p15360

end ShanDenseSearch.Fano2425Compress.FSparse10
