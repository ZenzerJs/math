import FSparse10Split279x20
import FSparse10Split280x20
import FSparse10Split281x20
import FSparse10Split282x20
import FSparse10Split283x20
import FSparse10Split284x20
import FSparse10Join13

namespace ShanDenseSearch.Fano2425Compress.FSparse10
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough18240 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 18240 := by
  have p17856 : Prefix (block B A) H m 17856 := prefixThrough17856 coh sub hh
  have p17876 : Prefix (block B A) H m 17876 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17856 s279_0
  have p17896 : Prefix (block B A) H m 17896 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17876 s279_20
  have p17916 : Prefix (block B A) H m 17916 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17896 s279_40
  have p17920 : Prefix (block B A) H m 17920 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p17916 s279_60
  have p17940 : Prefix (block B A) H m 17940 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17920 s280_0
  have p17960 : Prefix (block B A) H m 17960 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17940 s280_20
  have p17980 : Prefix (block B A) H m 17980 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17960 s280_40
  have p17984 : Prefix (block B A) H m 17984 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p17980 s280_60
  have p18004 : Prefix (block B A) H m 18004 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17984 s281_0
  have p18024 : Prefix (block B A) H m 18024 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18004 s281_20
  have p18044 : Prefix (block B A) H m 18044 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18024 s281_40
  have p18048 : Prefix (block B A) H m 18048 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p18044 s281_60
  have p18068 : Prefix (block B A) H m 18068 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18048 s282_0
  have p18088 : Prefix (block B A) H m 18088 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18068 s282_20
  have p18108 : Prefix (block B A) H m 18108 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18088 s282_40
  have p18112 : Prefix (block B A) H m 18112 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p18108 s282_60
  have p18132 : Prefix (block B A) H m 18132 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18112 s283_0
  have p18152 : Prefix (block B A) H m 18152 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18132 s283_20
  have p18172 : Prefix (block B A) H m 18172 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18152 s283_40
  have p18176 : Prefix (block B A) H m 18176 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p18172 s283_60
  have p18196 : Prefix (block B A) H m 18196 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18176 s284_0
  have p18216 : Prefix (block B A) H m 18216 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18196 s284_20
  have p18236 : Prefix (block B A) H m 18236 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18216 s284_40
  have p18240 : Prefix (block B A) H m 18240 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p18236 s284_60
  exact p18240

end ShanDenseSearch.Fano2425Compress.FSparse10
