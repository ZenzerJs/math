import FSparse3Split277x24
import FSparse3Split278x24
import FSparse3Split279x24
import FSparse3Split280x24
import FSparse3Split281x24
import FSparse3Split282x24
import FSparse3Split283x24
import FSparse3Split284x24
import FSparse3Split285x24
import FSparse3Join12

namespace ShanDenseSearch.Fano2425Compress.FSparse3
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough18264 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 18264 := by
  have p17752 : Prefix (block B A) H m 17752 := prefixThrough17752 coh sub hh
  have p17776 : Prefix (block B A) H m 17776 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p17752 s277_24
  have p17792 : Prefix (block B A) H m 17792 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p17776 s277_48
  have p17816 : Prefix (block B A) H m 17816 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p17792 s278_0
  have p17840 : Prefix (block B A) H m 17840 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p17816 s278_24
  have p17856 : Prefix (block B A) H m 17856 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p17840 s278_48
  have p17880 : Prefix (block B A) H m 17880 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p17856 s279_0
  have p17904 : Prefix (block B A) H m 17904 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p17880 s279_24
  have p17920 : Prefix (block B A) H m 17920 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p17904 s279_48
  have p17944 : Prefix (block B A) H m 17944 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p17920 s280_0
  have p17968 : Prefix (block B A) H m 17968 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p17944 s280_24
  have p17984 : Prefix (block B A) H m 17984 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p17968 s280_48
  have p18008 : Prefix (block B A) H m 18008 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p17984 s281_0
  have p18032 : Prefix (block B A) H m 18032 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p18008 s281_24
  have p18048 : Prefix (block B A) H m 18048 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p18032 s281_48
  have p18072 : Prefix (block B A) H m 18072 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p18048 s282_0
  have p18096 : Prefix (block B A) H m 18096 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p18072 s282_24
  have p18112 : Prefix (block B A) H m 18112 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p18096 s282_48
  have p18136 : Prefix (block B A) H m 18136 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p18112 s283_0
  have p18160 : Prefix (block B A) H m 18160 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p18136 s283_24
  have p18176 : Prefix (block B A) H m 18176 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p18160 s283_48
  have p18200 : Prefix (block B A) H m 18200 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p18176 s284_0
  have p18224 : Prefix (block B A) H m 18224 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p18200 s284_24
  have p18240 : Prefix (block B A) H m 18240 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p18224 s284_48
  have p18264 : Prefix (block B A) H m 18264 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p18240 s285_0
  exact p18264

end ShanDenseSearch.Fano2425Compress.FSparse3
