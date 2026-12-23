import FSparse4Split280x24
import FSparse4Split281x24
import FSparse4Split282x24
import FSparse4Split283x24
import FSparse4Split284x24
import FSparse4Split285x24
import FSparse4Split286x24
import FSparse4Split287x24
import FSparse4Join22

namespace ShanDenseSearch.Fano2425Compress.FSparse4
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough18432 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 18432 := by
  have p17920 : Prefix (block B A) H m 17920 := prefixThrough17920 coh sub hh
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
  have p18288 : Prefix (block B A) H m 18288 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p18264 s285_24
  have p18304 : Prefix (block B A) H m 18304 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p18288 s285_48
  have p18328 : Prefix (block B A) H m 18328 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p18304 s286_0
  have p18352 : Prefix (block B A) H m 18352 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p18328 s286_24
  have p18368 : Prefix (block B A) H m 18368 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p18352 s286_48
  have p18392 : Prefix (block B A) H m 18392 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p18368 s287_0
  have p18416 : Prefix (block B A) H m 18416 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p18392 s287_24
  have p18432 : Prefix (block B A) H m 18432 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p18416 s287_48
  exact p18432

end ShanDenseSearch.Fano2425Compress.FSparse4
