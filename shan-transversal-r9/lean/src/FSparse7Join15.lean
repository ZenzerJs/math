import FSparse7Split282x20
import FSparse7Split283x20
import FSparse7Split284x20
import FSparse7Split285x20
import FSparse7Split286x20
import FSparse7Split287x20
import FSparse7Join14

namespace ShanDenseSearch.Fano2425Compress.FSparse7
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough18432 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 18432 := by
  have p18048 : Prefix (block B A) H m 18048 := prefixThrough18048 coh sub hh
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
  have p18260 : Prefix (block B A) H m 18260 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18240 s285_0
  have p18280 : Prefix (block B A) H m 18280 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18260 s285_20
  have p18300 : Prefix (block B A) H m 18300 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18280 s285_40
  have p18304 : Prefix (block B A) H m 18304 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p18300 s285_60
  have p18324 : Prefix (block B A) H m 18324 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18304 s286_0
  have p18344 : Prefix (block B A) H m 18344 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18324 s286_20
  have p18364 : Prefix (block B A) H m 18364 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18344 s286_40
  have p18368 : Prefix (block B A) H m 18368 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p18364 s286_60
  have p18388 : Prefix (block B A) H m 18388 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18368 s287_0
  have p18408 : Prefix (block B A) H m 18408 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18388 s287_20
  have p18428 : Prefix (block B A) H m 18428 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18408 s287_40
  have p18432 : Prefix (block B A) H m 18432 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p18428 s287_60
  exact p18432

end ShanDenseSearch.Fano2425Compress.FSparse7
