import FSparse10Split285x20
import FSparse10Split286x20
import FSparse10Split287x20
import FSparse10Split288x20
import FSparse10Split289x20
import FSparse10Split290x20
import FSparse10Join14

namespace ShanDenseSearch.Fano2425Compress.FSparse10
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough18624 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 18624 := by
  have p18240 : Prefix (block B A) H m 18240 := prefixThrough18240 coh sub hh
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
  have p18452 : Prefix (block B A) H m 18452 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18432 s288_0
  have p18472 : Prefix (block B A) H m 18472 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18452 s288_20
  have p18492 : Prefix (block B A) H m 18492 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18472 s288_40
  have p18496 : Prefix (block B A) H m 18496 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p18492 s288_60
  have p18516 : Prefix (block B A) H m 18516 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18496 s289_0
  have p18536 : Prefix (block B A) H m 18536 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18516 s289_20
  have p18556 : Prefix (block B A) H m 18556 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18536 s289_40
  have p18560 : Prefix (block B A) H m 18560 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p18556 s289_60
  have p18580 : Prefix (block B A) H m 18580 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18560 s290_0
  have p18600 : Prefix (block B A) H m 18600 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18580 s290_20
  have p18620 : Prefix (block B A) H m 18620 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18600 s290_40
  have p18624 : Prefix (block B A) H m 18624 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p18620 s290_60
  exact p18624

end ShanDenseSearch.Fano2425Compress.FSparse10
