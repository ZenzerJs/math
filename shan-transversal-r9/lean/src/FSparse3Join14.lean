import FSparse3Split285x24
import FSparse3Split286x24
import FSparse3Split287x24
import FSparse3Split288x24
import FSparse3Split289x24
import FSparse3Split290x24
import FSparse3Split291x24
import FSparse3Split292x24
import FSparse3Split293x24
import FSparse3Join13

namespace ShanDenseSearch.Fano2425Compress.FSparse3
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough18776 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 18776 := by
  have p18264 : Prefix (block B A) H m 18264 := prefixThrough18264 coh sub hh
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
  have p18456 : Prefix (block B A) H m 18456 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p18432 s288_0
  have p18480 : Prefix (block B A) H m 18480 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p18456 s288_24
  have p18496 : Prefix (block B A) H m 18496 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p18480 s288_48
  have p18520 : Prefix (block B A) H m 18520 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p18496 s289_0
  have p18544 : Prefix (block B A) H m 18544 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p18520 s289_24
  have p18560 : Prefix (block B A) H m 18560 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p18544 s289_48
  have p18584 : Prefix (block B A) H m 18584 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p18560 s290_0
  have p18608 : Prefix (block B A) H m 18608 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p18584 s290_24
  have p18624 : Prefix (block B A) H m 18624 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p18608 s290_48
  have p18648 : Prefix (block B A) H m 18648 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p18624 s291_0
  have p18672 : Prefix (block B A) H m 18672 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p18648 s291_24
  have p18688 : Prefix (block B A) H m 18688 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p18672 s291_48
  have p18712 : Prefix (block B A) H m 18712 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p18688 s292_0
  have p18736 : Prefix (block B A) H m 18736 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p18712 s292_24
  have p18752 : Prefix (block B A) H m 18752 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p18736 s292_48
  have p18776 : Prefix (block B A) H m 18776 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p18752 s293_0
  exact p18776

end ShanDenseSearch.Fano2425Compress.FSparse3
