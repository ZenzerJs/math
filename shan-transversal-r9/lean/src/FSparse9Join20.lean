import FSparse9Split288x20
import FSparse9Split289x20
import FSparse9Split290x20
import FSparse9Split291x20
import FSparse9Split292x20
import FSparse9Split293x20
import FSparse9Join19

namespace ShanDenseSearch.Fano2425Compress.FSparse9
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough18816 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 18816 := by
  have p18432 : Prefix (block B A) H m 18432 := prefixThrough18432 coh sub hh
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
  have p18644 : Prefix (block B A) H m 18644 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18624 s291_0
  have p18664 : Prefix (block B A) H m 18664 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18644 s291_20
  have p18684 : Prefix (block B A) H m 18684 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18664 s291_40
  have p18688 : Prefix (block B A) H m 18688 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p18684 s291_60
  have p18708 : Prefix (block B A) H m 18708 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18688 s292_0
  have p18728 : Prefix (block B A) H m 18728 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18708 s292_20
  have p18748 : Prefix (block B A) H m 18748 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18728 s292_40
  have p18752 : Prefix (block B A) H m 18752 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p18748 s292_60
  have p18772 : Prefix (block B A) H m 18772 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18752 s293_0
  have p18792 : Prefix (block B A) H m 18792 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18772 s293_20
  have p18812 : Prefix (block B A) H m 18812 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18792 s293_40
  have p18816 : Prefix (block B A) H m 18816 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p18812 s293_60
  exact p18816

end ShanDenseSearch.Fano2425Compress.FSparse9
