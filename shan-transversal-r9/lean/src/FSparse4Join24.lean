import FSparse4Split288x24
import FSparse4Split289x24
import FSparse4Split290x24
import FSparse4Split291x24
import FSparse4Split292x24
import FSparse4Split293x24
import FSparse4Split294x24
import FSparse4Split295x24
import FSparse4Join23

namespace ShanDenseSearch.Fano2425Compress.FSparse4
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough18944 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 18944 := by
  have p18432 : Prefix (block B A) H m 18432 := prefixThrough18432 coh sub hh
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
  have p18800 : Prefix (block B A) H m 18800 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p18776 s293_24
  have p18816 : Prefix (block B A) H m 18816 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p18800 s293_48
  have p18840 : Prefix (block B A) H m 18840 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p18816 s294_0
  have p18864 : Prefix (block B A) H m 18864 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p18840 s294_24
  have p18880 : Prefix (block B A) H m 18880 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p18864 s294_48
  have p18904 : Prefix (block B A) H m 18904 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p18880 s295_0
  have p18928 : Prefix (block B A) H m 18928 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p18904 s295_24
  have p18944 : Prefix (block B A) H m 18944 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p18928 s295_48
  exact p18944

end ShanDenseSearch.Fano2425Compress.FSparse4
