import FSparse3Split333x24
import FSparse3Split334x24
import FSparse3Split335x24
import FSparse3Split336x24
import FSparse3Split337x24
import FSparse3Split338x24
import FSparse3Split339x24
import FSparse3Split340x24
import FSparse3Split341x24
import FSparse3Join19

namespace ShanDenseSearch.Fano2425Compress.FSparse3
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough21848 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 21848 := by
  have p21336 : Prefix (block B A) H m 21336 := prefixThrough21336 coh sub hh
  have p21360 : Prefix (block B A) H m 21360 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p21336 s333_24
  have p21376 : Prefix (block B A) H m 21376 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p21360 s333_48
  have p21400 : Prefix (block B A) H m 21400 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p21376 s334_0
  have p21424 : Prefix (block B A) H m 21424 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p21400 s334_24
  have p21440 : Prefix (block B A) H m 21440 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p21424 s334_48
  have p21464 : Prefix (block B A) H m 21464 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p21440 s335_0
  have p21488 : Prefix (block B A) H m 21488 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p21464 s335_24
  have p21504 : Prefix (block B A) H m 21504 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p21488 s335_48
  have p21528 : Prefix (block B A) H m 21528 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p21504 s336_0
  have p21552 : Prefix (block B A) H m 21552 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p21528 s336_24
  have p21568 : Prefix (block B A) H m 21568 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p21552 s336_48
  have p21592 : Prefix (block B A) H m 21592 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p21568 s337_0
  have p21616 : Prefix (block B A) H m 21616 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p21592 s337_24
  have p21632 : Prefix (block B A) H m 21632 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p21616 s337_48
  have p21656 : Prefix (block B A) H m 21656 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p21632 s338_0
  have p21680 : Prefix (block B A) H m 21680 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p21656 s338_24
  have p21696 : Prefix (block B A) H m 21696 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p21680 s338_48
  have p21720 : Prefix (block B A) H m 21720 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p21696 s339_0
  have p21744 : Prefix (block B A) H m 21744 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p21720 s339_24
  have p21760 : Prefix (block B A) H m 21760 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p21744 s339_48
  have p21784 : Prefix (block B A) H m 21784 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p21760 s340_0
  have p21808 : Prefix (block B A) H m 21808 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p21784 s340_24
  have p21824 : Prefix (block B A) H m 21824 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p21808 s340_48
  have p21848 : Prefix (block B A) H m 21848 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p21824 s341_0
  exact p21848

end ShanDenseSearch.Fano2425Compress.FSparse3
