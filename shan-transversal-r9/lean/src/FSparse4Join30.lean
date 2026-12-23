import FSparse4Split336x24
import FSparse4Split337x24
import FSparse4Split338x24
import FSparse4Split339x24
import FSparse4Split340x24
import FSparse4Split341x24
import FSparse4Split342x24
import FSparse4Split343x24
import FSparse4Join29

namespace ShanDenseSearch.Fano2425Compress.FSparse4
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough22016 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 22016 := by
  have p21504 : Prefix (block B A) H m 21504 := prefixThrough21504 coh sub hh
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
  have p21872 : Prefix (block B A) H m 21872 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p21848 s341_24
  have p21888 : Prefix (block B A) H m 21888 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p21872 s341_48
  have p21912 : Prefix (block B A) H m 21912 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p21888 s342_0
  have p21936 : Prefix (block B A) H m 21936 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p21912 s342_24
  have p21952 : Prefix (block B A) H m 21952 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p21936 s342_48
  have p21976 : Prefix (block B A) H m 21976 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p21952 s343_0
  have p22000 : Prefix (block B A) H m 22000 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p21976 s343_24
  have p22016 : Prefix (block B A) H m 22016 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p22000 s343_48
  exact p22016

end ShanDenseSearch.Fano2425Compress.FSparse4
