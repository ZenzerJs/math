import FSparse3Split341x24
import FSparse3Split342x24
import FSparse3Split343x24
import FSparse3Split344x24
import FSparse3Split345x24
import FSparse3Split346x24
import FSparse3Split347x24
import FSparse3Split348x24
import FSparse3Split349x24
import FSparse3Join20

namespace ShanDenseSearch.Fano2425Compress.FSparse3
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough22360 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 22360 := by
  have p21848 : Prefix (block B A) H m 21848 := prefixThrough21848 coh sub hh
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
  have p22040 : Prefix (block B A) H m 22040 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p22016 s344_0
  have p22064 : Prefix (block B A) H m 22064 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p22040 s344_24
  have p22080 : Prefix (block B A) H m 22080 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p22064 s344_48
  have p22104 : Prefix (block B A) H m 22104 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p22080 s345_0
  have p22128 : Prefix (block B A) H m 22128 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p22104 s345_24
  have p22144 : Prefix (block B A) H m 22144 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p22128 s345_48
  have p22168 : Prefix (block B A) H m 22168 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p22144 s346_0
  have p22192 : Prefix (block B A) H m 22192 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p22168 s346_24
  have p22208 : Prefix (block B A) H m 22208 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p22192 s346_48
  have p22232 : Prefix (block B A) H m 22232 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p22208 s347_0
  have p22256 : Prefix (block B A) H m 22256 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p22232 s347_24
  have p22272 : Prefix (block B A) H m 22272 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p22256 s347_48
  have p22296 : Prefix (block B A) H m 22296 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p22272 s348_0
  have p22320 : Prefix (block B A) H m 22320 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p22296 s348_24
  have p22336 : Prefix (block B A) H m 22336 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p22320 s348_48
  have p22360 : Prefix (block B A) H m 22360 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p22336 s349_0
  exact p22360

end ShanDenseSearch.Fano2425Compress.FSparse3
