import FSparse3Split373x24
import FSparse3Split374x24
import FSparse3Split375x24
import FSparse3Split376x24
import FSparse3Split377x24
import FSparse3Split378x24
import FSparse3Split379x24
import FSparse3Split380x24
import FSparse3Split381x24
import FSparse3Join24

namespace ShanDenseSearch.Fano2425Compress.FSparse3
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough24408 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 24408 := by
  have p23896 : Prefix (block B A) H m 23896 := prefixThrough23896 coh sub hh
  have p23920 : Prefix (block B A) H m 23920 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p23896 s373_24
  have p23936 : Prefix (block B A) H m 23936 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p23920 s373_48
  have p23960 : Prefix (block B A) H m 23960 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p23936 s374_0
  have p23984 : Prefix (block B A) H m 23984 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p23960 s374_24
  have p24000 : Prefix (block B A) H m 24000 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p23984 s374_48
  have p24024 : Prefix (block B A) H m 24024 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p24000 s375_0
  have p24048 : Prefix (block B A) H m 24048 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p24024 s375_24
  have p24064 : Prefix (block B A) H m 24064 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p24048 s375_48
  have p24088 : Prefix (block B A) H m 24088 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p24064 s376_0
  have p24112 : Prefix (block B A) H m 24112 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p24088 s376_24
  have p24128 : Prefix (block B A) H m 24128 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p24112 s376_48
  have p24152 : Prefix (block B A) H m 24152 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p24128 s377_0
  have p24176 : Prefix (block B A) H m 24176 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p24152 s377_24
  have p24192 : Prefix (block B A) H m 24192 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p24176 s377_48
  have p24216 : Prefix (block B A) H m 24216 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p24192 s378_0
  have p24240 : Prefix (block B A) H m 24240 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p24216 s378_24
  have p24256 : Prefix (block B A) H m 24256 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p24240 s378_48
  have p24280 : Prefix (block B A) H m 24280 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p24256 s379_0
  have p24304 : Prefix (block B A) H m 24304 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p24280 s379_24
  have p24320 : Prefix (block B A) H m 24320 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p24304 s379_48
  have p24344 : Prefix (block B A) H m 24344 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p24320 s380_0
  have p24368 : Prefix (block B A) H m 24368 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p24344 s380_24
  have p24384 : Prefix (block B A) H m 24384 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p24368 s380_48
  have p24408 : Prefix (block B A) H m 24408 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p24384 s381_0
  exact p24408

end ShanDenseSearch.Fano2425Compress.FSparse3
