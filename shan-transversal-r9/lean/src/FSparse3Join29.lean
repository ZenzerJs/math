import FSparse3Split405x24
import FSparse3Split406x24
import FSparse3Split407x24
import FSparse3Split408x24
import FSparse3Split409x24
import FSparse3Split410x24
import FSparse3Split411x24
import FSparse3Join28

namespace ShanDenseSearch.Fano2425Compress.FSparse3
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough26316 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 26316 := by
  have p25944 : Prefix (block B A) H m 25944 := prefixThrough25944 coh sub hh
  have p25968 : Prefix (block B A) H m 25968 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p25944 s405_24
  have p25984 : Prefix (block B A) H m 25984 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p25968 s405_48
  have p26008 : Prefix (block B A) H m 26008 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p25984 s406_0
  have p26032 : Prefix (block B A) H m 26032 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p26008 s406_24
  have p26048 : Prefix (block B A) H m 26048 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p26032 s406_48
  have p26072 : Prefix (block B A) H m 26072 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p26048 s407_0
  have p26096 : Prefix (block B A) H m 26096 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p26072 s407_24
  have p26112 : Prefix (block B A) H m 26112 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p26096 s407_48
  have p26136 : Prefix (block B A) H m 26136 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p26112 s408_0
  have p26160 : Prefix (block B A) H m 26160 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p26136 s408_24
  have p26176 : Prefix (block B A) H m 26176 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p26160 s408_48
  have p26200 : Prefix (block B A) H m 26200 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p26176 s409_0
  have p26224 : Prefix (block B A) H m 26224 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p26200 s409_24
  have p26240 : Prefix (block B A) H m 26240 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p26224 s409_48
  have p26264 : Prefix (block B A) H m 26264 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p26240 s410_0
  have p26288 : Prefix (block B A) H m 26288 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p26264 s410_24
  have p26304 : Prefix (block B A) H m 26304 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p26288 s410_48
  have p26316 : Prefix (block B A) H m 26316 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=12) checkedE coh sub hh p26304 s411_0
  exact p26316

end ShanDenseSearch.Fano2425Compress.FSparse3
