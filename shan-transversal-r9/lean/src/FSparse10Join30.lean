import FSparse10Split375x20
import FSparse10Split376x20
import FSparse10Split377x20
import FSparse10Split378x20
import FSparse10Split379x20
import FSparse10Split380x20
import FSparse10Join29

namespace ShanDenseSearch.Fano2425Compress.FSparse10
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough24384 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 24384 := by
  have p24000 : Prefix (block B A) H m 24000 := prefixThrough24000 coh sub hh
  have p24020 : Prefix (block B A) H m 24020 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p24000 s375_0
  have p24040 : Prefix (block B A) H m 24040 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p24020 s375_20
  have p24060 : Prefix (block B A) H m 24060 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p24040 s375_40
  have p24064 : Prefix (block B A) H m 24064 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p24060 s375_60
  have p24084 : Prefix (block B A) H m 24084 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p24064 s376_0
  have p24104 : Prefix (block B A) H m 24104 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p24084 s376_20
  have p24124 : Prefix (block B A) H m 24124 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p24104 s376_40
  have p24128 : Prefix (block B A) H m 24128 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p24124 s376_60
  have p24148 : Prefix (block B A) H m 24148 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p24128 s377_0
  have p24168 : Prefix (block B A) H m 24168 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p24148 s377_20
  have p24188 : Prefix (block B A) H m 24188 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p24168 s377_40
  have p24192 : Prefix (block B A) H m 24192 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p24188 s377_60
  have p24212 : Prefix (block B A) H m 24212 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p24192 s378_0
  have p24232 : Prefix (block B A) H m 24232 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p24212 s378_20
  have p24252 : Prefix (block B A) H m 24252 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p24232 s378_40
  have p24256 : Prefix (block B A) H m 24256 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p24252 s378_60
  have p24276 : Prefix (block B A) H m 24276 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p24256 s379_0
  have p24296 : Prefix (block B A) H m 24296 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p24276 s379_20
  have p24316 : Prefix (block B A) H m 24316 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p24296 s379_40
  have p24320 : Prefix (block B A) H m 24320 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p24316 s379_60
  have p24340 : Prefix (block B A) H m 24340 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p24320 s380_0
  have p24360 : Prefix (block B A) H m 24360 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p24340 s380_20
  have p24380 : Prefix (block B A) H m 24380 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p24360 s380_40
  have p24384 : Prefix (block B A) H m 24384 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p24380 s380_60
  exact p24384

end ShanDenseSearch.Fano2425Compress.FSparse10
