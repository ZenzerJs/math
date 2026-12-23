import FSparse10Split315x20
import FSparse10Split316x20
import FSparse10Split317x20
import FSparse10Split318x20
import FSparse10Split319x20
import FSparse10Split320x20
import FSparse10Join19

namespace ShanDenseSearch.Fano2425Compress.FSparse10
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough20544 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 20544 := by
  have p20160 : Prefix (block B A) H m 20160 := prefixThrough20160 coh sub hh
  have p20180 : Prefix (block B A) H m 20180 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20160 s315_0
  have p20200 : Prefix (block B A) H m 20200 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20180 s315_20
  have p20220 : Prefix (block B A) H m 20220 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20200 s315_40
  have p20224 : Prefix (block B A) H m 20224 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p20220 s315_60
  have p20244 : Prefix (block B A) H m 20244 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20224 s316_0
  have p20264 : Prefix (block B A) H m 20264 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20244 s316_20
  have p20284 : Prefix (block B A) H m 20284 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20264 s316_40
  have p20288 : Prefix (block B A) H m 20288 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p20284 s316_60
  have p20308 : Prefix (block B A) H m 20308 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20288 s317_0
  have p20328 : Prefix (block B A) H m 20328 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20308 s317_20
  have p20348 : Prefix (block B A) H m 20348 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20328 s317_40
  have p20352 : Prefix (block B A) H m 20352 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p20348 s317_60
  have p20372 : Prefix (block B A) H m 20372 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20352 s318_0
  have p20392 : Prefix (block B A) H m 20392 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20372 s318_20
  have p20412 : Prefix (block B A) H m 20412 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20392 s318_40
  have p20416 : Prefix (block B A) H m 20416 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p20412 s318_60
  have p20436 : Prefix (block B A) H m 20436 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20416 s319_0
  have p20456 : Prefix (block B A) H m 20456 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20436 s319_20
  have p20476 : Prefix (block B A) H m 20476 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20456 s319_40
  have p20480 : Prefix (block B A) H m 20480 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p20476 s319_60
  have p20500 : Prefix (block B A) H m 20500 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20480 s320_0
  have p20520 : Prefix (block B A) H m 20520 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20500 s320_20
  have p20540 : Prefix (block B A) H m 20540 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20520 s320_40
  have p20544 : Prefix (block B A) H m 20544 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p20540 s320_60
  exact p20544

end ShanDenseSearch.Fano2425Compress.FSparse10
