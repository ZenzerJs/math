import FSparse9Split312x20
import FSparse9Split313x20
import FSparse9Split314x20
import FSparse9Split315x20
import FSparse9Split316x20
import FSparse9Split317x20
import FSparse9Join23

namespace ShanDenseSearch.Fano2425Compress.FSparse9
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough20352 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 20352 := by
  have p19968 : Prefix (block B A) H m 19968 := prefixThrough19968 coh sub hh
  have p19988 : Prefix (block B A) H m 19988 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19968 s312_0
  have p20008 : Prefix (block B A) H m 20008 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19988 s312_20
  have p20028 : Prefix (block B A) H m 20028 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20008 s312_40
  have p20032 : Prefix (block B A) H m 20032 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p20028 s312_60
  have p20052 : Prefix (block B A) H m 20052 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20032 s313_0
  have p20072 : Prefix (block B A) H m 20072 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20052 s313_20
  have p20092 : Prefix (block B A) H m 20092 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20072 s313_40
  have p20096 : Prefix (block B A) H m 20096 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p20092 s313_60
  have p20116 : Prefix (block B A) H m 20116 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20096 s314_0
  have p20136 : Prefix (block B A) H m 20136 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20116 s314_20
  have p20156 : Prefix (block B A) H m 20156 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20136 s314_40
  have p20160 : Prefix (block B A) H m 20160 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p20156 s314_60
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
  exact p20352

end ShanDenseSearch.Fano2425Compress.FSparse9
