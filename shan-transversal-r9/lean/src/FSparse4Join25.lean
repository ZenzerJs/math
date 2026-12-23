import FSparse4Split296x24
import FSparse4Split297x24
import FSparse4Split298x24
import FSparse4Split299x24
import FSparse4Split300x24
import FSparse4Split301x24
import FSparse4Split302x24
import FSparse4Split303x24
import FSparse4Join24

namespace ShanDenseSearch.Fano2425Compress.FSparse4
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough19456 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 19456 := by
  have p18944 : Prefix (block B A) H m 18944 := prefixThrough18944 coh sub hh
  have p18968 : Prefix (block B A) H m 18968 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p18944 s296_0
  have p18992 : Prefix (block B A) H m 18992 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p18968 s296_24
  have p19008 : Prefix (block B A) H m 19008 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p18992 s296_48
  have p19032 : Prefix (block B A) H m 19032 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p19008 s297_0
  have p19056 : Prefix (block B A) H m 19056 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p19032 s297_24
  have p19072 : Prefix (block B A) H m 19072 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p19056 s297_48
  have p19096 : Prefix (block B A) H m 19096 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p19072 s298_0
  have p19120 : Prefix (block B A) H m 19120 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p19096 s298_24
  have p19136 : Prefix (block B A) H m 19136 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p19120 s298_48
  have p19160 : Prefix (block B A) H m 19160 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p19136 s299_0
  have p19184 : Prefix (block B A) H m 19184 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p19160 s299_24
  have p19200 : Prefix (block B A) H m 19200 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p19184 s299_48
  have p19224 : Prefix (block B A) H m 19224 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p19200 s300_0
  have p19248 : Prefix (block B A) H m 19248 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p19224 s300_24
  have p19264 : Prefix (block B A) H m 19264 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p19248 s300_48
  have p19288 : Prefix (block B A) H m 19288 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p19264 s301_0
  have p19312 : Prefix (block B A) H m 19312 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p19288 s301_24
  have p19328 : Prefix (block B A) H m 19328 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p19312 s301_48
  have p19352 : Prefix (block B A) H m 19352 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p19328 s302_0
  have p19376 : Prefix (block B A) H m 19376 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p19352 s302_24
  have p19392 : Prefix (block B A) H m 19392 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p19376 s302_48
  have p19416 : Prefix (block B A) H m 19416 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p19392 s303_0
  have p19440 : Prefix (block B A) H m 19440 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p19416 s303_24
  have p19456 : Prefix (block B A) H m 19456 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p19440 s303_48
  exact p19456

end ShanDenseSearch.Fano2425Compress.FSparse4
