import FSparse10Split297x20
import FSparse10Split298x20
import FSparse10Split299x20
import FSparse10Split300x20
import FSparse10Split301x20
import FSparse10Split302x20
import FSparse10Join16

namespace ShanDenseSearch.Fano2425Compress.FSparse10
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough19392 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 19392 := by
  have p19008 : Prefix (block B A) H m 19008 := prefixThrough19008 coh sub hh
  have p19028 : Prefix (block B A) H m 19028 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19008 s297_0
  have p19048 : Prefix (block B A) H m 19048 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19028 s297_20
  have p19068 : Prefix (block B A) H m 19068 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19048 s297_40
  have p19072 : Prefix (block B A) H m 19072 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p19068 s297_60
  have p19092 : Prefix (block B A) H m 19092 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19072 s298_0
  have p19112 : Prefix (block B A) H m 19112 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19092 s298_20
  have p19132 : Prefix (block B A) H m 19132 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19112 s298_40
  have p19136 : Prefix (block B A) H m 19136 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p19132 s298_60
  have p19156 : Prefix (block B A) H m 19156 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19136 s299_0
  have p19176 : Prefix (block B A) H m 19176 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19156 s299_20
  have p19196 : Prefix (block B A) H m 19196 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19176 s299_40
  have p19200 : Prefix (block B A) H m 19200 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p19196 s299_60
  have p19220 : Prefix (block B A) H m 19220 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19200 s300_0
  have p19240 : Prefix (block B A) H m 19240 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19220 s300_20
  have p19260 : Prefix (block B A) H m 19260 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19240 s300_40
  have p19264 : Prefix (block B A) H m 19264 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p19260 s300_60
  have p19284 : Prefix (block B A) H m 19284 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19264 s301_0
  have p19304 : Prefix (block B A) H m 19304 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19284 s301_20
  have p19324 : Prefix (block B A) H m 19324 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19304 s301_40
  have p19328 : Prefix (block B A) H m 19328 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p19324 s301_60
  have p19348 : Prefix (block B A) H m 19348 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19328 s302_0
  have p19368 : Prefix (block B A) H m 19368 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19348 s302_20
  have p19388 : Prefix (block B A) H m 19388 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19368 s302_40
  have p19392 : Prefix (block B A) H m 19392 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p19388 s302_60
  exact p19392

end ShanDenseSearch.Fano2425Compress.FSparse10
