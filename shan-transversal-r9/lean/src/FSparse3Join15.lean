import FSparse3Split293x24
import FSparse3Split294x24
import FSparse3Split295x24
import FSparse3Split296x24
import FSparse3Split297x24
import FSparse3Split298x24
import FSparse3Split299x24
import FSparse3Split300x24
import FSparse3Split301x24
import FSparse3Join14

namespace ShanDenseSearch.Fano2425Compress.FSparse3
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough19288 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 19288 := by
  have p18776 : Prefix (block B A) H m 18776 := prefixThrough18776 coh sub hh
  have p18800 : Prefix (block B A) H m 18800 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p18776 s293_24
  have p18816 : Prefix (block B A) H m 18816 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p18800 s293_48
  have p18840 : Prefix (block B A) H m 18840 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p18816 s294_0
  have p18864 : Prefix (block B A) H m 18864 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p18840 s294_24
  have p18880 : Prefix (block B A) H m 18880 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p18864 s294_48
  have p18904 : Prefix (block B A) H m 18904 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p18880 s295_0
  have p18928 : Prefix (block B A) H m 18928 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p18904 s295_24
  have p18944 : Prefix (block B A) H m 18944 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p18928 s295_48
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
  exact p19288

end ShanDenseSearch.Fano2425Compress.FSparse3
