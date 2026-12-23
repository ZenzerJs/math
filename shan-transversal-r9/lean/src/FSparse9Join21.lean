import FSparse9Split294x20
import FSparse9Split295x20
import FSparse9Split296x20
import FSparse9Split297x20
import FSparse9Split298x20
import FSparse9Split299x20
import FSparse9Join20

namespace ShanDenseSearch.Fano2425Compress.FSparse9
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough19200 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 19200 := by
  have p18816 : Prefix (block B A) H m 18816 := prefixThrough18816 coh sub hh
  have p18836 : Prefix (block B A) H m 18836 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18816 s294_0
  have p18856 : Prefix (block B A) H m 18856 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18836 s294_20
  have p18876 : Prefix (block B A) H m 18876 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18856 s294_40
  have p18880 : Prefix (block B A) H m 18880 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p18876 s294_60
  have p18900 : Prefix (block B A) H m 18900 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18880 s295_0
  have p18920 : Prefix (block B A) H m 18920 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18900 s295_20
  have p18940 : Prefix (block B A) H m 18940 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18920 s295_40
  have p18944 : Prefix (block B A) H m 18944 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p18940 s295_60
  have p18964 : Prefix (block B A) H m 18964 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18944 s296_0
  have p18984 : Prefix (block B A) H m 18984 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18964 s296_20
  have p19004 : Prefix (block B A) H m 19004 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18984 s296_40
  have p19008 : Prefix (block B A) H m 19008 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p19004 s296_60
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
  exact p19200

end ShanDenseSearch.Fano2425Compress.FSparse9
