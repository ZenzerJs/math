import FSparse10Split291x20
import FSparse10Split292x20
import FSparse10Split293x20
import FSparse10Split294x20
import FSparse10Split295x20
import FSparse10Split296x20
import FSparse10Join15

namespace ShanDenseSearch.Fano2425Compress.FSparse10
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough19008 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 19008 := by
  have p18624 : Prefix (block B A) H m 18624 := prefixThrough18624 coh sub hh
  have p18644 : Prefix (block B A) H m 18644 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18624 s291_0
  have p18664 : Prefix (block B A) H m 18664 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18644 s291_20
  have p18684 : Prefix (block B A) H m 18684 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18664 s291_40
  have p18688 : Prefix (block B A) H m 18688 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p18684 s291_60
  have p18708 : Prefix (block B A) H m 18708 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18688 s292_0
  have p18728 : Prefix (block B A) H m 18728 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18708 s292_20
  have p18748 : Prefix (block B A) H m 18748 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18728 s292_40
  have p18752 : Prefix (block B A) H m 18752 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p18748 s292_60
  have p18772 : Prefix (block B A) H m 18772 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18752 s293_0
  have p18792 : Prefix (block B A) H m 18792 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18772 s293_20
  have p18812 : Prefix (block B A) H m 18812 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18792 s293_40
  have p18816 : Prefix (block B A) H m 18816 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p18812 s293_60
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
  exact p19008

end ShanDenseSearch.Fano2425Compress.FSparse10
