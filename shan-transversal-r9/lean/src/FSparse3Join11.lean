import FSparse3Split261x24
import FSparse3Split262x24
import FSparse3Split263x24
import FSparse3Split264x24
import FSparse3Split265x24
import FSparse3Split266x24
import FSparse3Split267x24
import FSparse3Split268x24
import FSparse3Split269x24
import FSparse3Join10

namespace ShanDenseSearch.Fano2425Compress.FSparse3
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough17240 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 17240 := by
  have p16728 : Prefix (block B A) H m 16728 := prefixThrough16728 coh sub hh
  have p16752 : Prefix (block B A) H m 16752 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p16728 s261_24
  have p16768 : Prefix (block B A) H m 16768 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p16752 s261_48
  have p16792 : Prefix (block B A) H m 16792 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p16768 s262_0
  have p16816 : Prefix (block B A) H m 16816 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p16792 s262_24
  have p16832 : Prefix (block B A) H m 16832 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p16816 s262_48
  have p16856 : Prefix (block B A) H m 16856 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p16832 s263_0
  have p16880 : Prefix (block B A) H m 16880 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p16856 s263_24
  have p16896 : Prefix (block B A) H m 16896 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p16880 s263_48
  have p16920 : Prefix (block B A) H m 16920 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p16896 s264_0
  have p16944 : Prefix (block B A) H m 16944 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p16920 s264_24
  have p16960 : Prefix (block B A) H m 16960 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p16944 s264_48
  have p16984 : Prefix (block B A) H m 16984 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p16960 s265_0
  have p17008 : Prefix (block B A) H m 17008 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p16984 s265_24
  have p17024 : Prefix (block B A) H m 17024 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p17008 s265_48
  have p17048 : Prefix (block B A) H m 17048 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p17024 s266_0
  have p17072 : Prefix (block B A) H m 17072 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p17048 s266_24
  have p17088 : Prefix (block B A) H m 17088 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p17072 s266_48
  have p17112 : Prefix (block B A) H m 17112 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p17088 s267_0
  have p17136 : Prefix (block B A) H m 17136 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p17112 s267_24
  have p17152 : Prefix (block B A) H m 17152 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p17136 s267_48
  have p17176 : Prefix (block B A) H m 17176 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p17152 s268_0
  have p17200 : Prefix (block B A) H m 17200 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p17176 s268_24
  have p17216 : Prefix (block B A) H m 17216 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p17200 s268_48
  have p17240 : Prefix (block B A) H m 17240 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p17216 s269_0
  exact p17240

end ShanDenseSearch.Fano2425Compress.FSparse3
