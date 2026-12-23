import FSparse7Split264x20
import FSparse7Split265x20
import FSparse7Split266x20
import FSparse7Split267x20
import FSparse7Split268x20
import FSparse7Split269x20
import FSparse7Join11

namespace ShanDenseSearch.Fano2425Compress.FSparse7
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough17280 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 17280 := by
  have p16896 : Prefix (block B A) H m 16896 := prefixThrough16896 coh sub hh
  have p16916 : Prefix (block B A) H m 16916 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p16896 s264_0
  have p16936 : Prefix (block B A) H m 16936 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p16916 s264_20
  have p16956 : Prefix (block B A) H m 16956 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p16936 s264_40
  have p16960 : Prefix (block B A) H m 16960 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p16956 s264_60
  have p16980 : Prefix (block B A) H m 16980 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p16960 s265_0
  have p17000 : Prefix (block B A) H m 17000 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p16980 s265_20
  have p17020 : Prefix (block B A) H m 17020 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17000 s265_40
  have p17024 : Prefix (block B A) H m 17024 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p17020 s265_60
  have p17044 : Prefix (block B A) H m 17044 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17024 s266_0
  have p17064 : Prefix (block B A) H m 17064 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17044 s266_20
  have p17084 : Prefix (block B A) H m 17084 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17064 s266_40
  have p17088 : Prefix (block B A) H m 17088 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p17084 s266_60
  have p17108 : Prefix (block B A) H m 17108 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17088 s267_0
  have p17128 : Prefix (block B A) H m 17128 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17108 s267_20
  have p17148 : Prefix (block B A) H m 17148 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17128 s267_40
  have p17152 : Prefix (block B A) H m 17152 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p17148 s267_60
  have p17172 : Prefix (block B A) H m 17172 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17152 s268_0
  have p17192 : Prefix (block B A) H m 17192 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17172 s268_20
  have p17212 : Prefix (block B A) H m 17212 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17192 s268_40
  have p17216 : Prefix (block B A) H m 17216 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p17212 s268_60
  have p17236 : Prefix (block B A) H m 17236 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17216 s269_0
  have p17256 : Prefix (block B A) H m 17256 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17236 s269_20
  have p17276 : Prefix (block B A) H m 17276 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17256 s269_40
  have p17280 : Prefix (block B A) H m 17280 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p17276 s269_60
  exact p17280

end ShanDenseSearch.Fano2425Compress.FSparse7
