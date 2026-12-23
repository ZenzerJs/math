import FSparse4Split264x24
import FSparse4Split265x24
import FSparse4Split266x24
import FSparse4Split267x24
import FSparse4Split268x24
import FSparse4Split269x24
import FSparse4Split270x24
import FSparse4Split271x24
import FSparse4Join20

namespace ShanDenseSearch.Fano2425Compress.FSparse4
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough17408 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 17408 := by
  have p16896 : Prefix (block B A) H m 16896 := prefixThrough16896 coh sub hh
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
  have p17264 : Prefix (block B A) H m 17264 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p17240 s269_24
  have p17280 : Prefix (block B A) H m 17280 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p17264 s269_48
  have p17304 : Prefix (block B A) H m 17304 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p17280 s270_0
  have p17328 : Prefix (block B A) H m 17328 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p17304 s270_24
  have p17344 : Prefix (block B A) H m 17344 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p17328 s270_48
  have p17368 : Prefix (block B A) H m 17368 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p17344 s271_0
  have p17392 : Prefix (block B A) H m 17392 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p17368 s271_24
  have p17408 : Prefix (block B A) H m 17408 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p17392 s271_48
  exact p17408

end ShanDenseSearch.Fano2425Compress.FSparse4
