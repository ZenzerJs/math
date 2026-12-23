import FSparse10Split267x20
import FSparse10Split268x20
import FSparse10Split269x20
import FSparse10Split270x20
import FSparse10Split271x20
import FSparse10Split272x20
import FSparse10Join11

namespace ShanDenseSearch.Fano2425Compress.FSparse10
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough17472 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 17472 := by
  have p17088 : Prefix (block B A) H m 17088 := prefixThrough17088 coh sub hh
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
  have p17300 : Prefix (block B A) H m 17300 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17280 s270_0
  have p17320 : Prefix (block B A) H m 17320 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17300 s270_20
  have p17340 : Prefix (block B A) H m 17340 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17320 s270_40
  have p17344 : Prefix (block B A) H m 17344 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p17340 s270_60
  have p17364 : Prefix (block B A) H m 17364 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17344 s271_0
  have p17384 : Prefix (block B A) H m 17384 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17364 s271_20
  have p17404 : Prefix (block B A) H m 17404 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17384 s271_40
  have p17408 : Prefix (block B A) H m 17408 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p17404 s271_60
  have p17428 : Prefix (block B A) H m 17428 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17408 s272_0
  have p17448 : Prefix (block B A) H m 17448 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17428 s272_20
  have p17468 : Prefix (block B A) H m 17468 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17448 s272_40
  have p17472 : Prefix (block B A) H m 17472 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p17468 s272_60
  exact p17472

end ShanDenseSearch.Fano2425Compress.FSparse10
