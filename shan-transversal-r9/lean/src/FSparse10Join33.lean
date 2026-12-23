import FSparse10Split393x20
import FSparse10Split394x20
import FSparse10Split395x20
import FSparse10Split396x20
import FSparse10Join32

namespace ShanDenseSearch.Fano2425Compress.FSparse10
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough25350 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 25350 := by
  have p25152 : Prefix (block B A) H m 25152 := prefixThrough25152 coh sub hh
  have p25172 : Prefix (block B A) H m 25172 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p25152 s393_0
  have p25192 : Prefix (block B A) H m 25192 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p25172 s393_20
  have p25212 : Prefix (block B A) H m 25212 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p25192 s393_40
  have p25216 : Prefix (block B A) H m 25216 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p25212 s393_60
  have p25236 : Prefix (block B A) H m 25236 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p25216 s394_0
  have p25256 : Prefix (block B A) H m 25256 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p25236 s394_20
  have p25276 : Prefix (block B A) H m 25276 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p25256 s394_40
  have p25280 : Prefix (block B A) H m 25280 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p25276 s394_60
  have p25300 : Prefix (block B A) H m 25300 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p25280 s395_0
  have p25320 : Prefix (block B A) H m 25320 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p25300 s395_20
  have p25340 : Prefix (block B A) H m 25340 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p25320 s395_40
  have p25344 : Prefix (block B A) H m 25344 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p25340 s395_60
  have p25350 : Prefix (block B A) H m 25350 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=6) checkedE coh sub hh p25344 s396_0
  exact p25350

end ShanDenseSearch.Fano2425Compress.FSparse10
