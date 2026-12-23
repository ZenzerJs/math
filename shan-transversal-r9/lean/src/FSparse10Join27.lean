import FSparse10Split357x20
import FSparse10Split358x20
import FSparse10Split359x20
import FSparse10Split360x20
import FSparse10Split361x20
import FSparse10Split362x20
import FSparse10Join26

namespace ShanDenseSearch.Fano2425Compress.FSparse10
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough23232 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 23232 := by
  have p22848 : Prefix (block B A) H m 22848 := prefixThrough22848 coh sub hh
  have p22868 : Prefix (block B A) H m 22868 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22848 s357_0
  have p22888 : Prefix (block B A) H m 22888 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22868 s357_20
  have p22908 : Prefix (block B A) H m 22908 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22888 s357_40
  have p22912 : Prefix (block B A) H m 22912 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p22908 s357_60
  have p22932 : Prefix (block B A) H m 22932 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22912 s358_0
  have p22952 : Prefix (block B A) H m 22952 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22932 s358_20
  have p22972 : Prefix (block B A) H m 22972 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22952 s358_40
  have p22976 : Prefix (block B A) H m 22976 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p22972 s358_60
  have p22996 : Prefix (block B A) H m 22996 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22976 s359_0
  have p23016 : Prefix (block B A) H m 23016 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22996 s359_20
  have p23036 : Prefix (block B A) H m 23036 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23016 s359_40
  have p23040 : Prefix (block B A) H m 23040 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p23036 s359_60
  have p23060 : Prefix (block B A) H m 23060 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23040 s360_0
  have p23080 : Prefix (block B A) H m 23080 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23060 s360_20
  have p23100 : Prefix (block B A) H m 23100 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23080 s360_40
  have p23104 : Prefix (block B A) H m 23104 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p23100 s360_60
  have p23124 : Prefix (block B A) H m 23124 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23104 s361_0
  have p23144 : Prefix (block B A) H m 23144 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23124 s361_20
  have p23164 : Prefix (block B A) H m 23164 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23144 s361_40
  have p23168 : Prefix (block B A) H m 23168 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p23164 s361_60
  have p23188 : Prefix (block B A) H m 23188 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23168 s362_0
  have p23208 : Prefix (block B A) H m 23208 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23188 s362_20
  have p23228 : Prefix (block B A) H m 23228 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23208 s362_40
  have p23232 : Prefix (block B A) H m 23232 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p23228 s362_60
  exact p23232

end ShanDenseSearch.Fano2425Compress.FSparse10
