import FSparse3Split357x24
import FSparse3Split358x24
import FSparse3Split359x24
import FSparse3Split360x24
import FSparse3Split361x24
import FSparse3Split362x24
import FSparse3Split363x24
import FSparse3Split364x24
import FSparse3Split365x24
import FSparse3Join22

namespace ShanDenseSearch.Fano2425Compress.FSparse3
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough23384 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 23384 := by
  have p22872 : Prefix (block B A) H m 22872 := prefixThrough22872 coh sub hh
  have p22896 : Prefix (block B A) H m 22896 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p22872 s357_24
  have p22912 : Prefix (block B A) H m 22912 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p22896 s357_48
  have p22936 : Prefix (block B A) H m 22936 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p22912 s358_0
  have p22960 : Prefix (block B A) H m 22960 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p22936 s358_24
  have p22976 : Prefix (block B A) H m 22976 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p22960 s358_48
  have p23000 : Prefix (block B A) H m 23000 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p22976 s359_0
  have p23024 : Prefix (block B A) H m 23024 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p23000 s359_24
  have p23040 : Prefix (block B A) H m 23040 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p23024 s359_48
  have p23064 : Prefix (block B A) H m 23064 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p23040 s360_0
  have p23088 : Prefix (block B A) H m 23088 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p23064 s360_24
  have p23104 : Prefix (block B A) H m 23104 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p23088 s360_48
  have p23128 : Prefix (block B A) H m 23128 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p23104 s361_0
  have p23152 : Prefix (block B A) H m 23152 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p23128 s361_24
  have p23168 : Prefix (block B A) H m 23168 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p23152 s361_48
  have p23192 : Prefix (block B A) H m 23192 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p23168 s362_0
  have p23216 : Prefix (block B A) H m 23216 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p23192 s362_24
  have p23232 : Prefix (block B A) H m 23232 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p23216 s362_48
  have p23256 : Prefix (block B A) H m 23256 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p23232 s363_0
  have p23280 : Prefix (block B A) H m 23280 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p23256 s363_24
  have p23296 : Prefix (block B A) H m 23296 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p23280 s363_48
  have p23320 : Prefix (block B A) H m 23320 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p23296 s364_0
  have p23344 : Prefix (block B A) H m 23344 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p23320 s364_24
  have p23360 : Prefix (block B A) H m 23360 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p23344 s364_48
  have p23384 : Prefix (block B A) H m 23384 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p23360 s365_0
  exact p23384

end ShanDenseSearch.Fano2425Compress.FSparse3
