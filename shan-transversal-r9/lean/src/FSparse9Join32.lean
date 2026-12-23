import FSparse9Split360x20
import FSparse9Split361x20
import FSparse9Split362x20
import FSparse9Split363x20
import FSparse9Split364x20
import FSparse9Split365x20
import FSparse9Join31

namespace ShanDenseSearch.Fano2425Compress.FSparse9
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough23424 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 23424 := by
  have p23040 : Prefix (block B A) H m 23040 := prefixThrough23040 coh sub hh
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
  have p23252 : Prefix (block B A) H m 23252 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23232 s363_0
  have p23272 : Prefix (block B A) H m 23272 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23252 s363_20
  have p23292 : Prefix (block B A) H m 23292 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23272 s363_40
  have p23296 : Prefix (block B A) H m 23296 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p23292 s363_60
  have p23316 : Prefix (block B A) H m 23316 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23296 s364_0
  have p23336 : Prefix (block B A) H m 23336 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23316 s364_20
  have p23356 : Prefix (block B A) H m 23356 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23336 s364_40
  have p23360 : Prefix (block B A) H m 23360 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p23356 s364_60
  have p23380 : Prefix (block B A) H m 23380 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23360 s365_0
  have p23400 : Prefix (block B A) H m 23400 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23380 s365_20
  have p23420 : Prefix (block B A) H m 23420 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23400 s365_40
  have p23424 : Prefix (block B A) H m 23424 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p23420 s365_60
  exact p23424

end ShanDenseSearch.Fano2425Compress.FSparse9
