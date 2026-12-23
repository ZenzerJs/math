import FSparse10Split363x20
import FSparse10Split364x20
import FSparse10Split365x20
import FSparse10Split366x20
import FSparse10Split367x20
import FSparse10Split368x20
import FSparse10Join27

namespace ShanDenseSearch.Fano2425Compress.FSparse10
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough23616 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 23616 := by
  have p23232 : Prefix (block B A) H m 23232 := prefixThrough23232 coh sub hh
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
  have p23444 : Prefix (block B A) H m 23444 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23424 s366_0
  have p23464 : Prefix (block B A) H m 23464 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23444 s366_20
  have p23484 : Prefix (block B A) H m 23484 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23464 s366_40
  have p23488 : Prefix (block B A) H m 23488 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p23484 s366_60
  have p23508 : Prefix (block B A) H m 23508 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23488 s367_0
  have p23528 : Prefix (block B A) H m 23528 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23508 s367_20
  have p23548 : Prefix (block B A) H m 23548 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23528 s367_40
  have p23552 : Prefix (block B A) H m 23552 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p23548 s367_60
  have p23572 : Prefix (block B A) H m 23572 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23552 s368_0
  have p23592 : Prefix (block B A) H m 23592 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23572 s368_20
  have p23612 : Prefix (block B A) H m 23612 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23592 s368_40
  have p23616 : Prefix (block B A) H m 23616 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p23612 s368_60
  exact p23616

end ShanDenseSearch.Fano2425Compress.FSparse10
