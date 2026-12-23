import FSparse9Split366x20
import FSparse9Split367x20
import FSparse9Split368x20
import FSparse9Split369x20
import FSparse9Split370x20
import FSparse9Split371x20
import FSparse9Join32

namespace ShanDenseSearch.Fano2425Compress.FSparse9
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough23808 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 23808 := by
  have p23424 : Prefix (block B A) H m 23424 := prefixThrough23424 coh sub hh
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
  have p23636 : Prefix (block B A) H m 23636 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23616 s369_0
  have p23656 : Prefix (block B A) H m 23656 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23636 s369_20
  have p23676 : Prefix (block B A) H m 23676 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23656 s369_40
  have p23680 : Prefix (block B A) H m 23680 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p23676 s369_60
  have p23700 : Prefix (block B A) H m 23700 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23680 s370_0
  have p23720 : Prefix (block B A) H m 23720 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23700 s370_20
  have p23740 : Prefix (block B A) H m 23740 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23720 s370_40
  have p23744 : Prefix (block B A) H m 23744 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p23740 s370_60
  have p23764 : Prefix (block B A) H m 23764 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23744 s371_0
  have p23784 : Prefix (block B A) H m 23784 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23764 s371_20
  have p23804 : Prefix (block B A) H m 23804 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23784 s371_40
  have p23808 : Prefix (block B A) H m 23808 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p23804 s371_60
  exact p23808

end ShanDenseSearch.Fano2425Compress.FSparse9
