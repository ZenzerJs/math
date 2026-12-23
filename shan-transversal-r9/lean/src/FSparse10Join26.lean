import FSparse10Split351x20
import FSparse10Split352x20
import FSparse10Split353x20
import FSparse10Split354x20
import FSparse10Split355x20
import FSparse10Split356x20
import FSparse10Join25

namespace ShanDenseSearch.Fano2425Compress.FSparse10
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough22848 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 22848 := by
  have p22464 : Prefix (block B A) H m 22464 := prefixThrough22464 coh sub hh
  have p22484 : Prefix (block B A) H m 22484 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22464 s351_0
  have p22504 : Prefix (block B A) H m 22504 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22484 s351_20
  have p22524 : Prefix (block B A) H m 22524 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22504 s351_40
  have p22528 : Prefix (block B A) H m 22528 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p22524 s351_60
  have p22548 : Prefix (block B A) H m 22548 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22528 s352_0
  have p22568 : Prefix (block B A) H m 22568 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22548 s352_20
  have p22588 : Prefix (block B A) H m 22588 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22568 s352_40
  have p22592 : Prefix (block B A) H m 22592 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p22588 s352_60
  have p22612 : Prefix (block B A) H m 22612 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22592 s353_0
  have p22632 : Prefix (block B A) H m 22632 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22612 s353_20
  have p22652 : Prefix (block B A) H m 22652 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22632 s353_40
  have p22656 : Prefix (block B A) H m 22656 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p22652 s353_60
  have p22676 : Prefix (block B A) H m 22676 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22656 s354_0
  have p22696 : Prefix (block B A) H m 22696 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22676 s354_20
  have p22716 : Prefix (block B A) H m 22716 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22696 s354_40
  have p22720 : Prefix (block B A) H m 22720 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p22716 s354_60
  have p22740 : Prefix (block B A) H m 22740 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22720 s355_0
  have p22760 : Prefix (block B A) H m 22760 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22740 s355_20
  have p22780 : Prefix (block B A) H m 22780 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22760 s355_40
  have p22784 : Prefix (block B A) H m 22784 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p22780 s355_60
  have p22804 : Prefix (block B A) H m 22804 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22784 s356_0
  have p22824 : Prefix (block B A) H m 22824 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22804 s356_20
  have p22844 : Prefix (block B A) H m 22844 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22824 s356_40
  have p22848 : Prefix (block B A) H m 22848 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p22844 s356_60
  exact p22848

end ShanDenseSearch.Fano2425Compress.FSparse10
