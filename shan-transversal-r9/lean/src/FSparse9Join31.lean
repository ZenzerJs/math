import FSparse9Split354x20
import FSparse9Split355x20
import FSparse9Split356x20
import FSparse9Split357x20
import FSparse9Split358x20
import FSparse9Split359x20
import FSparse9Join30

namespace ShanDenseSearch.Fano2425Compress.FSparse9
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough23040 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 23040 := by
  have p22656 : Prefix (block B A) H m 22656 := prefixThrough22656 coh sub hh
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
  exact p23040

end ShanDenseSearch.Fano2425Compress.FSparse9
