import FSparse9Split228x20
import FSparse9Split229x20
import FSparse9Split230x20
import FSparse9Split231x20
import FSparse9Split232x20
import FSparse9Split233x20
import FSparse9Join9

namespace ShanDenseSearch.Fano2425Compress.FSparse9
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough14976 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 14976 := by
  have p14592 : Prefix (block B A) H m 14592 := prefixThrough14592 coh sub hh
  have p14612 : Prefix (block B A) H m 14612 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p14592 s228_0
  have p14632 : Prefix (block B A) H m 14632 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p14612 s228_20
  have p14652 : Prefix (block B A) H m 14652 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p14632 s228_40
  have p14656 : Prefix (block B A) H m 14656 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p14652 s228_60
  have p14676 : Prefix (block B A) H m 14676 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p14656 s229_0
  have p14696 : Prefix (block B A) H m 14696 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p14676 s229_20
  have p14716 : Prefix (block B A) H m 14716 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p14696 s229_40
  have p14720 : Prefix (block B A) H m 14720 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p14716 s229_60
  have p14740 : Prefix (block B A) H m 14740 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p14720 s230_0
  have p14760 : Prefix (block B A) H m 14760 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p14740 s230_20
  have p14780 : Prefix (block B A) H m 14780 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p14760 s230_40
  have p14784 : Prefix (block B A) H m 14784 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p14780 s230_60
  have p14804 : Prefix (block B A) H m 14804 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p14784 s231_0
  have p14824 : Prefix (block B A) H m 14824 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p14804 s231_20
  have p14844 : Prefix (block B A) H m 14844 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p14824 s231_40
  have p14848 : Prefix (block B A) H m 14848 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p14844 s231_60
  have p14868 : Prefix (block B A) H m 14868 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p14848 s232_0
  have p14888 : Prefix (block B A) H m 14888 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p14868 s232_20
  have p14908 : Prefix (block B A) H m 14908 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p14888 s232_40
  have p14912 : Prefix (block B A) H m 14912 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p14908 s232_60
  have p14932 : Prefix (block B A) H m 14932 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p14912 s233_0
  have p14952 : Prefix (block B A) H m 14952 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p14932 s233_20
  have p14972 : Prefix (block B A) H m 14972 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p14952 s233_40
  have p14976 : Prefix (block B A) H m 14976 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p14972 s233_60
  exact p14976

end ShanDenseSearch.Fano2425Compress.FSparse9
