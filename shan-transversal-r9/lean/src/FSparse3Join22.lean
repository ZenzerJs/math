import FSparse3Split349x24
import FSparse3Split350x24
import FSparse3Split351x24
import FSparse3Split352x24
import FSparse3Split353x24
import FSparse3Split354x24
import FSparse3Split355x24
import FSparse3Split356x24
import FSparse3Split357x24
import FSparse3Join21

namespace ShanDenseSearch.Fano2425Compress.FSparse3
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough22872 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 22872 := by
  have p22360 : Prefix (block B A) H m 22360 := prefixThrough22360 coh sub hh
  have p22384 : Prefix (block B A) H m 22384 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p22360 s349_24
  have p22400 : Prefix (block B A) H m 22400 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p22384 s349_48
  have p22424 : Prefix (block B A) H m 22424 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p22400 s350_0
  have p22448 : Prefix (block B A) H m 22448 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p22424 s350_24
  have p22464 : Prefix (block B A) H m 22464 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p22448 s350_48
  have p22488 : Prefix (block B A) H m 22488 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p22464 s351_0
  have p22512 : Prefix (block B A) H m 22512 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p22488 s351_24
  have p22528 : Prefix (block B A) H m 22528 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p22512 s351_48
  have p22552 : Prefix (block B A) H m 22552 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p22528 s352_0
  have p22576 : Prefix (block B A) H m 22576 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p22552 s352_24
  have p22592 : Prefix (block B A) H m 22592 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p22576 s352_48
  have p22616 : Prefix (block B A) H m 22616 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p22592 s353_0
  have p22640 : Prefix (block B A) H m 22640 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p22616 s353_24
  have p22656 : Prefix (block B A) H m 22656 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p22640 s353_48
  have p22680 : Prefix (block B A) H m 22680 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p22656 s354_0
  have p22704 : Prefix (block B A) H m 22704 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p22680 s354_24
  have p22720 : Prefix (block B A) H m 22720 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p22704 s354_48
  have p22744 : Prefix (block B A) H m 22744 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p22720 s355_0
  have p22768 : Prefix (block B A) H m 22768 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p22744 s355_24
  have p22784 : Prefix (block B A) H m 22784 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p22768 s355_48
  have p22808 : Prefix (block B A) H m 22808 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p22784 s356_0
  have p22832 : Prefix (block B A) H m 22832 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p22808 s356_24
  have p22848 : Prefix (block B A) H m 22848 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p22832 s356_48
  have p22872 : Prefix (block B A) H m 22872 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p22848 s357_0
  exact p22872

end ShanDenseSearch.Fano2425Compress.FSparse3
