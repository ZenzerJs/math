import FSparse4Split208x24
import FSparse4Split209x24
import FSparse4Split210x24
import FSparse4Split211x24
import FSparse4Split212x24
import FSparse4Split213x24
import FSparse4Split214x24
import FSparse4Split215x24
import FSparse4Join13

namespace ShanDenseSearch.Fano2425Compress.FSparse4
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough13824 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 13824 := by
  have p13312 : Prefix (block B A) H m 13312 := prefixThrough13312 coh sub hh
  have p13336 : Prefix (block B A) H m 13336 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p13312 s208_0
  have p13360 : Prefix (block B A) H m 13360 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p13336 s208_24
  have p13376 : Prefix (block B A) H m 13376 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p13360 s208_48
  have p13400 : Prefix (block B A) H m 13400 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p13376 s209_0
  have p13424 : Prefix (block B A) H m 13424 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p13400 s209_24
  have p13440 : Prefix (block B A) H m 13440 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p13424 s209_48
  have p13464 : Prefix (block B A) H m 13464 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p13440 s210_0
  have p13488 : Prefix (block B A) H m 13488 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p13464 s210_24
  have p13504 : Prefix (block B A) H m 13504 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p13488 s210_48
  have p13528 : Prefix (block B A) H m 13528 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p13504 s211_0
  have p13552 : Prefix (block B A) H m 13552 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p13528 s211_24
  have p13568 : Prefix (block B A) H m 13568 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p13552 s211_48
  have p13592 : Prefix (block B A) H m 13592 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p13568 s212_0
  have p13616 : Prefix (block B A) H m 13616 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p13592 s212_24
  have p13632 : Prefix (block B A) H m 13632 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p13616 s212_48
  have p13656 : Prefix (block B A) H m 13656 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p13632 s213_0
  have p13680 : Prefix (block B A) H m 13680 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p13656 s213_24
  have p13696 : Prefix (block B A) H m 13696 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p13680 s213_48
  have p13720 : Prefix (block B A) H m 13720 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p13696 s214_0
  have p13744 : Prefix (block B A) H m 13744 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p13720 s214_24
  have p13760 : Prefix (block B A) H m 13760 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p13744 s214_48
  have p13784 : Prefix (block B A) H m 13784 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p13760 s215_0
  have p13808 : Prefix (block B A) H m 13808 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p13784 s215_24
  have p13824 : Prefix (block B A) H m 13824 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p13808 s215_48
  exact p13824

end ShanDenseSearch.Fano2425Compress.FSparse4
