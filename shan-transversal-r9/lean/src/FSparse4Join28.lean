import FSparse4Split320x24
import FSparse4Split321x24
import FSparse4Split322x24
import FSparse4Split323x24
import FSparse4Split324x24
import FSparse4Split325x24
import FSparse4Split326x24
import FSparse4Split327x24
import FSparse4Join27

namespace ShanDenseSearch.Fano2425Compress.FSparse4
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough20992 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 20992 := by
  have p20480 : Prefix (block B A) H m 20480 := prefixThrough20480 coh sub hh
  have p20504 : Prefix (block B A) H m 20504 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p20480 s320_0
  have p20528 : Prefix (block B A) H m 20528 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p20504 s320_24
  have p20544 : Prefix (block B A) H m 20544 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p20528 s320_48
  have p20568 : Prefix (block B A) H m 20568 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p20544 s321_0
  have p20592 : Prefix (block B A) H m 20592 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p20568 s321_24
  have p20608 : Prefix (block B A) H m 20608 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p20592 s321_48
  have p20632 : Prefix (block B A) H m 20632 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p20608 s322_0
  have p20656 : Prefix (block B A) H m 20656 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p20632 s322_24
  have p20672 : Prefix (block B A) H m 20672 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p20656 s322_48
  have p20696 : Prefix (block B A) H m 20696 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p20672 s323_0
  have p20720 : Prefix (block B A) H m 20720 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p20696 s323_24
  have p20736 : Prefix (block B A) H m 20736 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p20720 s323_48
  have p20760 : Prefix (block B A) H m 20760 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p20736 s324_0
  have p20784 : Prefix (block B A) H m 20784 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p20760 s324_24
  have p20800 : Prefix (block B A) H m 20800 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p20784 s324_48
  have p20824 : Prefix (block B A) H m 20824 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p20800 s325_0
  have p20848 : Prefix (block B A) H m 20848 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p20824 s325_24
  have p20864 : Prefix (block B A) H m 20864 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p20848 s325_48
  have p20888 : Prefix (block B A) H m 20888 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p20864 s326_0
  have p20912 : Prefix (block B A) H m 20912 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p20888 s326_24
  have p20928 : Prefix (block B A) H m 20928 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p20912 s326_48
  have p20952 : Prefix (block B A) H m 20952 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p20928 s327_0
  have p20976 : Prefix (block B A) H m 20976 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p20952 s327_24
  have p20992 : Prefix (block B A) H m 20992 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p20976 s327_48
  exact p20992

end ShanDenseSearch.Fano2425Compress.FSparse4
