import FSparse10Split321x20
import FSparse10Split322x20
import FSparse10Split323x20
import FSparse10Split324x20
import FSparse10Split325x20
import FSparse10Split326x20
import FSparse10Join20

namespace ShanDenseSearch.Fano2425Compress.FSparse10
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough20928 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 20928 := by
  have p20544 : Prefix (block B A) H m 20544 := prefixThrough20544 coh sub hh
  have p20564 : Prefix (block B A) H m 20564 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20544 s321_0
  have p20584 : Prefix (block B A) H m 20584 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20564 s321_20
  have p20604 : Prefix (block B A) H m 20604 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20584 s321_40
  have p20608 : Prefix (block B A) H m 20608 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p20604 s321_60
  have p20628 : Prefix (block B A) H m 20628 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20608 s322_0
  have p20648 : Prefix (block B A) H m 20648 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20628 s322_20
  have p20668 : Prefix (block B A) H m 20668 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20648 s322_40
  have p20672 : Prefix (block B A) H m 20672 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p20668 s322_60
  have p20692 : Prefix (block B A) H m 20692 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20672 s323_0
  have p20712 : Prefix (block B A) H m 20712 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20692 s323_20
  have p20732 : Prefix (block B A) H m 20732 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20712 s323_40
  have p20736 : Prefix (block B A) H m 20736 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p20732 s323_60
  have p20756 : Prefix (block B A) H m 20756 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20736 s324_0
  have p20776 : Prefix (block B A) H m 20776 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20756 s324_20
  have p20796 : Prefix (block B A) H m 20796 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20776 s324_40
  have p20800 : Prefix (block B A) H m 20800 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p20796 s324_60
  have p20820 : Prefix (block B A) H m 20820 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20800 s325_0
  have p20840 : Prefix (block B A) H m 20840 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20820 s325_20
  have p20860 : Prefix (block B A) H m 20860 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20840 s325_40
  have p20864 : Prefix (block B A) H m 20864 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p20860 s325_60
  have p20884 : Prefix (block B A) H m 20884 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20864 s326_0
  have p20904 : Prefix (block B A) H m 20904 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20884 s326_20
  have p20924 : Prefix (block B A) H m 20924 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20904 s326_40
  have p20928 : Prefix (block B A) H m 20928 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p20924 s326_60
  exact p20928

end ShanDenseSearch.Fano2425Compress.FSparse10
