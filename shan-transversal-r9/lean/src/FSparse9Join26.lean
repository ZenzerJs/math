import FSparse9Split324x20
import FSparse9Split325x20
import FSparse9Split326x20
import FSparse9Split327x20
import FSparse9Split328x20
import FSparse9Split329x20
import FSparse9Join25

namespace ShanDenseSearch.Fano2425Compress.FSparse9
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough21120 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 21120 := by
  have p20736 : Prefix (block B A) H m 20736 := prefixThrough20736 coh sub hh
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
  have p20948 : Prefix (block B A) H m 20948 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20928 s327_0
  have p20968 : Prefix (block B A) H m 20968 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20948 s327_20
  have p20988 : Prefix (block B A) H m 20988 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20968 s327_40
  have p20992 : Prefix (block B A) H m 20992 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p20988 s327_60
  have p21012 : Prefix (block B A) H m 21012 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20992 s328_0
  have p21032 : Prefix (block B A) H m 21032 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21012 s328_20
  have p21052 : Prefix (block B A) H m 21052 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21032 s328_40
  have p21056 : Prefix (block B A) H m 21056 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p21052 s328_60
  have p21076 : Prefix (block B A) H m 21076 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21056 s329_0
  have p21096 : Prefix (block B A) H m 21096 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21076 s329_20
  have p21116 : Prefix (block B A) H m 21116 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21096 s329_40
  have p21120 : Prefix (block B A) H m 21120 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p21116 s329_60
  exact p21120

end ShanDenseSearch.Fano2425Compress.FSparse9
