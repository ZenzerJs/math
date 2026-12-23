import FSparse10Split327x20
import FSparse10Split328x20
import FSparse10Split329x20
import FSparse10Split330x20
import FSparse10Split331x20
import FSparse10Split332x20
import FSparse10Join21

namespace ShanDenseSearch.Fano2425Compress.FSparse10
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough21312 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 21312 := by
  have p20928 : Prefix (block B A) H m 20928 := prefixThrough20928 coh sub hh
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
  have p21140 : Prefix (block B A) H m 21140 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21120 s330_0
  have p21160 : Prefix (block B A) H m 21160 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21140 s330_20
  have p21180 : Prefix (block B A) H m 21180 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21160 s330_40
  have p21184 : Prefix (block B A) H m 21184 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p21180 s330_60
  have p21204 : Prefix (block B A) H m 21204 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21184 s331_0
  have p21224 : Prefix (block B A) H m 21224 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21204 s331_20
  have p21244 : Prefix (block B A) H m 21244 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21224 s331_40
  have p21248 : Prefix (block B A) H m 21248 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p21244 s331_60
  have p21268 : Prefix (block B A) H m 21268 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21248 s332_0
  have p21288 : Prefix (block B A) H m 21288 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21268 s332_20
  have p21308 : Prefix (block B A) H m 21308 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21288 s332_40
  have p21312 : Prefix (block B A) H m 21312 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p21308 s332_60
  exact p21312

end ShanDenseSearch.Fano2425Compress.FSparse10
