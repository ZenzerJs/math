import FSparse3Split325x24
import FSparse3Split326x24
import FSparse3Split327x24
import FSparse3Split328x24
import FSparse3Split329x24
import FSparse3Split330x24
import FSparse3Split331x24
import FSparse3Split332x24
import FSparse3Split333x24
import FSparse3Join18

namespace ShanDenseSearch.Fano2425Compress.FSparse3
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough21336 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 21336 := by
  have p20824 : Prefix (block B A) H m 20824 := prefixThrough20824 coh sub hh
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
  have p21016 : Prefix (block B A) H m 21016 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p20992 s328_0
  have p21040 : Prefix (block B A) H m 21040 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p21016 s328_24
  have p21056 : Prefix (block B A) H m 21056 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p21040 s328_48
  have p21080 : Prefix (block B A) H m 21080 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p21056 s329_0
  have p21104 : Prefix (block B A) H m 21104 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p21080 s329_24
  have p21120 : Prefix (block B A) H m 21120 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p21104 s329_48
  have p21144 : Prefix (block B A) H m 21144 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p21120 s330_0
  have p21168 : Prefix (block B A) H m 21168 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p21144 s330_24
  have p21184 : Prefix (block B A) H m 21184 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p21168 s330_48
  have p21208 : Prefix (block B A) H m 21208 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p21184 s331_0
  have p21232 : Prefix (block B A) H m 21232 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p21208 s331_24
  have p21248 : Prefix (block B A) H m 21248 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p21232 s331_48
  have p21272 : Prefix (block B A) H m 21272 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p21248 s332_0
  have p21296 : Prefix (block B A) H m 21296 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p21272 s332_24
  have p21312 : Prefix (block B A) H m 21312 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p21296 s332_48
  have p21336 : Prefix (block B A) H m 21336 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p21312 s333_0
  exact p21336

end ShanDenseSearch.Fano2425Compress.FSparse3
