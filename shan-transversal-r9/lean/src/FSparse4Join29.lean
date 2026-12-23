import FSparse4Split328x24
import FSparse4Split329x24
import FSparse4Split330x24
import FSparse4Split331x24
import FSparse4Split332x24
import FSparse4Split333x24
import FSparse4Split334x24
import FSparse4Split335x24
import FSparse4Join28

namespace ShanDenseSearch.Fano2425Compress.FSparse4
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough21504 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 21504 := by
  have p20992 : Prefix (block B A) H m 20992 := prefixThrough20992 coh sub hh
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
  have p21360 : Prefix (block B A) H m 21360 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p21336 s333_24
  have p21376 : Prefix (block B A) H m 21376 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p21360 s333_48
  have p21400 : Prefix (block B A) H m 21400 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p21376 s334_0
  have p21424 : Prefix (block B A) H m 21424 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p21400 s334_24
  have p21440 : Prefix (block B A) H m 21440 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p21424 s334_48
  have p21464 : Prefix (block B A) H m 21464 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p21440 s335_0
  have p21488 : Prefix (block B A) H m 21488 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p21464 s335_24
  have p21504 : Prefix (block B A) H m 21504 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p21488 s335_48
  exact p21504

end ShanDenseSearch.Fano2425Compress.FSparse4
