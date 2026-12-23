import FSparse9Split330x20
import FSparse9Split331x20
import FSparse9Split332x20
import FSparse9Split333x20
import FSparse9Split334x20
import FSparse9Split335x20
import FSparse9Join26

namespace ShanDenseSearch.Fano2425Compress.FSparse9
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough21504 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 21504 := by
  have p21120 : Prefix (block B A) H m 21120 := prefixThrough21120 coh sub hh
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
  have p21332 : Prefix (block B A) H m 21332 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21312 s333_0
  have p21352 : Prefix (block B A) H m 21352 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21332 s333_20
  have p21372 : Prefix (block B A) H m 21372 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21352 s333_40
  have p21376 : Prefix (block B A) H m 21376 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p21372 s333_60
  have p21396 : Prefix (block B A) H m 21396 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21376 s334_0
  have p21416 : Prefix (block B A) H m 21416 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21396 s334_20
  have p21436 : Prefix (block B A) H m 21436 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21416 s334_40
  have p21440 : Prefix (block B A) H m 21440 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p21436 s334_60
  have p21460 : Prefix (block B A) H m 21460 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21440 s335_0
  have p21480 : Prefix (block B A) H m 21480 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21460 s335_20
  have p21500 : Prefix (block B A) H m 21500 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21480 s335_40
  have p21504 : Prefix (block B A) H m 21504 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p21500 s335_60
  exact p21504

end ShanDenseSearch.Fano2425Compress.FSparse9
