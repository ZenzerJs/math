import FSparse10Split345x20
import FSparse10Split346x20
import FSparse10Split347x20
import FSparse10Split348x20
import FSparse10Split349x20
import FSparse10Split350x20
import FSparse10Join24

namespace ShanDenseSearch.Fano2425Compress.FSparse10
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough22464 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 22464 := by
  have p22080 : Prefix (block B A) H m 22080 := prefixThrough22080 coh sub hh
  have p22100 : Prefix (block B A) H m 22100 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22080 s345_0
  have p22120 : Prefix (block B A) H m 22120 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22100 s345_20
  have p22140 : Prefix (block B A) H m 22140 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22120 s345_40
  have p22144 : Prefix (block B A) H m 22144 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p22140 s345_60
  have p22164 : Prefix (block B A) H m 22164 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22144 s346_0
  have p22184 : Prefix (block B A) H m 22184 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22164 s346_20
  have p22204 : Prefix (block B A) H m 22204 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22184 s346_40
  have p22208 : Prefix (block B A) H m 22208 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p22204 s346_60
  have p22228 : Prefix (block B A) H m 22228 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22208 s347_0
  have p22248 : Prefix (block B A) H m 22248 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22228 s347_20
  have p22268 : Prefix (block B A) H m 22268 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22248 s347_40
  have p22272 : Prefix (block B A) H m 22272 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p22268 s347_60
  have p22292 : Prefix (block B A) H m 22292 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22272 s348_0
  have p22312 : Prefix (block B A) H m 22312 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22292 s348_20
  have p22332 : Prefix (block B A) H m 22332 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22312 s348_40
  have p22336 : Prefix (block B A) H m 22336 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p22332 s348_60
  have p22356 : Prefix (block B A) H m 22356 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22336 s349_0
  have p22376 : Prefix (block B A) H m 22376 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22356 s349_20
  have p22396 : Prefix (block B A) H m 22396 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22376 s349_40
  have p22400 : Prefix (block B A) H m 22400 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p22396 s349_60
  have p22420 : Prefix (block B A) H m 22420 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22400 s350_0
  have p22440 : Prefix (block B A) H m 22440 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22420 s350_20
  have p22460 : Prefix (block B A) H m 22460 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22440 s350_40
  have p22464 : Prefix (block B A) H m 22464 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p22460 s350_60
  exact p22464

end ShanDenseSearch.Fano2425Compress.FSparse10
