import FSparse9Split342x20
import FSparse9Split343x20
import FSparse9Split344x20
import FSparse9Split345x20
import FSparse9Split346x20
import FSparse9Split347x20
import FSparse9Join28

namespace ShanDenseSearch.Fano2425Compress.FSparse9
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough22272 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 22272 := by
  have p21888 : Prefix (block B A) H m 21888 := prefixThrough21888 coh sub hh
  have p21908 : Prefix (block B A) H m 21908 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21888 s342_0
  have p21928 : Prefix (block B A) H m 21928 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21908 s342_20
  have p21948 : Prefix (block B A) H m 21948 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21928 s342_40
  have p21952 : Prefix (block B A) H m 21952 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p21948 s342_60
  have p21972 : Prefix (block B A) H m 21972 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21952 s343_0
  have p21992 : Prefix (block B A) H m 21992 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21972 s343_20
  have p22012 : Prefix (block B A) H m 22012 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21992 s343_40
  have p22016 : Prefix (block B A) H m 22016 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p22012 s343_60
  have p22036 : Prefix (block B A) H m 22036 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22016 s344_0
  have p22056 : Prefix (block B A) H m 22056 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22036 s344_20
  have p22076 : Prefix (block B A) H m 22076 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22056 s344_40
  have p22080 : Prefix (block B A) H m 22080 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p22076 s344_60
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
  exact p22272

end ShanDenseSearch.Fano2425Compress.FSparse9
