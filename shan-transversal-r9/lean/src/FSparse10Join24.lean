import FSparse10Split339x20
import FSparse10Split340x20
import FSparse10Split341x20
import FSparse10Split342x20
import FSparse10Split343x20
import FSparse10Split344x20
import FSparse10Join23

namespace ShanDenseSearch.Fano2425Compress.FSparse10
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough22080 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 22080 := by
  have p21696 : Prefix (block B A) H m 21696 := prefixThrough21696 coh sub hh
  have p21716 : Prefix (block B A) H m 21716 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21696 s339_0
  have p21736 : Prefix (block B A) H m 21736 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21716 s339_20
  have p21756 : Prefix (block B A) H m 21756 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21736 s339_40
  have p21760 : Prefix (block B A) H m 21760 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p21756 s339_60
  have p21780 : Prefix (block B A) H m 21780 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21760 s340_0
  have p21800 : Prefix (block B A) H m 21800 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21780 s340_20
  have p21820 : Prefix (block B A) H m 21820 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21800 s340_40
  have p21824 : Prefix (block B A) H m 21824 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p21820 s340_60
  have p21844 : Prefix (block B A) H m 21844 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21824 s341_0
  have p21864 : Prefix (block B A) H m 21864 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21844 s341_20
  have p21884 : Prefix (block B A) H m 21884 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21864 s341_40
  have p21888 : Prefix (block B A) H m 21888 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p21884 s341_60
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
  exact p22080

end ShanDenseSearch.Fano2425Compress.FSparse10
