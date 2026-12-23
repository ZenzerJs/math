import FSparse9Split234x20
import FSparse9Split235x20
import FSparse9Split236x20
import FSparse9Split237x20
import FSparse9Split238x20
import FSparse9Split239x20
import FSparse9Join10

namespace ShanDenseSearch.Fano2425Compress.FSparse9
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough15360 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 15360 := by
  have p14976 : Prefix (block B A) H m 14976 := prefixThrough14976 coh sub hh
  have p14996 : Prefix (block B A) H m 14996 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p14976 s234_0
  have p15016 : Prefix (block B A) H m 15016 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p14996 s234_20
  have p15036 : Prefix (block B A) H m 15036 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p15016 s234_40
  have p15040 : Prefix (block B A) H m 15040 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p15036 s234_60
  have p15060 : Prefix (block B A) H m 15060 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p15040 s235_0
  have p15080 : Prefix (block B A) H m 15080 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p15060 s235_20
  have p15100 : Prefix (block B A) H m 15100 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p15080 s235_40
  have p15104 : Prefix (block B A) H m 15104 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p15100 s235_60
  have p15124 : Prefix (block B A) H m 15124 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p15104 s236_0
  have p15144 : Prefix (block B A) H m 15144 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p15124 s236_20
  have p15164 : Prefix (block B A) H m 15164 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p15144 s236_40
  have p15168 : Prefix (block B A) H m 15168 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p15164 s236_60
  have p15188 : Prefix (block B A) H m 15188 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p15168 s237_0
  have p15208 : Prefix (block B A) H m 15208 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p15188 s237_20
  have p15228 : Prefix (block B A) H m 15228 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p15208 s237_40
  have p15232 : Prefix (block B A) H m 15232 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p15228 s237_60
  have p15252 : Prefix (block B A) H m 15252 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p15232 s238_0
  have p15272 : Prefix (block B A) H m 15272 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p15252 s238_20
  have p15292 : Prefix (block B A) H m 15292 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p15272 s238_40
  have p15296 : Prefix (block B A) H m 15296 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p15292 s238_60
  have p15316 : Prefix (block B A) H m 15316 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p15296 s239_0
  have p15336 : Prefix (block B A) H m 15336 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p15316 s239_20
  have p15356 : Prefix (block B A) H m 15356 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p15336 s239_40
  have p15360 : Prefix (block B A) H m 15360 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p15356 s239_60
  exact p15360

end ShanDenseSearch.Fano2425Compress.FSparse9
