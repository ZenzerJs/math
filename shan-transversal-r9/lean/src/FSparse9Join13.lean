import FSparse9Split246x20
import FSparse9Split247x20
import FSparse9Split248x20
import FSparse9Split249x20
import FSparse9Split250x20
import FSparse9Split251x20
import FSparse9Join12

namespace ShanDenseSearch.Fano2425Compress.FSparse9
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough16128 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 16128 := by
  have p15744 : Prefix (block B A) H m 15744 := prefixThrough15744 coh sub hh
  have p15764 : Prefix (block B A) H m 15764 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p15744 s246_0
  have p15784 : Prefix (block B A) H m 15784 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p15764 s246_20
  have p15804 : Prefix (block B A) H m 15804 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p15784 s246_40
  have p15808 : Prefix (block B A) H m 15808 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p15804 s246_60
  have p15828 : Prefix (block B A) H m 15828 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p15808 s247_0
  have p15848 : Prefix (block B A) H m 15848 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p15828 s247_20
  have p15868 : Prefix (block B A) H m 15868 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p15848 s247_40
  have p15872 : Prefix (block B A) H m 15872 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p15868 s247_60
  have p15892 : Prefix (block B A) H m 15892 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p15872 s248_0
  have p15912 : Prefix (block B A) H m 15912 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p15892 s248_20
  have p15932 : Prefix (block B A) H m 15932 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p15912 s248_40
  have p15936 : Prefix (block B A) H m 15936 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p15932 s248_60
  have p15956 : Prefix (block B A) H m 15956 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p15936 s249_0
  have p15976 : Prefix (block B A) H m 15976 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p15956 s249_20
  have p15996 : Prefix (block B A) H m 15996 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p15976 s249_40
  have p16000 : Prefix (block B A) H m 16000 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p15996 s249_60
  have p16020 : Prefix (block B A) H m 16020 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p16000 s250_0
  have p16040 : Prefix (block B A) H m 16040 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p16020 s250_20
  have p16060 : Prefix (block B A) H m 16060 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p16040 s250_40
  have p16064 : Prefix (block B A) H m 16064 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p16060 s250_60
  have p16084 : Prefix (block B A) H m 16084 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p16064 s251_0
  have p16104 : Prefix (block B A) H m 16104 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p16084 s251_20
  have p16124 : Prefix (block B A) H m 16124 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p16104 s251_40
  have p16128 : Prefix (block B A) H m 16128 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p16124 s251_60
  exact p16128

end ShanDenseSearch.Fano2425Compress.FSparse9
