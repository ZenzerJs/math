import FSparse10C12
import FSparse10C13
import FSparse10C14
import FSparse10C15
import FSparse10C16
import FSparse10C17
import FSparse10Join1

namespace ShanDenseSearch.Fano2425Compress.FSparse10
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough4608 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 4608 := by
  have p3072 : Prefix (block B A) H m 3072 := prefixThrough3072 coh sub hh
  have p3136 : Prefix (block B A) H m 3136 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p3072 test48
  have p3200 : Prefix (block B A) H m 3200 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p3136 test49
  have p3264 : Prefix (block B A) H m 3264 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p3200 test50
  have p3328 : Prefix (block B A) H m 3328 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p3264 test51
  have p3392 : Prefix (block B A) H m 3392 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p3328 test52
  have p3456 : Prefix (block B A) H m 3456 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p3392 test53
  have p3520 : Prefix (block B A) H m 3520 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p3456 test54
  have p3584 : Prefix (block B A) H m 3584 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p3520 test55
  have p3648 : Prefix (block B A) H m 3648 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p3584 test56
  have p3712 : Prefix (block B A) H m 3712 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p3648 test57
  have p3776 : Prefix (block B A) H m 3776 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p3712 test58
  have p3840 : Prefix (block B A) H m 3840 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p3776 test59
  have p3904 : Prefix (block B A) H m 3904 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p3840 test60
  have p3968 : Prefix (block B A) H m 3968 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p3904 test61
  have p4032 : Prefix (block B A) H m 4032 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p3968 test62
  have p4096 : Prefix (block B A) H m 4096 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p4032 test63
  have p4160 : Prefix (block B A) H m 4160 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p4096 test64
  have p4224 : Prefix (block B A) H m 4224 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p4160 test65
  have p4288 : Prefix (block B A) H m 4288 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p4224 test66
  have p4352 : Prefix (block B A) H m 4352 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p4288 test67
  have p4416 : Prefix (block B A) H m 4416 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p4352 test68
  have p4480 : Prefix (block B A) H m 4480 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p4416 test69
  have p4544 : Prefix (block B A) H m 4544 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p4480 test70
  have p4608 : Prefix (block B A) H m 4608 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p4544 test71
  exact p4608

end ShanDenseSearch.Fano2425Compress.FSparse10
