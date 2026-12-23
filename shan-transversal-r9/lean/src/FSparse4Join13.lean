import FSparse4Split200x24
import FSparse4Split201x24
import FSparse4Split202x24
import FSparse4Split203x24
import FSparse4Split204x24
import FSparse4Split205x24
import FSparse4Split206x24
import FSparse4Split207x24
import FSparse4Join12

namespace ShanDenseSearch.Fano2425Compress.FSparse4
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough13312 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 13312 := by
  have p12800 : Prefix (block B A) H m 12800 := prefixThrough12800 coh sub hh
  have p12824 : Prefix (block B A) H m 12824 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p12800 s200_0
  have p12848 : Prefix (block B A) H m 12848 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p12824 s200_24
  have p12864 : Prefix (block B A) H m 12864 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p12848 s200_48
  have p12888 : Prefix (block B A) H m 12888 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p12864 s201_0
  have p12912 : Prefix (block B A) H m 12912 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p12888 s201_24
  have p12928 : Prefix (block B A) H m 12928 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p12912 s201_48
  have p12952 : Prefix (block B A) H m 12952 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p12928 s202_0
  have p12976 : Prefix (block B A) H m 12976 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p12952 s202_24
  have p12992 : Prefix (block B A) H m 12992 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p12976 s202_48
  have p13016 : Prefix (block B A) H m 13016 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p12992 s203_0
  have p13040 : Prefix (block B A) H m 13040 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p13016 s203_24
  have p13056 : Prefix (block B A) H m 13056 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p13040 s203_48
  have p13080 : Prefix (block B A) H m 13080 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p13056 s204_0
  have p13104 : Prefix (block B A) H m 13104 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p13080 s204_24
  have p13120 : Prefix (block B A) H m 13120 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p13104 s204_48
  have p13144 : Prefix (block B A) H m 13144 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p13120 s205_0
  have p13168 : Prefix (block B A) H m 13168 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p13144 s205_24
  have p13184 : Prefix (block B A) H m 13184 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p13168 s205_48
  have p13208 : Prefix (block B A) H m 13208 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p13184 s206_0
  have p13232 : Prefix (block B A) H m 13232 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p13208 s206_24
  have p13248 : Prefix (block B A) H m 13248 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p13232 s206_48
  have p13272 : Prefix (block B A) H m 13272 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p13248 s207_0
  have p13296 : Prefix (block B A) H m 13296 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p13272 s207_24
  have p13312 : Prefix (block B A) H m 13312 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p13296 s207_48
  exact p13312

end ShanDenseSearch.Fano2425Compress.FSparse4
