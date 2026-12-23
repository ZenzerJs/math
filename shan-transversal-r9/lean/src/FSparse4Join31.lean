import FSparse4Split344x24
import FSparse4Split345x24
import FSparse4Split346x24
import FSparse4Split347x24
import FSparse4Split348x24
import FSparse4Split349x24
import FSparse4Split350x24
import FSparse4Split351x24
import FSparse4Join30

namespace ShanDenseSearch.Fano2425Compress.FSparse4
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough22528 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 22528 := by
  have p22016 : Prefix (block B A) H m 22016 := prefixThrough22016 coh sub hh
  have p22040 : Prefix (block B A) H m 22040 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p22016 s344_0
  have p22064 : Prefix (block B A) H m 22064 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p22040 s344_24
  have p22080 : Prefix (block B A) H m 22080 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p22064 s344_48
  have p22104 : Prefix (block B A) H m 22104 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p22080 s345_0
  have p22128 : Prefix (block B A) H m 22128 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p22104 s345_24
  have p22144 : Prefix (block B A) H m 22144 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p22128 s345_48
  have p22168 : Prefix (block B A) H m 22168 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p22144 s346_0
  have p22192 : Prefix (block B A) H m 22192 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p22168 s346_24
  have p22208 : Prefix (block B A) H m 22208 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p22192 s346_48
  have p22232 : Prefix (block B A) H m 22232 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p22208 s347_0
  have p22256 : Prefix (block B A) H m 22256 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p22232 s347_24
  have p22272 : Prefix (block B A) H m 22272 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p22256 s347_48
  have p22296 : Prefix (block B A) H m 22296 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p22272 s348_0
  have p22320 : Prefix (block B A) H m 22320 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p22296 s348_24
  have p22336 : Prefix (block B A) H m 22336 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p22320 s348_48
  have p22360 : Prefix (block B A) H m 22360 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p22336 s349_0
  have p22384 : Prefix (block B A) H m 22384 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p22360 s349_24
  have p22400 : Prefix (block B A) H m 22400 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p22384 s349_48
  have p22424 : Prefix (block B A) H m 22424 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p22400 s350_0
  have p22448 : Prefix (block B A) H m 22448 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p22424 s350_24
  have p22464 : Prefix (block B A) H m 22464 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p22448 s350_48
  have p22488 : Prefix (block B A) H m 22488 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p22464 s351_0
  have p22512 : Prefix (block B A) H m 22512 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p22488 s351_24
  have p22528 : Prefix (block B A) H m 22528 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p22512 s351_48
  exact p22528

end ShanDenseSearch.Fano2425Compress.FSparse4
