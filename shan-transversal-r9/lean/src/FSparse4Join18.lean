import FSparse4Split240x24
import FSparse4Split241x24
import FSparse4Split242x24
import FSparse4Split243x24
import FSparse4Split244x24
import FSparse4Split245x24
import FSparse4Split246x24
import FSparse4Split247x24
import FSparse4Join17

namespace ShanDenseSearch.Fano2425Compress.FSparse4
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough15872 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 15872 := by
  have p15360 : Prefix (block B A) H m 15360 := prefixThrough15360 coh sub hh
  have p15384 : Prefix (block B A) H m 15384 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p15360 s240_0
  have p15408 : Prefix (block B A) H m 15408 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p15384 s240_24
  have p15424 : Prefix (block B A) H m 15424 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p15408 s240_48
  have p15448 : Prefix (block B A) H m 15448 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p15424 s241_0
  have p15472 : Prefix (block B A) H m 15472 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p15448 s241_24
  have p15488 : Prefix (block B A) H m 15488 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p15472 s241_48
  have p15512 : Prefix (block B A) H m 15512 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p15488 s242_0
  have p15536 : Prefix (block B A) H m 15536 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p15512 s242_24
  have p15552 : Prefix (block B A) H m 15552 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p15536 s242_48
  have p15576 : Prefix (block B A) H m 15576 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p15552 s243_0
  have p15600 : Prefix (block B A) H m 15600 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p15576 s243_24
  have p15616 : Prefix (block B A) H m 15616 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p15600 s243_48
  have p15640 : Prefix (block B A) H m 15640 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p15616 s244_0
  have p15664 : Prefix (block B A) H m 15664 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p15640 s244_24
  have p15680 : Prefix (block B A) H m 15680 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p15664 s244_48
  have p15704 : Prefix (block B A) H m 15704 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p15680 s245_0
  have p15728 : Prefix (block B A) H m 15728 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p15704 s245_24
  have p15744 : Prefix (block B A) H m 15744 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p15728 s245_48
  have p15768 : Prefix (block B A) H m 15768 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p15744 s246_0
  have p15792 : Prefix (block B A) H m 15792 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p15768 s246_24
  have p15808 : Prefix (block B A) H m 15808 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p15792 s246_48
  have p15832 : Prefix (block B A) H m 15832 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p15808 s247_0
  have p15856 : Prefix (block B A) H m 15856 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p15832 s247_24
  have p15872 : Prefix (block B A) H m 15872 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p15856 s247_48
  exact p15872

end ShanDenseSearch.Fano2425Compress.FSparse4
