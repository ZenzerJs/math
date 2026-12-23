import FSparse4Split352x24
import FSparse4Split353x24
import FSparse4Split354x24
import FSparse4Join31

namespace ShanDenseSearch.Fano2425Compress.FSparse4
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough22670 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 22670 := by
  have p22528 : Prefix (block B A) H m 22528 := prefixThrough22528 coh sub hh
  have p22552 : Prefix (block B A) H m 22552 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p22528 s352_0
  have p22576 : Prefix (block B A) H m 22576 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p22552 s352_24
  have p22592 : Prefix (block B A) H m 22592 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p22576 s352_48
  have p22616 : Prefix (block B A) H m 22616 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p22592 s353_0
  have p22640 : Prefix (block B A) H m 22640 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p22616 s353_24
  have p22656 : Prefix (block B A) H m 22656 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p22640 s353_48
  have p22670 : Prefix (block B A) H m 22670 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=14) checkedE coh sub hh p22656 s354_0
  exact p22670

end ShanDenseSearch.Fano2425Compress.FSparse4
