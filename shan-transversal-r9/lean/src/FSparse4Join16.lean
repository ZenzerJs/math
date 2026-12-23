import FSparse4Split224x24
import FSparse4Split225x24
import FSparse4Split226x24
import FSparse4Split227x24
import FSparse4Split228x24
import FSparse4Split229x24
import FSparse4Split230x24
import FSparse4Split231x24
import FSparse4Join15

namespace ShanDenseSearch.Fano2425Compress.FSparse4
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough14848 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 14848 := by
  have p14336 : Prefix (block B A) H m 14336 := prefixThrough14336 coh sub hh
  have p14360 : Prefix (block B A) H m 14360 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p14336 s224_0
  have p14384 : Prefix (block B A) H m 14384 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p14360 s224_24
  have p14400 : Prefix (block B A) H m 14400 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p14384 s224_48
  have p14424 : Prefix (block B A) H m 14424 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p14400 s225_0
  have p14448 : Prefix (block B A) H m 14448 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p14424 s225_24
  have p14464 : Prefix (block B A) H m 14464 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p14448 s225_48
  have p14488 : Prefix (block B A) H m 14488 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p14464 s226_0
  have p14512 : Prefix (block B A) H m 14512 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p14488 s226_24
  have p14528 : Prefix (block B A) H m 14528 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p14512 s226_48
  have p14552 : Prefix (block B A) H m 14552 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p14528 s227_0
  have p14576 : Prefix (block B A) H m 14576 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p14552 s227_24
  have p14592 : Prefix (block B A) H m 14592 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p14576 s227_48
  have p14616 : Prefix (block B A) H m 14616 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p14592 s228_0
  have p14640 : Prefix (block B A) H m 14640 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p14616 s228_24
  have p14656 : Prefix (block B A) H m 14656 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p14640 s228_48
  have p14680 : Prefix (block B A) H m 14680 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p14656 s229_0
  have p14704 : Prefix (block B A) H m 14704 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p14680 s229_24
  have p14720 : Prefix (block B A) H m 14720 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p14704 s229_48
  have p14744 : Prefix (block B A) H m 14744 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p14720 s230_0
  have p14768 : Prefix (block B A) H m 14768 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p14744 s230_24
  have p14784 : Prefix (block B A) H m 14784 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p14768 s230_48
  have p14808 : Prefix (block B A) H m 14808 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p14784 s231_0
  have p14832 : Prefix (block B A) H m 14832 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p14808 s231_24
  have p14848 : Prefix (block B A) H m 14848 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p14832 s231_48
  exact p14848

end ShanDenseSearch.Fano2425Compress.FSparse4
