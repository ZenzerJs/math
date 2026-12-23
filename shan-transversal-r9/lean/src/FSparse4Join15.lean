import FSparse4Split216x24
import FSparse4Split217x24
import FSparse4Split218x24
import FSparse4Split219x24
import FSparse4Split220x24
import FSparse4Split221x24
import FSparse4Split222x24
import FSparse4Split223x24
import FSparse4Join14

namespace ShanDenseSearch.Fano2425Compress.FSparse4
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough14336 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 14336 := by
  have p13824 : Prefix (block B A) H m 13824 := prefixThrough13824 coh sub hh
  have p13848 : Prefix (block B A) H m 13848 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p13824 s216_0
  have p13872 : Prefix (block B A) H m 13872 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p13848 s216_24
  have p13888 : Prefix (block B A) H m 13888 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p13872 s216_48
  have p13912 : Prefix (block B A) H m 13912 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p13888 s217_0
  have p13936 : Prefix (block B A) H m 13936 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p13912 s217_24
  have p13952 : Prefix (block B A) H m 13952 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p13936 s217_48
  have p13976 : Prefix (block B A) H m 13976 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p13952 s218_0
  have p14000 : Prefix (block B A) H m 14000 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p13976 s218_24
  have p14016 : Prefix (block B A) H m 14016 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p14000 s218_48
  have p14040 : Prefix (block B A) H m 14040 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p14016 s219_0
  have p14064 : Prefix (block B A) H m 14064 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p14040 s219_24
  have p14080 : Prefix (block B A) H m 14080 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p14064 s219_48
  have p14104 : Prefix (block B A) H m 14104 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p14080 s220_0
  have p14128 : Prefix (block B A) H m 14128 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p14104 s220_24
  have p14144 : Prefix (block B A) H m 14144 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p14128 s220_48
  have p14168 : Prefix (block B A) H m 14168 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p14144 s221_0
  have p14192 : Prefix (block B A) H m 14192 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p14168 s221_24
  have p14208 : Prefix (block B A) H m 14208 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p14192 s221_48
  have p14232 : Prefix (block B A) H m 14232 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p14208 s222_0
  have p14256 : Prefix (block B A) H m 14256 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p14232 s222_24
  have p14272 : Prefix (block B A) H m 14272 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p14256 s222_48
  have p14296 : Prefix (block B A) H m 14296 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p14272 s223_0
  have p14320 : Prefix (block B A) H m 14320 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p14296 s223_24
  have p14336 : Prefix (block B A) H m 14336 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p14320 s223_48
  exact p14336

end ShanDenseSearch.Fano2425Compress.FSparse4
