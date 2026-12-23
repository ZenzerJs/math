import FSparse4Split232x24
import FSparse4Split233x24
import FSparse4Split234x24
import FSparse4Split235x24
import FSparse4Split236x24
import FSparse4Split237x24
import FSparse4Split238x24
import FSparse4Split239x24
import FSparse4Join16

namespace ShanDenseSearch.Fano2425Compress.FSparse4
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough15360 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 15360 := by
  have p14848 : Prefix (block B A) H m 14848 := prefixThrough14848 coh sub hh
  have p14872 : Prefix (block B A) H m 14872 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p14848 s232_0
  have p14896 : Prefix (block B A) H m 14896 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p14872 s232_24
  have p14912 : Prefix (block B A) H m 14912 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p14896 s232_48
  have p14936 : Prefix (block B A) H m 14936 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p14912 s233_0
  have p14960 : Prefix (block B A) H m 14960 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p14936 s233_24
  have p14976 : Prefix (block B A) H m 14976 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p14960 s233_48
  have p15000 : Prefix (block B A) H m 15000 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p14976 s234_0
  have p15024 : Prefix (block B A) H m 15024 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p15000 s234_24
  have p15040 : Prefix (block B A) H m 15040 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p15024 s234_48
  have p15064 : Prefix (block B A) H m 15064 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p15040 s235_0
  have p15088 : Prefix (block B A) H m 15088 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p15064 s235_24
  have p15104 : Prefix (block B A) H m 15104 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p15088 s235_48
  have p15128 : Prefix (block B A) H m 15128 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p15104 s236_0
  have p15152 : Prefix (block B A) H m 15152 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p15128 s236_24
  have p15168 : Prefix (block B A) H m 15168 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p15152 s236_48
  have p15192 : Prefix (block B A) H m 15192 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p15168 s237_0
  have p15216 : Prefix (block B A) H m 15216 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p15192 s237_24
  have p15232 : Prefix (block B A) H m 15232 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p15216 s237_48
  have p15256 : Prefix (block B A) H m 15256 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p15232 s238_0
  have p15280 : Prefix (block B A) H m 15280 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p15256 s238_24
  have p15296 : Prefix (block B A) H m 15296 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p15280 s238_48
  have p15320 : Prefix (block B A) H m 15320 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p15296 s239_0
  have p15344 : Prefix (block B A) H m 15344 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p15320 s239_24
  have p15360 : Prefix (block B A) H m 15360 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p15344 s239_48
  exact p15360

end ShanDenseSearch.Fano2425Compress.FSparse4
