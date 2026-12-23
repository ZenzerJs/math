import FSparse4Split304x24
import FSparse4Split305x24
import FSparse4Split306x24
import FSparse4Split307x24
import FSparse4Split308x24
import FSparse4Split309x24
import FSparse4Split310x24
import FSparse4Split311x24
import FSparse4Join25

namespace ShanDenseSearch.Fano2425Compress.FSparse4
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough19968 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 19968 := by
  have p19456 : Prefix (block B A) H m 19456 := prefixThrough19456 coh sub hh
  have p19480 : Prefix (block B A) H m 19480 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p19456 s304_0
  have p19504 : Prefix (block B A) H m 19504 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p19480 s304_24
  have p19520 : Prefix (block B A) H m 19520 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p19504 s304_48
  have p19544 : Prefix (block B A) H m 19544 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p19520 s305_0
  have p19568 : Prefix (block B A) H m 19568 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p19544 s305_24
  have p19584 : Prefix (block B A) H m 19584 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p19568 s305_48
  have p19608 : Prefix (block B A) H m 19608 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p19584 s306_0
  have p19632 : Prefix (block B A) H m 19632 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p19608 s306_24
  have p19648 : Prefix (block B A) H m 19648 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p19632 s306_48
  have p19672 : Prefix (block B A) H m 19672 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p19648 s307_0
  have p19696 : Prefix (block B A) H m 19696 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p19672 s307_24
  have p19712 : Prefix (block B A) H m 19712 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p19696 s307_48
  have p19736 : Prefix (block B A) H m 19736 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p19712 s308_0
  have p19760 : Prefix (block B A) H m 19760 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p19736 s308_24
  have p19776 : Prefix (block B A) H m 19776 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p19760 s308_48
  have p19800 : Prefix (block B A) H m 19800 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p19776 s309_0
  have p19824 : Prefix (block B A) H m 19824 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p19800 s309_24
  have p19840 : Prefix (block B A) H m 19840 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p19824 s309_48
  have p19864 : Prefix (block B A) H m 19864 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p19840 s310_0
  have p19888 : Prefix (block B A) H m 19888 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p19864 s310_24
  have p19904 : Prefix (block B A) H m 19904 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p19888 s310_48
  have p19928 : Prefix (block B A) H m 19928 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p19904 s311_0
  have p19952 : Prefix (block B A) H m 19952 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p19928 s311_24
  have p19968 : Prefix (block B A) H m 19968 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p19952 s311_48
  exact p19968

end ShanDenseSearch.Fano2425Compress.FSparse4
