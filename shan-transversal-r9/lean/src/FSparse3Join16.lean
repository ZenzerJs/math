import FSparse3Split301x24
import FSparse3Split302x24
import FSparse3Split303x24
import FSparse3Split304x24
import FSparse3Split305x24
import FSparse3Split306x24
import FSparse3Split307x24
import FSparse3Split308x24
import FSparse3Split309x24
import FSparse3Join15

namespace ShanDenseSearch.Fano2425Compress.FSparse3
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough19800 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 19800 := by
  have p19288 : Prefix (block B A) H m 19288 := prefixThrough19288 coh sub hh
  have p19312 : Prefix (block B A) H m 19312 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p19288 s301_24
  have p19328 : Prefix (block B A) H m 19328 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p19312 s301_48
  have p19352 : Prefix (block B A) H m 19352 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p19328 s302_0
  have p19376 : Prefix (block B A) H m 19376 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p19352 s302_24
  have p19392 : Prefix (block B A) H m 19392 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p19376 s302_48
  have p19416 : Prefix (block B A) H m 19416 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p19392 s303_0
  have p19440 : Prefix (block B A) H m 19440 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p19416 s303_24
  have p19456 : Prefix (block B A) H m 19456 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p19440 s303_48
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
  exact p19800

end ShanDenseSearch.Fano2425Compress.FSparse3
