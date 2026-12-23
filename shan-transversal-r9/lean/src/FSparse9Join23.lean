import FSparse9Split306x20
import FSparse9Split307x20
import FSparse9Split308x20
import FSparse9Split309x20
import FSparse9Split310x20
import FSparse9Split311x20
import FSparse9Join22

namespace ShanDenseSearch.Fano2425Compress.FSparse9
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough19968 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 19968 := by
  have p19584 : Prefix (block B A) H m 19584 := prefixThrough19584 coh sub hh
  have p19604 : Prefix (block B A) H m 19604 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19584 s306_0
  have p19624 : Prefix (block B A) H m 19624 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19604 s306_20
  have p19644 : Prefix (block B A) H m 19644 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19624 s306_40
  have p19648 : Prefix (block B A) H m 19648 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p19644 s306_60
  have p19668 : Prefix (block B A) H m 19668 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19648 s307_0
  have p19688 : Prefix (block B A) H m 19688 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19668 s307_20
  have p19708 : Prefix (block B A) H m 19708 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19688 s307_40
  have p19712 : Prefix (block B A) H m 19712 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p19708 s307_60
  have p19732 : Prefix (block B A) H m 19732 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19712 s308_0
  have p19752 : Prefix (block B A) H m 19752 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19732 s308_20
  have p19772 : Prefix (block B A) H m 19772 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19752 s308_40
  have p19776 : Prefix (block B A) H m 19776 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p19772 s308_60
  have p19796 : Prefix (block B A) H m 19796 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19776 s309_0
  have p19816 : Prefix (block B A) H m 19816 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19796 s309_20
  have p19836 : Prefix (block B A) H m 19836 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19816 s309_40
  have p19840 : Prefix (block B A) H m 19840 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p19836 s309_60
  have p19860 : Prefix (block B A) H m 19860 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19840 s310_0
  have p19880 : Prefix (block B A) H m 19880 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19860 s310_20
  have p19900 : Prefix (block B A) H m 19900 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19880 s310_40
  have p19904 : Prefix (block B A) H m 19904 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p19900 s310_60
  have p19924 : Prefix (block B A) H m 19924 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19904 s311_0
  have p19944 : Prefix (block B A) H m 19944 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19924 s311_20
  have p19964 : Prefix (block B A) H m 19964 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19944 s311_40
  have p19968 : Prefix (block B A) H m 19968 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p19964 s311_60
  exact p19968

end ShanDenseSearch.Fano2425Compress.FSparse9
