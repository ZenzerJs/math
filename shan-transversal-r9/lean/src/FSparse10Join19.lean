import FSparse10Split309x20
import FSparse10Split310x20
import FSparse10Split311x20
import FSparse10Split312x20
import FSparse10Split313x20
import FSparse10Split314x20
import FSparse10Join18

namespace ShanDenseSearch.Fano2425Compress.FSparse10
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough20160 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 20160 := by
  have p19776 : Prefix (block B A) H m 19776 := prefixThrough19776 coh sub hh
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
  have p19988 : Prefix (block B A) H m 19988 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19968 s312_0
  have p20008 : Prefix (block B A) H m 20008 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19988 s312_20
  have p20028 : Prefix (block B A) H m 20028 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20008 s312_40
  have p20032 : Prefix (block B A) H m 20032 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p20028 s312_60
  have p20052 : Prefix (block B A) H m 20052 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20032 s313_0
  have p20072 : Prefix (block B A) H m 20072 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20052 s313_20
  have p20092 : Prefix (block B A) H m 20092 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20072 s313_40
  have p20096 : Prefix (block B A) H m 20096 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p20092 s313_60
  have p20116 : Prefix (block B A) H m 20116 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20096 s314_0
  have p20136 : Prefix (block B A) H m 20136 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20116 s314_20
  have p20156 : Prefix (block B A) H m 20156 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20136 s314_40
  have p20160 : Prefix (block B A) H m 20160 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p20156 s314_60
  exact p20160

end ShanDenseSearch.Fano2425Compress.FSparse10
