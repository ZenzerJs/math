import FSparse3Split309x24
import FSparse3Split310x24
import FSparse3Split311x24
import FSparse3Split312x24
import FSparse3Split313x24
import FSparse3Split314x24
import FSparse3Split315x24
import FSparse3Split316x24
import FSparse3Split317x24
import FSparse3Join16

namespace ShanDenseSearch.Fano2425Compress.FSparse3
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough20312 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 20312 := by
  have p19800 : Prefix (block B A) H m 19800 := prefixThrough19800 coh sub hh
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
  have p19992 : Prefix (block B A) H m 19992 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p19968 s312_0
  have p20016 : Prefix (block B A) H m 20016 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p19992 s312_24
  have p20032 : Prefix (block B A) H m 20032 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p20016 s312_48
  have p20056 : Prefix (block B A) H m 20056 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p20032 s313_0
  have p20080 : Prefix (block B A) H m 20080 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p20056 s313_24
  have p20096 : Prefix (block B A) H m 20096 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p20080 s313_48
  have p20120 : Prefix (block B A) H m 20120 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p20096 s314_0
  have p20144 : Prefix (block B A) H m 20144 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p20120 s314_24
  have p20160 : Prefix (block B A) H m 20160 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p20144 s314_48
  have p20184 : Prefix (block B A) H m 20184 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p20160 s315_0
  have p20208 : Prefix (block B A) H m 20208 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p20184 s315_24
  have p20224 : Prefix (block B A) H m 20224 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p20208 s315_48
  have p20248 : Prefix (block B A) H m 20248 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p20224 s316_0
  have p20272 : Prefix (block B A) H m 20272 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p20248 s316_24
  have p20288 : Prefix (block B A) H m 20288 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p20272 s316_48
  have p20312 : Prefix (block B A) H m 20312 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p20288 s317_0
  exact p20312

end ShanDenseSearch.Fano2425Compress.FSparse3
