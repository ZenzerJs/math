import FSparse4Split312x24
import FSparse4Split313x24
import FSparse4Split314x24
import FSparse4Split315x24
import FSparse4Split316x24
import FSparse4Split317x24
import FSparse4Split318x24
import FSparse4Split319x24
import FSparse4Join26

namespace ShanDenseSearch.Fano2425Compress.FSparse4
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough20480 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 20480 := by
  have p19968 : Prefix (block B A) H m 19968 := prefixThrough19968 coh sub hh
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
  have p20336 : Prefix (block B A) H m 20336 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p20312 s317_24
  have p20352 : Prefix (block B A) H m 20352 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p20336 s317_48
  have p20376 : Prefix (block B A) H m 20376 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p20352 s318_0
  have p20400 : Prefix (block B A) H m 20400 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p20376 s318_24
  have p20416 : Prefix (block B A) H m 20416 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p20400 s318_48
  have p20440 : Prefix (block B A) H m 20440 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p20416 s319_0
  have p20464 : Prefix (block B A) H m 20464 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p20440 s319_24
  have p20480 : Prefix (block B A) H m 20480 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p20464 s319_48
  exact p20480

end ShanDenseSearch.Fano2425Compress.FSparse4
