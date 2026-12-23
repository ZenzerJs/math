import FSparse9C54
import FSparse9C55
import FSparse9Split224x20
import FSparse9Split225x20
import FSparse9Split226x20
import FSparse9Split227x20
import FSparse9Join8

namespace ShanDenseSearch.Fano2425Compress.FSparse9
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough14592 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 14592 := by
  have p13824 : Prefix (block B A) H m 13824 := prefixThrough13824 coh sub hh
  have p13888 : Prefix (block B A) H m 13888 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p13824 test216
  have p13952 : Prefix (block B A) H m 13952 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p13888 test217
  have p14016 : Prefix (block B A) H m 14016 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p13952 test218
  have p14080 : Prefix (block B A) H m 14080 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p14016 test219
  have p14144 : Prefix (block B A) H m 14144 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p14080 test220
  have p14208 : Prefix (block B A) H m 14208 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p14144 test221
  have p14272 : Prefix (block B A) H m 14272 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p14208 test222
  have p14336 : Prefix (block B A) H m 14336 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p14272 test223
  have p14356 : Prefix (block B A) H m 14356 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p14336 s224_0
  have p14376 : Prefix (block B A) H m 14376 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p14356 s224_20
  have p14396 : Prefix (block B A) H m 14396 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p14376 s224_40
  have p14400 : Prefix (block B A) H m 14400 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p14396 s224_60
  have p14420 : Prefix (block B A) H m 14420 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p14400 s225_0
  have p14440 : Prefix (block B A) H m 14440 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p14420 s225_20
  have p14460 : Prefix (block B A) H m 14460 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p14440 s225_40
  have p14464 : Prefix (block B A) H m 14464 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p14460 s225_60
  have p14484 : Prefix (block B A) H m 14484 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p14464 s226_0
  have p14504 : Prefix (block B A) H m 14504 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p14484 s226_20
  have p14524 : Prefix (block B A) H m 14524 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p14504 s226_40
  have p14528 : Prefix (block B A) H m 14528 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p14524 s226_60
  have p14548 : Prefix (block B A) H m 14548 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p14528 s227_0
  have p14568 : Prefix (block B A) H m 14568 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p14548 s227_20
  have p14588 : Prefix (block B A) H m 14588 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p14568 s227_40
  have p14592 : Prefix (block B A) H m 14592 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p14588 s227_60
  exact p14592

end ShanDenseSearch.Fano2425Compress.FSparse9
