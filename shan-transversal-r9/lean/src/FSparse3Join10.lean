import FSparse3C60
import FSparse3C61
import FSparse3C62
import FSparse3C63
import FSparse3C64
import FSparse3Split260x24
import FSparse3Split261x24
import FSparse3Join9

namespace ShanDenseSearch.Fano2425Compress.FSparse3
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough16728 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 16728 := by
  have p15360 : Prefix (block B A) H m 15360 := prefixThrough15360 coh sub hh
  have p15424 : Prefix (block B A) H m 15424 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p15360 test240
  have p15488 : Prefix (block B A) H m 15488 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p15424 test241
  have p15552 : Prefix (block B A) H m 15552 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p15488 test242
  have p15616 : Prefix (block B A) H m 15616 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p15552 test243
  have p15680 : Prefix (block B A) H m 15680 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p15616 test244
  have p15744 : Prefix (block B A) H m 15744 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p15680 test245
  have p15808 : Prefix (block B A) H m 15808 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p15744 test246
  have p15872 : Prefix (block B A) H m 15872 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p15808 test247
  have p15936 : Prefix (block B A) H m 15936 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p15872 test248
  have p16000 : Prefix (block B A) H m 16000 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p15936 test249
  have p16064 : Prefix (block B A) H m 16064 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p16000 test250
  have p16128 : Prefix (block B A) H m 16128 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p16064 test251
  have p16192 : Prefix (block B A) H m 16192 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p16128 test252
  have p16256 : Prefix (block B A) H m 16256 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p16192 test253
  have p16320 : Prefix (block B A) H m 16320 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p16256 test254
  have p16384 : Prefix (block B A) H m 16384 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p16320 test255
  have p16448 : Prefix (block B A) H m 16448 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p16384 test256
  have p16512 : Prefix (block B A) H m 16512 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p16448 test257
  have p16576 : Prefix (block B A) H m 16576 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p16512 test258
  have p16640 : Prefix (block B A) H m 16640 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p16576 test259
  have p16664 : Prefix (block B A) H m 16664 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p16640 s260_0
  have p16688 : Prefix (block B A) H m 16688 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p16664 s260_24
  have p16704 : Prefix (block B A) H m 16704 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p16688 s260_48
  have p16728 : Prefix (block B A) H m 16728 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p16704 s261_0
  exact p16728

end ShanDenseSearch.Fano2425Compress.FSparse3
