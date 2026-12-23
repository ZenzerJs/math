import FSparse10C18
import FSparse10C19
import FSparse10C20
import FSparse10C21
import FSparse10C22
import FSparse10C23
import FSparse10Join2

namespace ShanDenseSearch.Fano2425Compress.FSparse10
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough6144 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 6144 := by
  have p4608 : Prefix (block B A) H m 4608 := prefixThrough4608 coh sub hh
  have p4672 : Prefix (block B A) H m 4672 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p4608 test72
  have p4736 : Prefix (block B A) H m 4736 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p4672 test73
  have p4800 : Prefix (block B A) H m 4800 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p4736 test74
  have p4864 : Prefix (block B A) H m 4864 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p4800 test75
  have p4928 : Prefix (block B A) H m 4928 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p4864 test76
  have p4992 : Prefix (block B A) H m 4992 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p4928 test77
  have p5056 : Prefix (block B A) H m 5056 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p4992 test78
  have p5120 : Prefix (block B A) H m 5120 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p5056 test79
  have p5184 : Prefix (block B A) H m 5184 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p5120 test80
  have p5248 : Prefix (block B A) H m 5248 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p5184 test81
  have p5312 : Prefix (block B A) H m 5312 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p5248 test82
  have p5376 : Prefix (block B A) H m 5376 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p5312 test83
  have p5440 : Prefix (block B A) H m 5440 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p5376 test84
  have p5504 : Prefix (block B A) H m 5504 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p5440 test85
  have p5568 : Prefix (block B A) H m 5568 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p5504 test86
  have p5632 : Prefix (block B A) H m 5632 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p5568 test87
  have p5696 : Prefix (block B A) H m 5696 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p5632 test88
  have p5760 : Prefix (block B A) H m 5760 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p5696 test89
  have p5824 : Prefix (block B A) H m 5824 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p5760 test90
  have p5888 : Prefix (block B A) H m 5888 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p5824 test91
  have p5952 : Prefix (block B A) H m 5952 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p5888 test92
  have p6016 : Prefix (block B A) H m 6016 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p5952 test93
  have p6080 : Prefix (block B A) H m 6080 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p6016 test94
  have p6144 : Prefix (block B A) H m 6144 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p6080 test95
  exact p6144

end ShanDenseSearch.Fano2425Compress.FSparse10
