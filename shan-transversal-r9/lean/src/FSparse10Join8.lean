import FSparse10C48
import FSparse10C49
import FSparse10C50
import FSparse10C51
import FSparse10C52
import FSparse10C53
import FSparse10Join7

namespace ShanDenseSearch.Fano2425Compress.FSparse10
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough13824 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 13824 := by
  have p12288 : Prefix (block B A) H m 12288 := prefixThrough12288 coh sub hh
  have p12352 : Prefix (block B A) H m 12352 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p12288 test192
  have p12416 : Prefix (block B A) H m 12416 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p12352 test193
  have p12480 : Prefix (block B A) H m 12480 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p12416 test194
  have p12544 : Prefix (block B A) H m 12544 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p12480 test195
  have p12608 : Prefix (block B A) H m 12608 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p12544 test196
  have p12672 : Prefix (block B A) H m 12672 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p12608 test197
  have p12736 : Prefix (block B A) H m 12736 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p12672 test198
  have p12800 : Prefix (block B A) H m 12800 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p12736 test199
  have p12864 : Prefix (block B A) H m 12864 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p12800 test200
  have p12928 : Prefix (block B A) H m 12928 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p12864 test201
  have p12992 : Prefix (block B A) H m 12992 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p12928 test202
  have p13056 : Prefix (block B A) H m 13056 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p12992 test203
  have p13120 : Prefix (block B A) H m 13120 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p13056 test204
  have p13184 : Prefix (block B A) H m 13184 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p13120 test205
  have p13248 : Prefix (block B A) H m 13248 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p13184 test206
  have p13312 : Prefix (block B A) H m 13312 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p13248 test207
  have p13376 : Prefix (block B A) H m 13376 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p13312 test208
  have p13440 : Prefix (block B A) H m 13440 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p13376 test209
  have p13504 : Prefix (block B A) H m 13504 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p13440 test210
  have p13568 : Prefix (block B A) H m 13568 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p13504 test211
  have p13632 : Prefix (block B A) H m 13632 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p13568 test212
  have p13696 : Prefix (block B A) H m 13696 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p13632 test213
  have p13760 : Prefix (block B A) H m 13760 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p13696 test214
  have p13824 : Prefix (block B A) H m 13824 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p13760 test215
  exact p13824

end ShanDenseSearch.Fano2425Compress.FSparse10
