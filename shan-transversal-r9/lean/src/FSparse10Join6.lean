import FSparse10C36
import FSparse10C37
import FSparse10C38
import FSparse10C39
import FSparse10C40
import FSparse10C41
import FSparse10Join5

namespace ShanDenseSearch.Fano2425Compress.FSparse10
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough10752 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 10752 := by
  have p9216 : Prefix (block B A) H m 9216 := prefixThrough9216 coh sub hh
  have p9280 : Prefix (block B A) H m 9280 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p9216 test144
  have p9344 : Prefix (block B A) H m 9344 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p9280 test145
  have p9408 : Prefix (block B A) H m 9408 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p9344 test146
  have p9472 : Prefix (block B A) H m 9472 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p9408 test147
  have p9536 : Prefix (block B A) H m 9536 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p9472 test148
  have p9600 : Prefix (block B A) H m 9600 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p9536 test149
  have p9664 : Prefix (block B A) H m 9664 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p9600 test150
  have p9728 : Prefix (block B A) H m 9728 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p9664 test151
  have p9792 : Prefix (block B A) H m 9792 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p9728 test152
  have p9856 : Prefix (block B A) H m 9856 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p9792 test153
  have p9920 : Prefix (block B A) H m 9920 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p9856 test154
  have p9984 : Prefix (block B A) H m 9984 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p9920 test155
  have p10048 : Prefix (block B A) H m 10048 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p9984 test156
  have p10112 : Prefix (block B A) H m 10112 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p10048 test157
  have p10176 : Prefix (block B A) H m 10176 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p10112 test158
  have p10240 : Prefix (block B A) H m 10240 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p10176 test159
  have p10304 : Prefix (block B A) H m 10304 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p10240 test160
  have p10368 : Prefix (block B A) H m 10368 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p10304 test161
  have p10432 : Prefix (block B A) H m 10432 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p10368 test162
  have p10496 : Prefix (block B A) H m 10496 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p10432 test163
  have p10560 : Prefix (block B A) H m 10560 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p10496 test164
  have p10624 : Prefix (block B A) H m 10624 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p10560 test165
  have p10688 : Prefix (block B A) H m 10688 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p10624 test166
  have p10752 : Prefix (block B A) H m 10752 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p10688 test167
  exact p10752

end ShanDenseSearch.Fano2425Compress.FSparse10
