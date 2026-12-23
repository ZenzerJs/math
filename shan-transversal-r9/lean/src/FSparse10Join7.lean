import FSparse10C42
import FSparse10C43
import FSparse10C44
import FSparse10C45
import FSparse10C46
import FSparse10C47
import FSparse10Join6

namespace ShanDenseSearch.Fano2425Compress.FSparse10
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough12288 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 12288 := by
  have p10752 : Prefix (block B A) H m 10752 := prefixThrough10752 coh sub hh
  have p10816 : Prefix (block B A) H m 10816 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p10752 test168
  have p10880 : Prefix (block B A) H m 10880 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p10816 test169
  have p10944 : Prefix (block B A) H m 10944 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p10880 test170
  have p11008 : Prefix (block B A) H m 11008 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p10944 test171
  have p11072 : Prefix (block B A) H m 11072 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p11008 test172
  have p11136 : Prefix (block B A) H m 11136 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p11072 test173
  have p11200 : Prefix (block B A) H m 11200 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p11136 test174
  have p11264 : Prefix (block B A) H m 11264 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p11200 test175
  have p11328 : Prefix (block B A) H m 11328 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p11264 test176
  have p11392 : Prefix (block B A) H m 11392 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p11328 test177
  have p11456 : Prefix (block B A) H m 11456 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p11392 test178
  have p11520 : Prefix (block B A) H m 11520 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p11456 test179
  have p11584 : Prefix (block B A) H m 11584 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p11520 test180
  have p11648 : Prefix (block B A) H m 11648 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p11584 test181
  have p11712 : Prefix (block B A) H m 11712 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p11648 test182
  have p11776 : Prefix (block B A) H m 11776 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p11712 test183
  have p11840 : Prefix (block B A) H m 11840 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p11776 test184
  have p11904 : Prefix (block B A) H m 11904 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p11840 test185
  have p11968 : Prefix (block B A) H m 11968 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p11904 test186
  have p12032 : Prefix (block B A) H m 12032 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p11968 test187
  have p12096 : Prefix (block B A) H m 12096 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p12032 test188
  have p12160 : Prefix (block B A) H m 12160 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p12096 test189
  have p12224 : Prefix (block B A) H m 12224 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p12160 test190
  have p12288 : Prefix (block B A) H m 12288 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p12224 test191
  exact p12288

end ShanDenseSearch.Fano2425Compress.FSparse10
