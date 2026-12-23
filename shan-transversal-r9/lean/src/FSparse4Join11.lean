import FSparse4Split184x24
import FSparse4Split185x24
import FSparse4Split186x24
import FSparse4Split187x24
import FSparse4Split188x24
import FSparse4Split189x24
import FSparse4Split190x24
import FSparse4Split191x24
import FSparse4Join10

namespace ShanDenseSearch.Fano2425Compress.FSparse4
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough12288 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 12288 := by
  have p11776 : Prefix (block B A) H m 11776 := prefixThrough11776 coh sub hh
  have p11800 : Prefix (block B A) H m 11800 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p11776 s184_0
  have p11824 : Prefix (block B A) H m 11824 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p11800 s184_24
  have p11840 : Prefix (block B A) H m 11840 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p11824 s184_48
  have p11864 : Prefix (block B A) H m 11864 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p11840 s185_0
  have p11888 : Prefix (block B A) H m 11888 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p11864 s185_24
  have p11904 : Prefix (block B A) H m 11904 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p11888 s185_48
  have p11928 : Prefix (block B A) H m 11928 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p11904 s186_0
  have p11952 : Prefix (block B A) H m 11952 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p11928 s186_24
  have p11968 : Prefix (block B A) H m 11968 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p11952 s186_48
  have p11992 : Prefix (block B A) H m 11992 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p11968 s187_0
  have p12016 : Prefix (block B A) H m 12016 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p11992 s187_24
  have p12032 : Prefix (block B A) H m 12032 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p12016 s187_48
  have p12056 : Prefix (block B A) H m 12056 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p12032 s188_0
  have p12080 : Prefix (block B A) H m 12080 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p12056 s188_24
  have p12096 : Prefix (block B A) H m 12096 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p12080 s188_48
  have p12120 : Prefix (block B A) H m 12120 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p12096 s189_0
  have p12144 : Prefix (block B A) H m 12144 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p12120 s189_24
  have p12160 : Prefix (block B A) H m 12160 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p12144 s189_48
  have p12184 : Prefix (block B A) H m 12184 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p12160 s190_0
  have p12208 : Prefix (block B A) H m 12208 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p12184 s190_24
  have p12224 : Prefix (block B A) H m 12224 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p12208 s190_48
  have p12248 : Prefix (block B A) H m 12248 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p12224 s191_0
  have p12272 : Prefix (block B A) H m 12272 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p12248 s191_24
  have p12288 : Prefix (block B A) H m 12288 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p12272 s191_48
  exact p12288

end ShanDenseSearch.Fano2425Compress.FSparse4
