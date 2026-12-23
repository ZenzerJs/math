import FSparse10Split333x20
import FSparse10Split334x20
import FSparse10Split335x20
import FSparse10Split336x20
import FSparse10Split337x20
import FSparse10Split338x20
import FSparse10Join22

namespace ShanDenseSearch.Fano2425Compress.FSparse10
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough21696 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 21696 := by
  have p21312 : Prefix (block B A) H m 21312 := prefixThrough21312 coh sub hh
  have p21332 : Prefix (block B A) H m 21332 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21312 s333_0
  have p21352 : Prefix (block B A) H m 21352 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21332 s333_20
  have p21372 : Prefix (block B A) H m 21372 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21352 s333_40
  have p21376 : Prefix (block B A) H m 21376 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p21372 s333_60
  have p21396 : Prefix (block B A) H m 21396 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21376 s334_0
  have p21416 : Prefix (block B A) H m 21416 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21396 s334_20
  have p21436 : Prefix (block B A) H m 21436 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21416 s334_40
  have p21440 : Prefix (block B A) H m 21440 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p21436 s334_60
  have p21460 : Prefix (block B A) H m 21460 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21440 s335_0
  have p21480 : Prefix (block B A) H m 21480 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21460 s335_20
  have p21500 : Prefix (block B A) H m 21500 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21480 s335_40
  have p21504 : Prefix (block B A) H m 21504 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p21500 s335_60
  have p21524 : Prefix (block B A) H m 21524 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21504 s336_0
  have p21544 : Prefix (block B A) H m 21544 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21524 s336_20
  have p21564 : Prefix (block B A) H m 21564 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21544 s336_40
  have p21568 : Prefix (block B A) H m 21568 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p21564 s336_60
  have p21588 : Prefix (block B A) H m 21588 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21568 s337_0
  have p21608 : Prefix (block B A) H m 21608 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21588 s337_20
  have p21628 : Prefix (block B A) H m 21628 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21608 s337_40
  have p21632 : Prefix (block B A) H m 21632 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p21628 s337_60
  have p21652 : Prefix (block B A) H m 21652 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21632 s338_0
  have p21672 : Prefix (block B A) H m 21672 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21652 s338_20
  have p21692 : Prefix (block B A) H m 21692 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21672 s338_40
  have p21696 : Prefix (block B A) H m 21696 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p21692 s338_60
  exact p21696

end ShanDenseSearch.Fano2425Compress.FSparse10
