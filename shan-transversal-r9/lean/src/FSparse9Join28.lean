import FSparse9Split336x20
import FSparse9Split337x20
import FSparse9Split338x20
import FSparse9Split339x20
import FSparse9Split340x20
import FSparse9Split341x20
import FSparse9Join27

namespace ShanDenseSearch.Fano2425Compress.FSparse9
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough21888 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 21888 := by
  have p21504 : Prefix (block B A) H m 21504 := prefixThrough21504 coh sub hh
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
  have p21716 : Prefix (block B A) H m 21716 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21696 s339_0
  have p21736 : Prefix (block B A) H m 21736 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21716 s339_20
  have p21756 : Prefix (block B A) H m 21756 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21736 s339_40
  have p21760 : Prefix (block B A) H m 21760 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p21756 s339_60
  have p21780 : Prefix (block B A) H m 21780 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21760 s340_0
  have p21800 : Prefix (block B A) H m 21800 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21780 s340_20
  have p21820 : Prefix (block B A) H m 21820 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21800 s340_40
  have p21824 : Prefix (block B A) H m 21824 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p21820 s340_60
  have p21844 : Prefix (block B A) H m 21844 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21824 s341_0
  have p21864 : Prefix (block B A) H m 21864 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21844 s341_20
  have p21884 : Prefix (block B A) H m 21884 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p21864 s341_40
  have p21888 : Prefix (block B A) H m 21888 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p21884 s341_60
  exact p21888

end ShanDenseSearch.Fano2425Compress.FSparse9
