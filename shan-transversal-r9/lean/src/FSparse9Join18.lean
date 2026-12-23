import FSparse9Split276x20
import FSparse9Split277x20
import FSparse9Split278x20
import FSparse9Split279x20
import FSparse9Split280x20
import FSparse9Split281x20
import FSparse9Join17

namespace ShanDenseSearch.Fano2425Compress.FSparse9
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough18048 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 18048 := by
  have p17664 : Prefix (block B A) H m 17664 := prefixThrough17664 coh sub hh
  have p17684 : Prefix (block B A) H m 17684 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17664 s276_0
  have p17704 : Prefix (block B A) H m 17704 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17684 s276_20
  have p17724 : Prefix (block B A) H m 17724 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17704 s276_40
  have p17728 : Prefix (block B A) H m 17728 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p17724 s276_60
  have p17748 : Prefix (block B A) H m 17748 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17728 s277_0
  have p17768 : Prefix (block B A) H m 17768 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17748 s277_20
  have p17788 : Prefix (block B A) H m 17788 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17768 s277_40
  have p17792 : Prefix (block B A) H m 17792 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p17788 s277_60
  have p17812 : Prefix (block B A) H m 17812 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17792 s278_0
  have p17832 : Prefix (block B A) H m 17832 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17812 s278_20
  have p17852 : Prefix (block B A) H m 17852 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17832 s278_40
  have p17856 : Prefix (block B A) H m 17856 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p17852 s278_60
  have p17876 : Prefix (block B A) H m 17876 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17856 s279_0
  have p17896 : Prefix (block B A) H m 17896 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17876 s279_20
  have p17916 : Prefix (block B A) H m 17916 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17896 s279_40
  have p17920 : Prefix (block B A) H m 17920 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p17916 s279_60
  have p17940 : Prefix (block B A) H m 17940 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17920 s280_0
  have p17960 : Prefix (block B A) H m 17960 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17940 s280_20
  have p17980 : Prefix (block B A) H m 17980 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17960 s280_40
  have p17984 : Prefix (block B A) H m 17984 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p17980 s280_60
  have p18004 : Prefix (block B A) H m 18004 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17984 s281_0
  have p18024 : Prefix (block B A) H m 18024 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18004 s281_20
  have p18044 : Prefix (block B A) H m 18044 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p18024 s281_40
  have p18048 : Prefix (block B A) H m 18048 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p18044 s281_60
  exact p18048

end ShanDenseSearch.Fano2425Compress.FSparse9
