import FSparse10Split273x20
import FSparse10Split274x20
import FSparse10Split275x20
import FSparse10Split276x20
import FSparse10Split277x20
import FSparse10Split278x20
import FSparse10Join12

namespace ShanDenseSearch.Fano2425Compress.FSparse10
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough17856 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 17856 := by
  have p17472 : Prefix (block B A) H m 17472 := prefixThrough17472 coh sub hh
  have p17492 : Prefix (block B A) H m 17492 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17472 s273_0
  have p17512 : Prefix (block B A) H m 17512 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17492 s273_20
  have p17532 : Prefix (block B A) H m 17532 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17512 s273_40
  have p17536 : Prefix (block B A) H m 17536 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p17532 s273_60
  have p17556 : Prefix (block B A) H m 17556 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17536 s274_0
  have p17576 : Prefix (block B A) H m 17576 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17556 s274_20
  have p17596 : Prefix (block B A) H m 17596 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17576 s274_40
  have p17600 : Prefix (block B A) H m 17600 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p17596 s274_60
  have p17620 : Prefix (block B A) H m 17620 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17600 s275_0
  have p17640 : Prefix (block B A) H m 17640 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17620 s275_20
  have p17660 : Prefix (block B A) H m 17660 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17640 s275_40
  have p17664 : Prefix (block B A) H m 17664 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p17660 s275_60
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
  exact p17856

end ShanDenseSearch.Fano2425Compress.FSparse10
