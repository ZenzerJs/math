import FSparse4Split272x24
import FSparse4Split273x24
import FSparse4Split274x24
import FSparse4Split275x24
import FSparse4Split276x24
import FSparse4Split277x24
import FSparse4Split278x24
import FSparse4Split279x24
import FSparse4Join21

namespace ShanDenseSearch.Fano2425Compress.FSparse4
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough17920 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 17920 := by
  have p17408 : Prefix (block B A) H m 17408 := prefixThrough17408 coh sub hh
  have p17432 : Prefix (block B A) H m 17432 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p17408 s272_0
  have p17456 : Prefix (block B A) H m 17456 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p17432 s272_24
  have p17472 : Prefix (block B A) H m 17472 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p17456 s272_48
  have p17496 : Prefix (block B A) H m 17496 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p17472 s273_0
  have p17520 : Prefix (block B A) H m 17520 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p17496 s273_24
  have p17536 : Prefix (block B A) H m 17536 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p17520 s273_48
  have p17560 : Prefix (block B A) H m 17560 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p17536 s274_0
  have p17584 : Prefix (block B A) H m 17584 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p17560 s274_24
  have p17600 : Prefix (block B A) H m 17600 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p17584 s274_48
  have p17624 : Prefix (block B A) H m 17624 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p17600 s275_0
  have p17648 : Prefix (block B A) H m 17648 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p17624 s275_24
  have p17664 : Prefix (block B A) H m 17664 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p17648 s275_48
  have p17688 : Prefix (block B A) H m 17688 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p17664 s276_0
  have p17712 : Prefix (block B A) H m 17712 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p17688 s276_24
  have p17728 : Prefix (block B A) H m 17728 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p17712 s276_48
  have p17752 : Prefix (block B A) H m 17752 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p17728 s277_0
  have p17776 : Prefix (block B A) H m 17776 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p17752 s277_24
  have p17792 : Prefix (block B A) H m 17792 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p17776 s277_48
  have p17816 : Prefix (block B A) H m 17816 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p17792 s278_0
  have p17840 : Prefix (block B A) H m 17840 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p17816 s278_24
  have p17856 : Prefix (block B A) H m 17856 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p17840 s278_48
  have p17880 : Prefix (block B A) H m 17880 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p17856 s279_0
  have p17904 : Prefix (block B A) H m 17904 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p17880 s279_24
  have p17920 : Prefix (block B A) H m 17920 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p17904 s279_48
  exact p17920

end ShanDenseSearch.Fano2425Compress.FSparse4
