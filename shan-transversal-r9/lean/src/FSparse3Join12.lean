import FSparse3Split269x24
import FSparse3Split270x24
import FSparse3Split271x24
import FSparse3Split272x24
import FSparse3Split273x24
import FSparse3Split274x24
import FSparse3Split275x24
import FSparse3Split276x24
import FSparse3Split277x24
import FSparse3Join11

namespace ShanDenseSearch.Fano2425Compress.FSparse3
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough17752 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 17752 := by
  have p17240 : Prefix (block B A) H m 17240 := prefixThrough17240 coh sub hh
  have p17264 : Prefix (block B A) H m 17264 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p17240 s269_24
  have p17280 : Prefix (block B A) H m 17280 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p17264 s269_48
  have p17304 : Prefix (block B A) H m 17304 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p17280 s270_0
  have p17328 : Prefix (block B A) H m 17328 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p17304 s270_24
  have p17344 : Prefix (block B A) H m 17344 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p17328 s270_48
  have p17368 : Prefix (block B A) H m 17368 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p17344 s271_0
  have p17392 : Prefix (block B A) H m 17392 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p17368 s271_24
  have p17408 : Prefix (block B A) H m 17408 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p17392 s271_48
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
  exact p17752

end ShanDenseSearch.Fano2425Compress.FSparse3
