import FSparse7Split270x20
import FSparse7Split271x20
import FSparse7Split272x20
import FSparse7Split273x20
import FSparse7Split274x20
import FSparse7Split275x20
import FSparse7Join12

namespace ShanDenseSearch.Fano2425Compress.FSparse7
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough17664 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 17664 := by
  have p17280 : Prefix (block B A) H m 17280 := prefixThrough17280 coh sub hh
  have p17300 : Prefix (block B A) H m 17300 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17280 s270_0
  have p17320 : Prefix (block B A) H m 17320 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17300 s270_20
  have p17340 : Prefix (block B A) H m 17340 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17320 s270_40
  have p17344 : Prefix (block B A) H m 17344 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p17340 s270_60
  have p17364 : Prefix (block B A) H m 17364 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17344 s271_0
  have p17384 : Prefix (block B A) H m 17384 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17364 s271_20
  have p17404 : Prefix (block B A) H m 17404 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17384 s271_40
  have p17408 : Prefix (block B A) H m 17408 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p17404 s271_60
  have p17428 : Prefix (block B A) H m 17428 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17408 s272_0
  have p17448 : Prefix (block B A) H m 17448 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17428 s272_20
  have p17468 : Prefix (block B A) H m 17468 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17448 s272_40
  have p17472 : Prefix (block B A) H m 17472 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p17468 s272_60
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
  exact p17664

end ShanDenseSearch.Fano2425Compress.FSparse7
