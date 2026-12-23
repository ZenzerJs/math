import FSparse4Split144x24
import FSparse4Split145x24
import FSparse4Split146x24
import FSparse4Split147x24
import FSparse4Split148x24
import FSparse4Split149x24
import FSparse4Split150x24
import FSparse4Split151x24
import FSparse4Join5

namespace ShanDenseSearch.Fano2425Compress.FSparse4
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough9728 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 9728 := by
  have p9216 : Prefix (block B A) H m 9216 := prefixThrough9216 coh sub hh
  have p9240 : Prefix (block B A) H m 9240 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p9216 s144_0
  have p9264 : Prefix (block B A) H m 9264 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p9240 s144_24
  have p9280 : Prefix (block B A) H m 9280 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p9264 s144_48
  have p9304 : Prefix (block B A) H m 9304 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p9280 s145_0
  have p9328 : Prefix (block B A) H m 9328 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p9304 s145_24
  have p9344 : Prefix (block B A) H m 9344 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p9328 s145_48
  have p9368 : Prefix (block B A) H m 9368 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p9344 s146_0
  have p9392 : Prefix (block B A) H m 9392 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p9368 s146_24
  have p9408 : Prefix (block B A) H m 9408 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p9392 s146_48
  have p9432 : Prefix (block B A) H m 9432 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p9408 s147_0
  have p9456 : Prefix (block B A) H m 9456 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p9432 s147_24
  have p9472 : Prefix (block B A) H m 9472 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p9456 s147_48
  have p9496 : Prefix (block B A) H m 9496 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p9472 s148_0
  have p9520 : Prefix (block B A) H m 9520 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p9496 s148_24
  have p9536 : Prefix (block B A) H m 9536 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p9520 s148_48
  have p9560 : Prefix (block B A) H m 9560 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p9536 s149_0
  have p9584 : Prefix (block B A) H m 9584 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p9560 s149_24
  have p9600 : Prefix (block B A) H m 9600 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p9584 s149_48
  have p9624 : Prefix (block B A) H m 9624 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p9600 s150_0
  have p9648 : Prefix (block B A) H m 9648 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p9624 s150_24
  have p9664 : Prefix (block B A) H m 9664 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p9648 s150_48
  have p9688 : Prefix (block B A) H m 9688 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p9664 s151_0
  have p9712 : Prefix (block B A) H m 9712 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p9688 s151_24
  have p9728 : Prefix (block B A) H m 9728 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p9712 s151_48
  exact p9728

end ShanDenseSearch.Fano2425Compress.FSparse4
