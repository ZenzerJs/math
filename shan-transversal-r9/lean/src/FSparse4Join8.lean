import FSparse4Split160x24
import FSparse4Split161x24
import FSparse4Split162x24
import FSparse4Split163x24
import FSparse4Split164x24
import FSparse4Split165x24
import FSparse4Split166x24
import FSparse4Split167x24
import FSparse4Join7

namespace ShanDenseSearch.Fano2425Compress.FSparse4
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough10752 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 10752 := by
  have p10240 : Prefix (block B A) H m 10240 := prefixThrough10240 coh sub hh
  have p10264 : Prefix (block B A) H m 10264 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p10240 s160_0
  have p10288 : Prefix (block B A) H m 10288 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p10264 s160_24
  have p10304 : Prefix (block B A) H m 10304 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p10288 s160_48
  have p10328 : Prefix (block B A) H m 10328 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p10304 s161_0
  have p10352 : Prefix (block B A) H m 10352 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p10328 s161_24
  have p10368 : Prefix (block B A) H m 10368 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p10352 s161_48
  have p10392 : Prefix (block B A) H m 10392 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p10368 s162_0
  have p10416 : Prefix (block B A) H m 10416 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p10392 s162_24
  have p10432 : Prefix (block B A) H m 10432 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p10416 s162_48
  have p10456 : Prefix (block B A) H m 10456 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p10432 s163_0
  have p10480 : Prefix (block B A) H m 10480 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p10456 s163_24
  have p10496 : Prefix (block B A) H m 10496 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p10480 s163_48
  have p10520 : Prefix (block B A) H m 10520 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p10496 s164_0
  have p10544 : Prefix (block B A) H m 10544 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p10520 s164_24
  have p10560 : Prefix (block B A) H m 10560 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p10544 s164_48
  have p10584 : Prefix (block B A) H m 10584 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p10560 s165_0
  have p10608 : Prefix (block B A) H m 10608 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p10584 s165_24
  have p10624 : Prefix (block B A) H m 10624 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p10608 s165_48
  have p10648 : Prefix (block B A) H m 10648 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p10624 s166_0
  have p10672 : Prefix (block B A) H m 10672 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p10648 s166_24
  have p10688 : Prefix (block B A) H m 10688 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p10672 s166_48
  have p10712 : Prefix (block B A) H m 10712 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p10688 s167_0
  have p10736 : Prefix (block B A) H m 10736 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p10712 s167_24
  have p10752 : Prefix (block B A) H m 10752 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p10736 s167_48
  exact p10752

end ShanDenseSearch.Fano2425Compress.FSparse4
