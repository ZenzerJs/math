import FSparse3Split389x24
import FSparse3Split390x24
import FSparse3Split391x24
import FSparse3Split392x24
import FSparse3Split393x24
import FSparse3Split394x24
import FSparse3Split395x24
import FSparse3Split396x24
import FSparse3Split397x24
import FSparse3Join26

namespace ShanDenseSearch.Fano2425Compress.FSparse3
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough25432 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 25432 := by
  have p24920 : Prefix (block B A) H m 24920 := prefixThrough24920 coh sub hh
  have p24944 : Prefix (block B A) H m 24944 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p24920 s389_24
  have p24960 : Prefix (block B A) H m 24960 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p24944 s389_48
  have p24984 : Prefix (block B A) H m 24984 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p24960 s390_0
  have p25008 : Prefix (block B A) H m 25008 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p24984 s390_24
  have p25024 : Prefix (block B A) H m 25024 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p25008 s390_48
  have p25048 : Prefix (block B A) H m 25048 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p25024 s391_0
  have p25072 : Prefix (block B A) H m 25072 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p25048 s391_24
  have p25088 : Prefix (block B A) H m 25088 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p25072 s391_48
  have p25112 : Prefix (block B A) H m 25112 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p25088 s392_0
  have p25136 : Prefix (block B A) H m 25136 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p25112 s392_24
  have p25152 : Prefix (block B A) H m 25152 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p25136 s392_48
  have p25176 : Prefix (block B A) H m 25176 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p25152 s393_0
  have p25200 : Prefix (block B A) H m 25200 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p25176 s393_24
  have p25216 : Prefix (block B A) H m 25216 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p25200 s393_48
  have p25240 : Prefix (block B A) H m 25240 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p25216 s394_0
  have p25264 : Prefix (block B A) H m 25264 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p25240 s394_24
  have p25280 : Prefix (block B A) H m 25280 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p25264 s394_48
  have p25304 : Prefix (block B A) H m 25304 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p25280 s395_0
  have p25328 : Prefix (block B A) H m 25328 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p25304 s395_24
  have p25344 : Prefix (block B A) H m 25344 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p25328 s395_48
  have p25368 : Prefix (block B A) H m 25368 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p25344 s396_0
  have p25392 : Prefix (block B A) H m 25392 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p25368 s396_24
  have p25408 : Prefix (block B A) H m 25408 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p25392 s396_48
  have p25432 : Prefix (block B A) H m 25432 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p25408 s397_0
  exact p25432

end ShanDenseSearch.Fano2425Compress.FSparse3
