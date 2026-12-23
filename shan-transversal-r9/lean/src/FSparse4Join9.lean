import FSparse4Split168x24
import FSparse4Split169x24
import FSparse4Split170x24
import FSparse4Split171x24
import FSparse4Split172x24
import FSparse4Split173x24
import FSparse4Split174x24
import FSparse4Split175x24
import FSparse4Join8

namespace ShanDenseSearch.Fano2425Compress.FSparse4
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough11264 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 11264 := by
  have p10752 : Prefix (block B A) H m 10752 := prefixThrough10752 coh sub hh
  have p10776 : Prefix (block B A) H m 10776 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p10752 s168_0
  have p10800 : Prefix (block B A) H m 10800 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p10776 s168_24
  have p10816 : Prefix (block B A) H m 10816 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p10800 s168_48
  have p10840 : Prefix (block B A) H m 10840 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p10816 s169_0
  have p10864 : Prefix (block B A) H m 10864 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p10840 s169_24
  have p10880 : Prefix (block B A) H m 10880 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p10864 s169_48
  have p10904 : Prefix (block B A) H m 10904 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p10880 s170_0
  have p10928 : Prefix (block B A) H m 10928 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p10904 s170_24
  have p10944 : Prefix (block B A) H m 10944 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p10928 s170_48
  have p10968 : Prefix (block B A) H m 10968 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p10944 s171_0
  have p10992 : Prefix (block B A) H m 10992 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p10968 s171_24
  have p11008 : Prefix (block B A) H m 11008 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p10992 s171_48
  have p11032 : Prefix (block B A) H m 11032 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p11008 s172_0
  have p11056 : Prefix (block B A) H m 11056 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p11032 s172_24
  have p11072 : Prefix (block B A) H m 11072 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p11056 s172_48
  have p11096 : Prefix (block B A) H m 11096 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p11072 s173_0
  have p11120 : Prefix (block B A) H m 11120 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p11096 s173_24
  have p11136 : Prefix (block B A) H m 11136 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p11120 s173_48
  have p11160 : Prefix (block B A) H m 11160 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p11136 s174_0
  have p11184 : Prefix (block B A) H m 11184 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p11160 s174_24
  have p11200 : Prefix (block B A) H m 11200 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p11184 s174_48
  have p11224 : Prefix (block B A) H m 11224 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p11200 s175_0
  have p11248 : Prefix (block B A) H m 11248 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p11224 s175_24
  have p11264 : Prefix (block B A) H m 11264 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p11248 s175_48
  exact p11264

end ShanDenseSearch.Fano2425Compress.FSparse4
