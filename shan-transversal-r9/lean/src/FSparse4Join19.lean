import FSparse4Split248x24
import FSparse4Split249x24
import FSparse4Split250x24
import FSparse4Split251x24
import FSparse4Split252x24
import FSparse4Split253x24
import FSparse4Split254x24
import FSparse4Split255x24
import FSparse4Join18

namespace ShanDenseSearch.Fano2425Compress.FSparse4
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough16384 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 16384 := by
  have p15872 : Prefix (block B A) H m 15872 := prefixThrough15872 coh sub hh
  have p15896 : Prefix (block B A) H m 15896 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p15872 s248_0
  have p15920 : Prefix (block B A) H m 15920 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p15896 s248_24
  have p15936 : Prefix (block B A) H m 15936 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p15920 s248_48
  have p15960 : Prefix (block B A) H m 15960 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p15936 s249_0
  have p15984 : Prefix (block B A) H m 15984 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p15960 s249_24
  have p16000 : Prefix (block B A) H m 16000 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p15984 s249_48
  have p16024 : Prefix (block B A) H m 16024 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p16000 s250_0
  have p16048 : Prefix (block B A) H m 16048 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p16024 s250_24
  have p16064 : Prefix (block B A) H m 16064 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p16048 s250_48
  have p16088 : Prefix (block B A) H m 16088 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p16064 s251_0
  have p16112 : Prefix (block B A) H m 16112 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p16088 s251_24
  have p16128 : Prefix (block B A) H m 16128 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p16112 s251_48
  have p16152 : Prefix (block B A) H m 16152 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p16128 s252_0
  have p16176 : Prefix (block B A) H m 16176 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p16152 s252_24
  have p16192 : Prefix (block B A) H m 16192 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p16176 s252_48
  have p16216 : Prefix (block B A) H m 16216 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p16192 s253_0
  have p16240 : Prefix (block B A) H m 16240 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p16216 s253_24
  have p16256 : Prefix (block B A) H m 16256 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p16240 s253_48
  have p16280 : Prefix (block B A) H m 16280 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p16256 s254_0
  have p16304 : Prefix (block B A) H m 16304 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p16280 s254_24
  have p16320 : Prefix (block B A) H m 16320 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p16304 s254_48
  have p16344 : Prefix (block B A) H m 16344 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p16320 s255_0
  have p16368 : Prefix (block B A) H m 16368 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p16344 s255_24
  have p16384 : Prefix (block B A) H m 16384 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p16368 s255_48
  exact p16384

end ShanDenseSearch.Fano2425Compress.FSparse4
