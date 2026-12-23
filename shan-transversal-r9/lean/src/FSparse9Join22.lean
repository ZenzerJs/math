import FSparse9Split300x20
import FSparse9Split301x20
import FSparse9Split302x20
import FSparse9Split303x20
import FSparse9Split304x20
import FSparse9Split305x20
import FSparse9Join21

namespace ShanDenseSearch.Fano2425Compress.FSparse9
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough19584 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 19584 := by
  have p19200 : Prefix (block B A) H m 19200 := prefixThrough19200 coh sub hh
  have p19220 : Prefix (block B A) H m 19220 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19200 s300_0
  have p19240 : Prefix (block B A) H m 19240 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19220 s300_20
  have p19260 : Prefix (block B A) H m 19260 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19240 s300_40
  have p19264 : Prefix (block B A) H m 19264 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p19260 s300_60
  have p19284 : Prefix (block B A) H m 19284 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19264 s301_0
  have p19304 : Prefix (block B A) H m 19304 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19284 s301_20
  have p19324 : Prefix (block B A) H m 19324 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19304 s301_40
  have p19328 : Prefix (block B A) H m 19328 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p19324 s301_60
  have p19348 : Prefix (block B A) H m 19348 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19328 s302_0
  have p19368 : Prefix (block B A) H m 19368 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19348 s302_20
  have p19388 : Prefix (block B A) H m 19388 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19368 s302_40
  have p19392 : Prefix (block B A) H m 19392 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p19388 s302_60
  have p19412 : Prefix (block B A) H m 19412 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19392 s303_0
  have p19432 : Prefix (block B A) H m 19432 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19412 s303_20
  have p19452 : Prefix (block B A) H m 19452 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19432 s303_40
  have p19456 : Prefix (block B A) H m 19456 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p19452 s303_60
  have p19476 : Prefix (block B A) H m 19476 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19456 s304_0
  have p19496 : Prefix (block B A) H m 19496 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19476 s304_20
  have p19516 : Prefix (block B A) H m 19516 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19496 s304_40
  have p19520 : Prefix (block B A) H m 19520 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p19516 s304_60
  have p19540 : Prefix (block B A) H m 19540 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19520 s305_0
  have p19560 : Prefix (block B A) H m 19560 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19540 s305_20
  have p19580 : Prefix (block B A) H m 19580 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19560 s305_40
  have p19584 : Prefix (block B A) H m 19584 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p19580 s305_60
  exact p19584

end ShanDenseSearch.Fano2425Compress.FSparse9
