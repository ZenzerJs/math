import FSparse10Split303x20
import FSparse10Split304x20
import FSparse10Split305x20
import FSparse10Split306x20
import FSparse10Split307x20
import FSparse10Split308x20
import FSparse10Join17

namespace ShanDenseSearch.Fano2425Compress.FSparse10
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough19776 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 19776 := by
  have p19392 : Prefix (block B A) H m 19392 := prefixThrough19392 coh sub hh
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
  have p19604 : Prefix (block B A) H m 19604 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19584 s306_0
  have p19624 : Prefix (block B A) H m 19624 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19604 s306_20
  have p19644 : Prefix (block B A) H m 19644 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19624 s306_40
  have p19648 : Prefix (block B A) H m 19648 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p19644 s306_60
  have p19668 : Prefix (block B A) H m 19668 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19648 s307_0
  have p19688 : Prefix (block B A) H m 19688 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19668 s307_20
  have p19708 : Prefix (block B A) H m 19708 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19688 s307_40
  have p19712 : Prefix (block B A) H m 19712 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p19708 s307_60
  have p19732 : Prefix (block B A) H m 19732 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19712 s308_0
  have p19752 : Prefix (block B A) H m 19752 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19732 s308_20
  have p19772 : Prefix (block B A) H m 19772 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p19752 s308_40
  have p19776 : Prefix (block B A) H m 19776 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p19772 s308_60
  exact p19776

end ShanDenseSearch.Fano2425Compress.FSparse10
