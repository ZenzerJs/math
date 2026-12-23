import FSparse9Split318x20
import FSparse9Split319x20
import FSparse9Split320x20
import FSparse9Split321x20
import FSparse9Split322x20
import FSparse9Split323x20
import FSparse9Join24

namespace ShanDenseSearch.Fano2425Compress.FSparse9
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough20736 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 20736 := by
  have p20352 : Prefix (block B A) H m 20352 := prefixThrough20352 coh sub hh
  have p20372 : Prefix (block B A) H m 20372 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20352 s318_0
  have p20392 : Prefix (block B A) H m 20392 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20372 s318_20
  have p20412 : Prefix (block B A) H m 20412 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20392 s318_40
  have p20416 : Prefix (block B A) H m 20416 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p20412 s318_60
  have p20436 : Prefix (block B A) H m 20436 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20416 s319_0
  have p20456 : Prefix (block B A) H m 20456 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20436 s319_20
  have p20476 : Prefix (block B A) H m 20476 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20456 s319_40
  have p20480 : Prefix (block B A) H m 20480 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p20476 s319_60
  have p20500 : Prefix (block B A) H m 20500 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20480 s320_0
  have p20520 : Prefix (block B A) H m 20520 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20500 s320_20
  have p20540 : Prefix (block B A) H m 20540 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20520 s320_40
  have p20544 : Prefix (block B A) H m 20544 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p20540 s320_60
  have p20564 : Prefix (block B A) H m 20564 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20544 s321_0
  have p20584 : Prefix (block B A) H m 20584 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20564 s321_20
  have p20604 : Prefix (block B A) H m 20604 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20584 s321_40
  have p20608 : Prefix (block B A) H m 20608 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p20604 s321_60
  have p20628 : Prefix (block B A) H m 20628 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20608 s322_0
  have p20648 : Prefix (block B A) H m 20648 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20628 s322_20
  have p20668 : Prefix (block B A) H m 20668 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20648 s322_40
  have p20672 : Prefix (block B A) H m 20672 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p20668 s322_60
  have p20692 : Prefix (block B A) H m 20692 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20672 s323_0
  have p20712 : Prefix (block B A) H m 20712 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20692 s323_20
  have p20732 : Prefix (block B A) H m 20732 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p20712 s323_40
  have p20736 : Prefix (block B A) H m 20736 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p20732 s323_60
  exact p20736

end ShanDenseSearch.Fano2425Compress.FSparse9
