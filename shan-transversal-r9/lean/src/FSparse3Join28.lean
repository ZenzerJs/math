import FSparse3Split397x24
import FSparse3Split398x24
import FSparse3Split399x24
import FSparse3Split400x24
import FSparse3Split401x24
import FSparse3Split402x24
import FSparse3Split403x24
import FSparse3Split404x24
import FSparse3Split405x24
import FSparse3Join27

namespace ShanDenseSearch.Fano2425Compress.FSparse3
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough25944 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 25944 := by
  have p25432 : Prefix (block B A) H m 25432 := prefixThrough25432 coh sub hh
  have p25456 : Prefix (block B A) H m 25456 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p25432 s397_24
  have p25472 : Prefix (block B A) H m 25472 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p25456 s397_48
  have p25496 : Prefix (block B A) H m 25496 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p25472 s398_0
  have p25520 : Prefix (block B A) H m 25520 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p25496 s398_24
  have p25536 : Prefix (block B A) H m 25536 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p25520 s398_48
  have p25560 : Prefix (block B A) H m 25560 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p25536 s399_0
  have p25584 : Prefix (block B A) H m 25584 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p25560 s399_24
  have p25600 : Prefix (block B A) H m 25600 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p25584 s399_48
  have p25624 : Prefix (block B A) H m 25624 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p25600 s400_0
  have p25648 : Prefix (block B A) H m 25648 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p25624 s400_24
  have p25664 : Prefix (block B A) H m 25664 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p25648 s400_48
  have p25688 : Prefix (block B A) H m 25688 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p25664 s401_0
  have p25712 : Prefix (block B A) H m 25712 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p25688 s401_24
  have p25728 : Prefix (block B A) H m 25728 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p25712 s401_48
  have p25752 : Prefix (block B A) H m 25752 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p25728 s402_0
  have p25776 : Prefix (block B A) H m 25776 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p25752 s402_24
  have p25792 : Prefix (block B A) H m 25792 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p25776 s402_48
  have p25816 : Prefix (block B A) H m 25816 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p25792 s403_0
  have p25840 : Prefix (block B A) H m 25840 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p25816 s403_24
  have p25856 : Prefix (block B A) H m 25856 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p25840 s403_48
  have p25880 : Prefix (block B A) H m 25880 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p25856 s404_0
  have p25904 : Prefix (block B A) H m 25904 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p25880 s404_24
  have p25920 : Prefix (block B A) H m 25920 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p25904 s404_48
  have p25944 : Prefix (block B A) H m 25944 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p25920 s405_0
  exact p25944

end ShanDenseSearch.Fano2425Compress.FSparse3
