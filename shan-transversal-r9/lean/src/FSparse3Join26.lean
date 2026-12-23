import FSparse3Split381x24
import FSparse3Split382x24
import FSparse3Split383x24
import FSparse3Split384x24
import FSparse3Split385x24
import FSparse3Split386x24
import FSparse3Split387x24
import FSparse3Split388x24
import FSparse3Split389x24
import FSparse3Join25

namespace ShanDenseSearch.Fano2425Compress.FSparse3
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough24920 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 24920 := by
  have p24408 : Prefix (block B A) H m 24408 := prefixThrough24408 coh sub hh
  have p24432 : Prefix (block B A) H m 24432 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p24408 s381_24
  have p24448 : Prefix (block B A) H m 24448 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p24432 s381_48
  have p24472 : Prefix (block B A) H m 24472 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p24448 s382_0
  have p24496 : Prefix (block B A) H m 24496 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p24472 s382_24
  have p24512 : Prefix (block B A) H m 24512 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p24496 s382_48
  have p24536 : Prefix (block B A) H m 24536 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p24512 s383_0
  have p24560 : Prefix (block B A) H m 24560 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p24536 s383_24
  have p24576 : Prefix (block B A) H m 24576 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p24560 s383_48
  have p24600 : Prefix (block B A) H m 24600 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p24576 s384_0
  have p24624 : Prefix (block B A) H m 24624 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p24600 s384_24
  have p24640 : Prefix (block B A) H m 24640 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p24624 s384_48
  have p24664 : Prefix (block B A) H m 24664 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p24640 s385_0
  have p24688 : Prefix (block B A) H m 24688 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p24664 s385_24
  have p24704 : Prefix (block B A) H m 24704 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p24688 s385_48
  have p24728 : Prefix (block B A) H m 24728 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p24704 s386_0
  have p24752 : Prefix (block B A) H m 24752 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p24728 s386_24
  have p24768 : Prefix (block B A) H m 24768 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p24752 s386_48
  have p24792 : Prefix (block B A) H m 24792 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p24768 s387_0
  have p24816 : Prefix (block B A) H m 24816 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p24792 s387_24
  have p24832 : Prefix (block B A) H m 24832 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p24816 s387_48
  have p24856 : Prefix (block B A) H m 24856 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p24832 s388_0
  have p24880 : Prefix (block B A) H m 24880 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p24856 s388_24
  have p24896 : Prefix (block B A) H m 24896 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p24880 s388_48
  have p24920 : Prefix (block B A) H m 24920 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p24896 s389_0
  exact p24920

end ShanDenseSearch.Fano2425Compress.FSparse3
