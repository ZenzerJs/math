import FSparse10Split381x20
import FSparse10Split382x20
import FSparse10Split383x20
import FSparse10Split384x20
import FSparse10Split385x20
import FSparse10Split386x20
import FSparse10Join30

namespace ShanDenseSearch.Fano2425Compress.FSparse10
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough24768 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 24768 := by
  have p24384 : Prefix (block B A) H m 24384 := prefixThrough24384 coh sub hh
  have p24404 : Prefix (block B A) H m 24404 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p24384 s381_0
  have p24424 : Prefix (block B A) H m 24424 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p24404 s381_20
  have p24444 : Prefix (block B A) H m 24444 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p24424 s381_40
  have p24448 : Prefix (block B A) H m 24448 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p24444 s381_60
  have p24468 : Prefix (block B A) H m 24468 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p24448 s382_0
  have p24488 : Prefix (block B A) H m 24488 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p24468 s382_20
  have p24508 : Prefix (block B A) H m 24508 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p24488 s382_40
  have p24512 : Prefix (block B A) H m 24512 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p24508 s382_60
  have p24532 : Prefix (block B A) H m 24532 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p24512 s383_0
  have p24552 : Prefix (block B A) H m 24552 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p24532 s383_20
  have p24572 : Prefix (block B A) H m 24572 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p24552 s383_40
  have p24576 : Prefix (block B A) H m 24576 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p24572 s383_60
  have p24596 : Prefix (block B A) H m 24596 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p24576 s384_0
  have p24616 : Prefix (block B A) H m 24616 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p24596 s384_20
  have p24636 : Prefix (block B A) H m 24636 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p24616 s384_40
  have p24640 : Prefix (block B A) H m 24640 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p24636 s384_60
  have p24660 : Prefix (block B A) H m 24660 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p24640 s385_0
  have p24680 : Prefix (block B A) H m 24680 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p24660 s385_20
  have p24700 : Prefix (block B A) H m 24700 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p24680 s385_40
  have p24704 : Prefix (block B A) H m 24704 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p24700 s385_60
  have p24724 : Prefix (block B A) H m 24724 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p24704 s386_0
  have p24744 : Prefix (block B A) H m 24744 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p24724 s386_20
  have p24764 : Prefix (block B A) H m 24764 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p24744 s386_40
  have p24768 : Prefix (block B A) H m 24768 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p24764 s386_60
  exact p24768

end ShanDenseSearch.Fano2425Compress.FSparse10
