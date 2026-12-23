import FSparse10Split387x20
import FSparse10Split388x20
import FSparse10Split389x20
import FSparse10Split390x20
import FSparse10Split391x20
import FSparse10Split392x20
import FSparse10Join31

namespace ShanDenseSearch.Fano2425Compress.FSparse10
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough25152 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 25152 := by
  have p24768 : Prefix (block B A) H m 24768 := prefixThrough24768 coh sub hh
  have p24788 : Prefix (block B A) H m 24788 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p24768 s387_0
  have p24808 : Prefix (block B A) H m 24808 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p24788 s387_20
  have p24828 : Prefix (block B A) H m 24828 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p24808 s387_40
  have p24832 : Prefix (block B A) H m 24832 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p24828 s387_60
  have p24852 : Prefix (block B A) H m 24852 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p24832 s388_0
  have p24872 : Prefix (block B A) H m 24872 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p24852 s388_20
  have p24892 : Prefix (block B A) H m 24892 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p24872 s388_40
  have p24896 : Prefix (block B A) H m 24896 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p24892 s388_60
  have p24916 : Prefix (block B A) H m 24916 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p24896 s389_0
  have p24936 : Prefix (block B A) H m 24936 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p24916 s389_20
  have p24956 : Prefix (block B A) H m 24956 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p24936 s389_40
  have p24960 : Prefix (block B A) H m 24960 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p24956 s389_60
  have p24980 : Prefix (block B A) H m 24980 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p24960 s390_0
  have p25000 : Prefix (block B A) H m 25000 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p24980 s390_20
  have p25020 : Prefix (block B A) H m 25020 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p25000 s390_40
  have p25024 : Prefix (block B A) H m 25024 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p25020 s390_60
  have p25044 : Prefix (block B A) H m 25044 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p25024 s391_0
  have p25064 : Prefix (block B A) H m 25064 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p25044 s391_20
  have p25084 : Prefix (block B A) H m 25084 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p25064 s391_40
  have p25088 : Prefix (block B A) H m 25088 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p25084 s391_60
  have p25108 : Prefix (block B A) H m 25108 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p25088 s392_0
  have p25128 : Prefix (block B A) H m 25128 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p25108 s392_20
  have p25148 : Prefix (block B A) H m 25148 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p25128 s392_40
  have p25152 : Prefix (block B A) H m 25152 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p25148 s392_60
  exact p25152

end ShanDenseSearch.Fano2425Compress.FSparse10
