import FSparse10Split369x20
import FSparse10Split370x20
import FSparse10Split371x20
import FSparse10Split372x20
import FSparse10Split373x20
import FSparse10Split374x20
import FSparse10Join28

namespace ShanDenseSearch.Fano2425Compress.FSparse10
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough24000 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 24000 := by
  have p23616 : Prefix (block B A) H m 23616 := prefixThrough23616 coh sub hh
  have p23636 : Prefix (block B A) H m 23636 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23616 s369_0
  have p23656 : Prefix (block B A) H m 23656 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23636 s369_20
  have p23676 : Prefix (block B A) H m 23676 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23656 s369_40
  have p23680 : Prefix (block B A) H m 23680 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p23676 s369_60
  have p23700 : Prefix (block B A) H m 23700 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23680 s370_0
  have p23720 : Prefix (block B A) H m 23720 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23700 s370_20
  have p23740 : Prefix (block B A) H m 23740 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23720 s370_40
  have p23744 : Prefix (block B A) H m 23744 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p23740 s370_60
  have p23764 : Prefix (block B A) H m 23764 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23744 s371_0
  have p23784 : Prefix (block B A) H m 23784 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23764 s371_20
  have p23804 : Prefix (block B A) H m 23804 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23784 s371_40
  have p23808 : Prefix (block B A) H m 23808 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p23804 s371_60
  have p23828 : Prefix (block B A) H m 23828 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23808 s372_0
  have p23848 : Prefix (block B A) H m 23848 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23828 s372_20
  have p23868 : Prefix (block B A) H m 23868 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23848 s372_40
  have p23872 : Prefix (block B A) H m 23872 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p23868 s372_60
  have p23892 : Prefix (block B A) H m 23892 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23872 s373_0
  have p23912 : Prefix (block B A) H m 23912 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23892 s373_20
  have p23932 : Prefix (block B A) H m 23932 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23912 s373_40
  have p23936 : Prefix (block B A) H m 23936 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p23932 s373_60
  have p23956 : Prefix (block B A) H m 23956 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23936 s374_0
  have p23976 : Prefix (block B A) H m 23976 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23956 s374_20
  have p23996 : Prefix (block B A) H m 23996 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p23976 s374_40
  have p24000 : Prefix (block B A) H m 24000 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p23996 s374_60
  exact p24000

end ShanDenseSearch.Fano2425Compress.FSparse10
