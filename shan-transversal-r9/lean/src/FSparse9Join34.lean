import FSparse9Split372x20
import FSparse9Split373x20
import FSparse9Join33

namespace ShanDenseSearch.Fano2425Compress.FSparse9
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough23904 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 23904 := by
  have p23808 : Prefix (block B A) H m 23808 := prefixThrough23808 coh sub hh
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
  have p23904 : Prefix (block B A) H m 23904 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=12) checkedE coh sub hh p23892 s373_20
  exact p23904

end ShanDenseSearch.Fano2425Compress.FSparse9
