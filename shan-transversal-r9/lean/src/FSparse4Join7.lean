import FSparse4Split152x24
import FSparse4Split153x24
import FSparse4Split154x24
import FSparse4Split155x24
import FSparse4Split156x24
import FSparse4Split157x24
import FSparse4Split158x24
import FSparse4Split159x24
import FSparse4Join6

namespace ShanDenseSearch.Fano2425Compress.FSparse4
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough10240 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 10240 := by
  have p9728 : Prefix (block B A) H m 9728 := prefixThrough9728 coh sub hh
  have p9752 : Prefix (block B A) H m 9752 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p9728 s152_0
  have p9776 : Prefix (block B A) H m 9776 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p9752 s152_24
  have p9792 : Prefix (block B A) H m 9792 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p9776 s152_48
  have p9816 : Prefix (block B A) H m 9816 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p9792 s153_0
  have p9840 : Prefix (block B A) H m 9840 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p9816 s153_24
  have p9856 : Prefix (block B A) H m 9856 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p9840 s153_48
  have p9880 : Prefix (block B A) H m 9880 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p9856 s154_0
  have p9904 : Prefix (block B A) H m 9904 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p9880 s154_24
  have p9920 : Prefix (block B A) H m 9920 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p9904 s154_48
  have p9944 : Prefix (block B A) H m 9944 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p9920 s155_0
  have p9968 : Prefix (block B A) H m 9968 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p9944 s155_24
  have p9984 : Prefix (block B A) H m 9984 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p9968 s155_48
  have p10008 : Prefix (block B A) H m 10008 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p9984 s156_0
  have p10032 : Prefix (block B A) H m 10032 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p10008 s156_24
  have p10048 : Prefix (block B A) H m 10048 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p10032 s156_48
  have p10072 : Prefix (block B A) H m 10072 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p10048 s157_0
  have p10096 : Prefix (block B A) H m 10096 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p10072 s157_24
  have p10112 : Prefix (block B A) H m 10112 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p10096 s157_48
  have p10136 : Prefix (block B A) H m 10136 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p10112 s158_0
  have p10160 : Prefix (block B A) H m 10160 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p10136 s158_24
  have p10176 : Prefix (block B A) H m 10176 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p10160 s158_48
  have p10200 : Prefix (block B A) H m 10200 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p10176 s159_0
  have p10224 : Prefix (block B A) H m 10224 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p10200 s159_24
  have p10240 : Prefix (block B A) H m 10240 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p10224 s159_48
  exact p10240

end ShanDenseSearch.Fano2425Compress.FSparse4
