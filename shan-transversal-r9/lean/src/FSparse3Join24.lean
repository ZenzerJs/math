import FSparse3Split365x24
import FSparse3Split366x24
import FSparse3Split367x24
import FSparse3Split368x24
import FSparse3Split369x24
import FSparse3Split370x24
import FSparse3Split371x24
import FSparse3Split372x24
import FSparse3Split373x24
import FSparse3Join23

namespace ShanDenseSearch.Fano2425Compress.FSparse3
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough23896 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 23896 := by
  have p23384 : Prefix (block B A) H m 23384 := prefixThrough23384 coh sub hh
  have p23408 : Prefix (block B A) H m 23408 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p23384 s365_24
  have p23424 : Prefix (block B A) H m 23424 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p23408 s365_48
  have p23448 : Prefix (block B A) H m 23448 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p23424 s366_0
  have p23472 : Prefix (block B A) H m 23472 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p23448 s366_24
  have p23488 : Prefix (block B A) H m 23488 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p23472 s366_48
  have p23512 : Prefix (block B A) H m 23512 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p23488 s367_0
  have p23536 : Prefix (block B A) H m 23536 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p23512 s367_24
  have p23552 : Prefix (block B A) H m 23552 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p23536 s367_48
  have p23576 : Prefix (block B A) H m 23576 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p23552 s368_0
  have p23600 : Prefix (block B A) H m 23600 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p23576 s368_24
  have p23616 : Prefix (block B A) H m 23616 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p23600 s368_48
  have p23640 : Prefix (block B A) H m 23640 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p23616 s369_0
  have p23664 : Prefix (block B A) H m 23664 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p23640 s369_24
  have p23680 : Prefix (block B A) H m 23680 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p23664 s369_48
  have p23704 : Prefix (block B A) H m 23704 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p23680 s370_0
  have p23728 : Prefix (block B A) H m 23728 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p23704 s370_24
  have p23744 : Prefix (block B A) H m 23744 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p23728 s370_48
  have p23768 : Prefix (block B A) H m 23768 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p23744 s371_0
  have p23792 : Prefix (block B A) H m 23792 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p23768 s371_24
  have p23808 : Prefix (block B A) H m 23808 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p23792 s371_48
  have p23832 : Prefix (block B A) H m 23832 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p23808 s372_0
  have p23856 : Prefix (block B A) H m 23856 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p23832 s372_24
  have p23872 : Prefix (block B A) H m 23872 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p23856 s372_48
  have p23896 : Prefix (block B A) H m 23896 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p23872 s373_0
  exact p23896

end ShanDenseSearch.Fano2425Compress.FSparse3
