import FSparse4Split256x24
import FSparse4Split257x24
import FSparse4Split258x24
import FSparse4Split259x24
import FSparse4Split260x24
import FSparse4Split261x24
import FSparse4Split262x24
import FSparse4Split263x24
import FSparse4Join19

namespace ShanDenseSearch.Fano2425Compress.FSparse4
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough16896 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 16896 := by
  have p16384 : Prefix (block B A) H m 16384 := prefixThrough16384 coh sub hh
  have p16408 : Prefix (block B A) H m 16408 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p16384 s256_0
  have p16432 : Prefix (block B A) H m 16432 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p16408 s256_24
  have p16448 : Prefix (block B A) H m 16448 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p16432 s256_48
  have p16472 : Prefix (block B A) H m 16472 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p16448 s257_0
  have p16496 : Prefix (block B A) H m 16496 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p16472 s257_24
  have p16512 : Prefix (block B A) H m 16512 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p16496 s257_48
  have p16536 : Prefix (block B A) H m 16536 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p16512 s258_0
  have p16560 : Prefix (block B A) H m 16560 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p16536 s258_24
  have p16576 : Prefix (block B A) H m 16576 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p16560 s258_48
  have p16600 : Prefix (block B A) H m 16600 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p16576 s259_0
  have p16624 : Prefix (block B A) H m 16624 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p16600 s259_24
  have p16640 : Prefix (block B A) H m 16640 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p16624 s259_48
  have p16664 : Prefix (block B A) H m 16664 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p16640 s260_0
  have p16688 : Prefix (block B A) H m 16688 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p16664 s260_24
  have p16704 : Prefix (block B A) H m 16704 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p16688 s260_48
  have p16728 : Prefix (block B A) H m 16728 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p16704 s261_0
  have p16752 : Prefix (block B A) H m 16752 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p16728 s261_24
  have p16768 : Prefix (block B A) H m 16768 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p16752 s261_48
  have p16792 : Prefix (block B A) H m 16792 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p16768 s262_0
  have p16816 : Prefix (block B A) H m 16816 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p16792 s262_24
  have p16832 : Prefix (block B A) H m 16832 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p16816 s262_48
  have p16856 : Prefix (block B A) H m 16856 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p16832 s263_0
  have p16880 : Prefix (block B A) H m 16880 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p16856 s263_24
  have p16896 : Prefix (block B A) H m 16896 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p16880 s263_48
  exact p16896

end ShanDenseSearch.Fano2425Compress.FSparse4
