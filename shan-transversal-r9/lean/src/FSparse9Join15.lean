import FSparse9Split258x20
import FSparse9Split259x20
import FSparse9Split260x20
import FSparse9Split261x20
import FSparse9Split262x20
import FSparse9Split263x20
import FSparse9Join14

namespace ShanDenseSearch.Fano2425Compress.FSparse9
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough16896 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 16896 := by
  have p16512 : Prefix (block B A) H m 16512 := prefixThrough16512 coh sub hh
  have p16532 : Prefix (block B A) H m 16532 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p16512 s258_0
  have p16552 : Prefix (block B A) H m 16552 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p16532 s258_20
  have p16572 : Prefix (block B A) H m 16572 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p16552 s258_40
  have p16576 : Prefix (block B A) H m 16576 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p16572 s258_60
  have p16596 : Prefix (block B A) H m 16596 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p16576 s259_0
  have p16616 : Prefix (block B A) H m 16616 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p16596 s259_20
  have p16636 : Prefix (block B A) H m 16636 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p16616 s259_40
  have p16640 : Prefix (block B A) H m 16640 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p16636 s259_60
  have p16660 : Prefix (block B A) H m 16660 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p16640 s260_0
  have p16680 : Prefix (block B A) H m 16680 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p16660 s260_20
  have p16700 : Prefix (block B A) H m 16700 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p16680 s260_40
  have p16704 : Prefix (block B A) H m 16704 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p16700 s260_60
  have p16724 : Prefix (block B A) H m 16724 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p16704 s261_0
  have p16744 : Prefix (block B A) H m 16744 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p16724 s261_20
  have p16764 : Prefix (block B A) H m 16764 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p16744 s261_40
  have p16768 : Prefix (block B A) H m 16768 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p16764 s261_60
  have p16788 : Prefix (block B A) H m 16788 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p16768 s262_0
  have p16808 : Prefix (block B A) H m 16808 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p16788 s262_20
  have p16828 : Prefix (block B A) H m 16828 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p16808 s262_40
  have p16832 : Prefix (block B A) H m 16832 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p16828 s262_60
  have p16852 : Prefix (block B A) H m 16852 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p16832 s263_0
  have p16872 : Prefix (block B A) H m 16872 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p16852 s263_20
  have p16892 : Prefix (block B A) H m 16892 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p16872 s263_40
  have p16896 : Prefix (block B A) H m 16896 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p16892 s263_60
  exact p16896

end ShanDenseSearch.Fano2425Compress.FSparse9
