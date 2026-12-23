import FSparse10Split261x20
import FSparse10Split262x20
import FSparse10Split263x20
import FSparse10Split264x20
import FSparse10Split265x20
import FSparse10Split266x20
import FSparse10Join10

namespace ShanDenseSearch.Fano2425Compress.FSparse10
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough17088 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 17088 := by
  have p16704 : Prefix (block B A) H m 16704 := prefixThrough16704 coh sub hh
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
  have p16916 : Prefix (block B A) H m 16916 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p16896 s264_0
  have p16936 : Prefix (block B A) H m 16936 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p16916 s264_20
  have p16956 : Prefix (block B A) H m 16956 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p16936 s264_40
  have p16960 : Prefix (block B A) H m 16960 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p16956 s264_60
  have p16980 : Prefix (block B A) H m 16980 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p16960 s265_0
  have p17000 : Prefix (block B A) H m 17000 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p16980 s265_20
  have p17020 : Prefix (block B A) H m 17020 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17000 s265_40
  have p17024 : Prefix (block B A) H m 17024 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p17020 s265_60
  have p17044 : Prefix (block B A) H m 17044 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17024 s266_0
  have p17064 : Prefix (block B A) H m 17064 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17044 s266_20
  have p17084 : Prefix (block B A) H m 17084 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p17064 s266_40
  have p17088 : Prefix (block B A) H m 17088 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p17084 s266_60
  exact p17088

end ShanDenseSearch.Fano2425Compress.FSparse10
