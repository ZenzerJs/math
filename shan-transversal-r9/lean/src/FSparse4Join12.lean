import FSparse4Split192x24
import FSparse4Split193x24
import FSparse4Split194x24
import FSparse4Split195x24
import FSparse4Split196x24
import FSparse4Split197x24
import FSparse4Split198x24
import FSparse4Split199x24
import FSparse4Join11

namespace ShanDenseSearch.Fano2425Compress.FSparse4
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough12800 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 12800 := by
  have p12288 : Prefix (block B A) H m 12288 := prefixThrough12288 coh sub hh
  have p12312 : Prefix (block B A) H m 12312 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p12288 s192_0
  have p12336 : Prefix (block B A) H m 12336 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p12312 s192_24
  have p12352 : Prefix (block B A) H m 12352 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p12336 s192_48
  have p12376 : Prefix (block B A) H m 12376 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p12352 s193_0
  have p12400 : Prefix (block B A) H m 12400 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p12376 s193_24
  have p12416 : Prefix (block B A) H m 12416 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p12400 s193_48
  have p12440 : Prefix (block B A) H m 12440 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p12416 s194_0
  have p12464 : Prefix (block B A) H m 12464 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p12440 s194_24
  have p12480 : Prefix (block B A) H m 12480 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p12464 s194_48
  have p12504 : Prefix (block B A) H m 12504 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p12480 s195_0
  have p12528 : Prefix (block B A) H m 12528 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p12504 s195_24
  have p12544 : Prefix (block B A) H m 12544 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p12528 s195_48
  have p12568 : Prefix (block B A) H m 12568 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p12544 s196_0
  have p12592 : Prefix (block B A) H m 12592 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p12568 s196_24
  have p12608 : Prefix (block B A) H m 12608 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p12592 s196_48
  have p12632 : Prefix (block B A) H m 12632 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p12608 s197_0
  have p12656 : Prefix (block B A) H m 12656 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p12632 s197_24
  have p12672 : Prefix (block B A) H m 12672 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p12656 s197_48
  have p12696 : Prefix (block B A) H m 12696 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p12672 s198_0
  have p12720 : Prefix (block B A) H m 12720 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p12696 s198_24
  have p12736 : Prefix (block B A) H m 12736 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p12720 s198_48
  have p12760 : Prefix (block B A) H m 12760 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p12736 s199_0
  have p12784 : Prefix (block B A) H m 12784 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p12760 s199_24
  have p12800 : Prefix (block B A) H m 12800 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p12784 s199_48
  exact p12800

end ShanDenseSearch.Fano2425Compress.FSparse4
