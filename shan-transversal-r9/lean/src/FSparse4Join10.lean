import FSparse4Split176x24
import FSparse4Split177x24
import FSparse4Split178x24
import FSparse4Split179x24
import FSparse4Split180x24
import FSparse4Split181x24
import FSparse4Split182x24
import FSparse4Split183x24
import FSparse4Join9

namespace ShanDenseSearch.Fano2425Compress.FSparse4
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough11776 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 11776 := by
  have p11264 : Prefix (block B A) H m 11264 := prefixThrough11264 coh sub hh
  have p11288 : Prefix (block B A) H m 11288 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p11264 s176_0
  have p11312 : Prefix (block B A) H m 11312 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p11288 s176_24
  have p11328 : Prefix (block B A) H m 11328 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p11312 s176_48
  have p11352 : Prefix (block B A) H m 11352 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p11328 s177_0
  have p11376 : Prefix (block B A) H m 11376 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p11352 s177_24
  have p11392 : Prefix (block B A) H m 11392 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p11376 s177_48
  have p11416 : Prefix (block B A) H m 11416 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p11392 s178_0
  have p11440 : Prefix (block B A) H m 11440 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p11416 s178_24
  have p11456 : Prefix (block B A) H m 11456 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p11440 s178_48
  have p11480 : Prefix (block B A) H m 11480 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p11456 s179_0
  have p11504 : Prefix (block B A) H m 11504 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p11480 s179_24
  have p11520 : Prefix (block B A) H m 11520 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p11504 s179_48
  have p11544 : Prefix (block B A) H m 11544 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p11520 s180_0
  have p11568 : Prefix (block B A) H m 11568 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p11544 s180_24
  have p11584 : Prefix (block B A) H m 11584 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p11568 s180_48
  have p11608 : Prefix (block B A) H m 11608 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p11584 s181_0
  have p11632 : Prefix (block B A) H m 11632 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p11608 s181_24
  have p11648 : Prefix (block B A) H m 11648 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p11632 s181_48
  have p11672 : Prefix (block B A) H m 11672 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p11648 s182_0
  have p11696 : Prefix (block B A) H m 11696 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p11672 s182_24
  have p11712 : Prefix (block B A) H m 11712 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p11696 s182_48
  have p11736 : Prefix (block B A) H m 11736 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p11712 s183_0
  have p11760 : Prefix (block B A) H m 11760 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p11736 s183_24
  have p11776 : Prefix (block B A) H m 11776 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p11760 s183_48
  exact p11776

end ShanDenseSearch.Fano2425Compress.FSparse4
