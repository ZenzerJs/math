import FSparse10C6
import FSparse10C7
import FSparse10C8
import FSparse10C9
import FSparse10C10
import FSparse10C11
import FSparse10Join0

namespace ShanDenseSearch.Fano2425Compress.FSparse10
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough3072 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 3072 := by
  have p1536 : Prefix (block B A) H m 1536 := prefixThrough1536 coh sub hh
  have p1600 : Prefix (block B A) H m 1600 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p1536 test24
  have p1664 : Prefix (block B A) H m 1664 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p1600 test25
  have p1728 : Prefix (block B A) H m 1728 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p1664 test26
  have p1792 : Prefix (block B A) H m 1792 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p1728 test27
  have p1856 : Prefix (block B A) H m 1856 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p1792 test28
  have p1920 : Prefix (block B A) H m 1920 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p1856 test29
  have p1984 : Prefix (block B A) H m 1984 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p1920 test30
  have p2048 : Prefix (block B A) H m 2048 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p1984 test31
  have p2112 : Prefix (block B A) H m 2112 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p2048 test32
  have p2176 : Prefix (block B A) H m 2176 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p2112 test33
  have p2240 : Prefix (block B A) H m 2240 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p2176 test34
  have p2304 : Prefix (block B A) H m 2304 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p2240 test35
  have p2368 : Prefix (block B A) H m 2368 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p2304 test36
  have p2432 : Prefix (block B A) H m 2432 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p2368 test37
  have p2496 : Prefix (block B A) H m 2496 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p2432 test38
  have p2560 : Prefix (block B A) H m 2560 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p2496 test39
  have p2624 : Prefix (block B A) H m 2624 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p2560 test40
  have p2688 : Prefix (block B A) H m 2688 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p2624 test41
  have p2752 : Prefix (block B A) H m 2752 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p2688 test42
  have p2816 : Prefix (block B A) H m 2816 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p2752 test43
  have p2880 : Prefix (block B A) H m 2880 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p2816 test44
  have p2944 : Prefix (block B A) H m 2944 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p2880 test45
  have p3008 : Prefix (block B A) H m 3008 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p2944 test46
  have p3072 : Prefix (block B A) H m 3072 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p3008 test47
  exact p3072

end ShanDenseSearch.Fano2425Compress.FSparse10
