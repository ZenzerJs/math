import FSparse10C0
import FSparse10C1
import FSparse10C2
import FSparse10C3
import FSparse10C4
import FSparse10C5

namespace ShanDenseSearch.Fano2425Compress.FSparse10
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough1536 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 1536 := by
  have p0 : Prefix (block B A) H m 0 := by intro j hj; omega
  have p64 : Prefix (block B A) H m 64 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p0 test0
  have p128 : Prefix (block B A) H m 128 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p64 test1
  have p192 : Prefix (block B A) H m 192 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p128 test2
  have p256 : Prefix (block B A) H m 256 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p192 test3
  have p320 : Prefix (block B A) H m 320 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p256 test4
  have p384 : Prefix (block B A) H m 384 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p320 test5
  have p448 : Prefix (block B A) H m 448 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p384 test6
  have p512 : Prefix (block B A) H m 512 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p448 test7
  have p576 : Prefix (block B A) H m 576 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p512 test8
  have p640 : Prefix (block B A) H m 640 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p576 test9
  have p704 : Prefix (block B A) H m 704 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p640 test10
  have p768 : Prefix (block B A) H m 768 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p704 test11
  have p832 : Prefix (block B A) H m 832 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p768 test12
  have p896 : Prefix (block B A) H m 896 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p832 test13
  have p960 : Prefix (block B A) H m 960 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p896 test14
  have p1024 : Prefix (block B A) H m 1024 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p960 test15
  have p1088 : Prefix (block B A) H m 1088 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p1024 test16
  have p1152 : Prefix (block B A) H m 1152 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p1088 test17
  have p1216 : Prefix (block B A) H m 1216 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p1152 test18
  have p1280 : Prefix (block B A) H m 1280 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p1216 test19
  have p1344 : Prefix (block B A) H m 1344 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p1280 test20
  have p1408 : Prefix (block B A) H m 1408 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p1344 test21
  have p1472 : Prefix (block B A) H m 1472 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p1408 test22
  have p1536 : Prefix (block B A) H m 1536 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=64) checkedE coh sub hh p1472 test23
  exact p1536

end ShanDenseSearch.Fano2425Compress.FSparse10
