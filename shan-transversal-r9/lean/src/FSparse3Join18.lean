import FSparse3Split317x24
import FSparse3Split318x24
import FSparse3Split319x24
import FSparse3Split320x24
import FSparse3Split321x24
import FSparse3Split322x24
import FSparse3Split323x24
import FSparse3Split324x24
import FSparse3Split325x24
import FSparse3Join17

namespace ShanDenseSearch.Fano2425Compress.FSparse3
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough20824 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 20824 := by
  have p20312 : Prefix (block B A) H m 20312 := prefixThrough20312 coh sub hh
  have p20336 : Prefix (block B A) H m 20336 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p20312 s317_24
  have p20352 : Prefix (block B A) H m 20352 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p20336 s317_48
  have p20376 : Prefix (block B A) H m 20376 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p20352 s318_0
  have p20400 : Prefix (block B A) H m 20400 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p20376 s318_24
  have p20416 : Prefix (block B A) H m 20416 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p20400 s318_48
  have p20440 : Prefix (block B A) H m 20440 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p20416 s319_0
  have p20464 : Prefix (block B A) H m 20464 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p20440 s319_24
  have p20480 : Prefix (block B A) H m 20480 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p20464 s319_48
  have p20504 : Prefix (block B A) H m 20504 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p20480 s320_0
  have p20528 : Prefix (block B A) H m 20528 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p20504 s320_24
  have p20544 : Prefix (block B A) H m 20544 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p20528 s320_48
  have p20568 : Prefix (block B A) H m 20568 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p20544 s321_0
  have p20592 : Prefix (block B A) H m 20592 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p20568 s321_24
  have p20608 : Prefix (block B A) H m 20608 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p20592 s321_48
  have p20632 : Prefix (block B A) H m 20632 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p20608 s322_0
  have p20656 : Prefix (block B A) H m 20656 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p20632 s322_24
  have p20672 : Prefix (block B A) H m 20672 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p20656 s322_48
  have p20696 : Prefix (block B A) H m 20696 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p20672 s323_0
  have p20720 : Prefix (block B A) H m 20720 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p20696 s323_24
  have p20736 : Prefix (block B A) H m 20736 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p20720 s323_48
  have p20760 : Prefix (block B A) H m 20760 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p20736 s324_0
  have p20784 : Prefix (block B A) H m 20784 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p20760 s324_24
  have p20800 : Prefix (block B A) H m 20800 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=16) checkedE coh sub hh p20784 s324_48
  have p20824 : Prefix (block B A) H m 20824 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=24) checkedE coh sub hh p20800 s325_0
  exact p20824

end ShanDenseSearch.Fano2425Compress.FSparse3
