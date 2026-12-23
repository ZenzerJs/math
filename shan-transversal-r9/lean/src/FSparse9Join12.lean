import FSparse9Split240x20
import FSparse9Split241x20
import FSparse9Split242x20
import FSparse9Split243x20
import FSparse9Split244x20
import FSparse9Split245x20
import FSparse9Join11

namespace ShanDenseSearch.Fano2425Compress.FSparse9
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough15744 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 15744 := by
  have p15360 : Prefix (block B A) H m 15360 := prefixThrough15360 coh sub hh
  have p15380 : Prefix (block B A) H m 15380 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p15360 s240_0
  have p15400 : Prefix (block B A) H m 15400 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p15380 s240_20
  have p15420 : Prefix (block B A) H m 15420 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p15400 s240_40
  have p15424 : Prefix (block B A) H m 15424 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p15420 s240_60
  have p15444 : Prefix (block B A) H m 15444 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p15424 s241_0
  have p15464 : Prefix (block B A) H m 15464 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p15444 s241_20
  have p15484 : Prefix (block B A) H m 15484 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p15464 s241_40
  have p15488 : Prefix (block B A) H m 15488 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p15484 s241_60
  have p15508 : Prefix (block B A) H m 15508 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p15488 s242_0
  have p15528 : Prefix (block B A) H m 15528 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p15508 s242_20
  have p15548 : Prefix (block B A) H m 15548 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p15528 s242_40
  have p15552 : Prefix (block B A) H m 15552 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p15548 s242_60
  have p15572 : Prefix (block B A) H m 15572 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p15552 s243_0
  have p15592 : Prefix (block B A) H m 15592 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p15572 s243_20
  have p15612 : Prefix (block B A) H m 15612 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p15592 s243_40
  have p15616 : Prefix (block B A) H m 15616 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p15612 s243_60
  have p15636 : Prefix (block B A) H m 15636 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p15616 s244_0
  have p15656 : Prefix (block B A) H m 15656 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p15636 s244_20
  have p15676 : Prefix (block B A) H m 15676 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p15656 s244_40
  have p15680 : Prefix (block B A) H m 15680 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p15676 s244_60
  have p15700 : Prefix (block B A) H m 15700 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p15680 s245_0
  have p15720 : Prefix (block B A) H m 15720 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p15700 s245_20
  have p15740 : Prefix (block B A) H m 15740 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p15720 s245_40
  have p15744 : Prefix (block B A) H m 15744 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p15740 s245_60
  exact p15744

end ShanDenseSearch.Fano2425Compress.FSparse9
