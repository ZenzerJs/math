import FSparse9Split348x20
import FSparse9Split349x20
import FSparse9Split350x20
import FSparse9Split351x20
import FSparse9Split352x20
import FSparse9Split353x20
import FSparse9Join29

namespace ShanDenseSearch.Fano2425Compress.FSparse9
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough22656 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 22656 := by
  have p22272 : Prefix (block B A) H m 22272 := prefixThrough22272 coh sub hh
  have p22292 : Prefix (block B A) H m 22292 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22272 s348_0
  have p22312 : Prefix (block B A) H m 22312 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22292 s348_20
  have p22332 : Prefix (block B A) H m 22332 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22312 s348_40
  have p22336 : Prefix (block B A) H m 22336 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p22332 s348_60
  have p22356 : Prefix (block B A) H m 22356 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22336 s349_0
  have p22376 : Prefix (block B A) H m 22376 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22356 s349_20
  have p22396 : Prefix (block B A) H m 22396 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22376 s349_40
  have p22400 : Prefix (block B A) H m 22400 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p22396 s349_60
  have p22420 : Prefix (block B A) H m 22420 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22400 s350_0
  have p22440 : Prefix (block B A) H m 22440 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22420 s350_20
  have p22460 : Prefix (block B A) H m 22460 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22440 s350_40
  have p22464 : Prefix (block B A) H m 22464 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p22460 s350_60
  have p22484 : Prefix (block B A) H m 22484 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22464 s351_0
  have p22504 : Prefix (block B A) H m 22504 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22484 s351_20
  have p22524 : Prefix (block B A) H m 22524 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22504 s351_40
  have p22528 : Prefix (block B A) H m 22528 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p22524 s351_60
  have p22548 : Prefix (block B A) H m 22548 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22528 s352_0
  have p22568 : Prefix (block B A) H m 22568 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22548 s352_20
  have p22588 : Prefix (block B A) H m 22588 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22568 s352_40
  have p22592 : Prefix (block B A) H m 22592 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p22588 s352_60
  have p22612 : Prefix (block B A) H m 22612 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22592 s353_0
  have p22632 : Prefix (block B A) H m 22632 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22612 s353_20
  have p22652 : Prefix (block B A) H m 22652 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p22632 s353_40
  have p22656 : Prefix (block B A) H m 22656 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p22652 s353_60
  exact p22656

end ShanDenseSearch.Fano2425Compress.FSparse9
