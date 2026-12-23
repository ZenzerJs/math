import FSparse9Split252x20
import FSparse9Split253x20
import FSparse9Split254x20
import FSparse9Split255x20
import FSparse9Split256x20
import FSparse9Split257x20
import FSparse9Join13

namespace ShanDenseSearch.Fano2425Compress.FSparse9
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open ShanDenseSearch.Fano13 ShanDenseSearch.Fano2424.DAG ShanDenseSearch.Fano2424.Fast
theorem prefixThrough16512 {H : List Mask} (coh : Coherent 4 H)
   (sub : ShanDenseSearch.Fano2424.seed ⊆ H) (hh : H7 (block B A) H) :
    Prefix (block B A) H m 16512 := by
  have p16128 : Prefix (block B A) H m 16128 := prefixThrough16128 coh sub hh
  have p16148 : Prefix (block B A) H m 16148 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p16128 s252_0
  have p16168 : Prefix (block B A) H m 16168 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p16148 s252_20
  have p16188 : Prefix (block B A) H m 16188 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p16168 s252_40
  have p16192 : Prefix (block B A) H m 16192 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p16188 s252_60
  have p16212 : Prefix (block B A) H m 16212 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p16192 s253_0
  have p16232 : Prefix (block B A) H m 16232 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p16212 s253_20
  have p16252 : Prefix (block B A) H m 16252 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p16232 s253_40
  have p16256 : Prefix (block B A) H m 16256 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p16252 s253_60
  have p16276 : Prefix (block B A) H m 16276 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p16256 s254_0
  have p16296 : Prefix (block B A) H m 16296 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p16276 s254_20
  have p16316 : Prefix (block B A) H m 16316 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p16296 s254_40
  have p16320 : Prefix (block B A) H m 16320 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p16316 s254_60
  have p16340 : Prefix (block B A) H m 16340 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p16320 s255_0
  have p16360 : Prefix (block B A) H m 16360 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p16340 s255_20
  have p16380 : Prefix (block B A) H m 16380 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p16360 s255_40
  have p16384 : Prefix (block B A) H m 16384 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p16380 s255_60
  have p16404 : Prefix (block B A) H m 16404 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p16384 s256_0
  have p16424 : Prefix (block B A) H m 16424 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p16404 s256_20
  have p16444 : Prefix (block B A) H m 16444 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p16424 s256_40
  have p16448 : Prefix (block B A) H m 16448 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p16444 s256_60
  have p16468 : Prefix (block B A) H m 16468 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p16448 s257_0
  have p16488 : Prefix (block B A) H m 16488 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p16468 s257_20
  have p16508 : Prefix (block B A) H m 16508 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=20) checkedE coh sub hh p16488 s257_40
  have p16512 : Prefix (block B A) H m 16512 :=
    ShanDenseSearch.Fano2424.Fast.extend (len:=4) checkedE coh sub hh p16508 s257_60
  exact p16512

end ShanDenseSearch.Fano2425Compress.FSparse9
