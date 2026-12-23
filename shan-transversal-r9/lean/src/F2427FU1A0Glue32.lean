import F2427FU1A0C256
import F2427FU1A0C257
import F2427FU1A0C258
import F2427FU1A0C259
import F2427FU1A0C260
import F2427FU1A0C261
import F2427FU1A0C262
import F2427FU1A0C263
import F2427FU1A0Glue31

namespace ShanDenseSearch.Fano2427FU1.A0
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo22032 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 22032 := by
  have pf21456 : Prefix (block B S) G m 21456 := prefixTo21456 coh sub hslots
  have pf21480 : Prefix (block B S) G m 21480 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf21456 pass768
  have pf21504 : Prefix (block B S) G m 21504 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf21480 pass769
  have pf21528 : Prefix (block B S) G m 21528 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf21504 pass770
  have pf21552 : Prefix (block B S) G m 21552 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf21528 pass771
  have pf21576 : Prefix (block B S) G m 21576 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf21552 pass772
  have pf21600 : Prefix (block B S) G m 21600 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf21576 pass773
  have pf21624 : Prefix (block B S) G m 21624 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf21600 pass774
  have pf21648 : Prefix (block B S) G m 21648 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf21624 pass775
  have pf21672 : Prefix (block B S) G m 21672 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf21648 pass776
  have pf21696 : Prefix (block B S) G m 21696 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf21672 pass777
  have pf21720 : Prefix (block B S) G m 21720 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf21696 pass778
  have pf21744 : Prefix (block B S) G m 21744 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf21720 pass779
  have pf21768 : Prefix (block B S) G m 21768 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf21744 pass780
  have pf21792 : Prefix (block B S) G m 21792 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf21768 pass781
  have pf21816 : Prefix (block B S) G m 21816 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf21792 pass782
  have pf21840 : Prefix (block B S) G m 21840 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf21816 pass783
  have pf21864 : Prefix (block B S) G m 21864 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf21840 pass784
  have pf21888 : Prefix (block B S) G m 21888 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf21864 pass785
  have pf21912 : Prefix (block B S) G m 21912 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf21888 pass786
  have pf21936 : Prefix (block B S) G m 21936 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf21912 pass787
  have pf21960 : Prefix (block B S) G m 21960 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf21936 pass788
  have pf21984 : Prefix (block B S) G m 21984 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf21960 pass789
  have pf22008 : Prefix (block B S) G m 22008 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf21984 pass790
  have pf22032 : Prefix (block B S) G m 22032 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf22008 pass791
  exact pf22032

end ShanDenseSearch.Fano2427FU1.A0
