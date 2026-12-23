import F2427FU1A0C296
import F2427FU1A0C297
import F2427FU1A0C298
import F2427FU1A0C299
import F2427FU1A0C300
import F2427FU1A0C301
import F2427FU1A0C302
import F2427FU1A0C303
import F2427FU1A0Glue36

namespace ShanDenseSearch.Fano2427FU1.A0
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo24912 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 24912 := by
  have pf24336 : Prefix (block B S) G m 24336 := prefixTo24336 coh sub hslots
  have pf24360 : Prefix (block B S) G m 24360 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf24336 pass888
  have pf24384 : Prefix (block B S) G m 24384 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf24360 pass889
  have pf24408 : Prefix (block B S) G m 24408 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf24384 pass890
  have pf24432 : Prefix (block B S) G m 24432 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf24408 pass891
  have pf24456 : Prefix (block B S) G m 24456 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf24432 pass892
  have pf24480 : Prefix (block B S) G m 24480 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf24456 pass893
  have pf24504 : Prefix (block B S) G m 24504 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf24480 pass894
  have pf24528 : Prefix (block B S) G m 24528 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf24504 pass895
  have pf24552 : Prefix (block B S) G m 24552 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf24528 pass896
  have pf24576 : Prefix (block B S) G m 24576 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf24552 pass897
  have pf24600 : Prefix (block B S) G m 24600 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf24576 pass898
  have pf24624 : Prefix (block B S) G m 24624 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf24600 pass899
  have pf24648 : Prefix (block B S) G m 24648 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf24624 pass900
  have pf24672 : Prefix (block B S) G m 24672 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf24648 pass901
  have pf24696 : Prefix (block B S) G m 24696 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf24672 pass902
  have pf24720 : Prefix (block B S) G m 24720 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf24696 pass903
  have pf24744 : Prefix (block B S) G m 24744 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf24720 pass904
  have pf24768 : Prefix (block B S) G m 24768 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf24744 pass905
  have pf24792 : Prefix (block B S) G m 24792 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf24768 pass906
  have pf24816 : Prefix (block B S) G m 24816 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf24792 pass907
  have pf24840 : Prefix (block B S) G m 24840 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf24816 pass908
  have pf24864 : Prefix (block B S) G m 24864 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf24840 pass909
  have pf24888 : Prefix (block B S) G m 24888 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf24864 pass910
  have pf24912 : Prefix (block B S) G m 24912 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf24888 pass911
  exact pf24912

end ShanDenseSearch.Fano2427FU1.A0
