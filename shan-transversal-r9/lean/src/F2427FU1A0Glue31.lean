import F2427FU1A0C248
import F2427FU1A0C249
import F2427FU1A0C250
import F2427FU1A0C251
import F2427FU1A0C252
import F2427FU1A0C253
import F2427FU1A0C254
import F2427FU1A0C255
import F2427FU1A0Glue30

namespace ShanDenseSearch.Fano2427FU1.A0
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo21456 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 21456 := by
  have pf20880 : Prefix (block B S) G m 20880 := prefixTo20880 coh sub hslots
  have pf20904 : Prefix (block B S) G m 20904 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf20880 pass744
  have pf20928 : Prefix (block B S) G m 20928 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf20904 pass745
  have pf20952 : Prefix (block B S) G m 20952 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf20928 pass746
  have pf20976 : Prefix (block B S) G m 20976 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf20952 pass747
  have pf21000 : Prefix (block B S) G m 21000 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf20976 pass748
  have pf21024 : Prefix (block B S) G m 21024 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf21000 pass749
  have pf21048 : Prefix (block B S) G m 21048 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf21024 pass750
  have pf21072 : Prefix (block B S) G m 21072 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf21048 pass751
  have pf21096 : Prefix (block B S) G m 21096 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf21072 pass752
  have pf21120 : Prefix (block B S) G m 21120 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf21096 pass753
  have pf21144 : Prefix (block B S) G m 21144 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf21120 pass754
  have pf21168 : Prefix (block B S) G m 21168 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf21144 pass755
  have pf21192 : Prefix (block B S) G m 21192 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf21168 pass756
  have pf21216 : Prefix (block B S) G m 21216 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf21192 pass757
  have pf21240 : Prefix (block B S) G m 21240 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf21216 pass758
  have pf21264 : Prefix (block B S) G m 21264 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf21240 pass759
  have pf21288 : Prefix (block B S) G m 21288 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf21264 pass760
  have pf21312 : Prefix (block B S) G m 21312 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf21288 pass761
  have pf21336 : Prefix (block B S) G m 21336 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf21312 pass762
  have pf21360 : Prefix (block B S) G m 21360 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf21336 pass763
  have pf21384 : Prefix (block B S) G m 21384 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf21360 pass764
  have pf21408 : Prefix (block B S) G m 21408 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf21384 pass765
  have pf21432 : Prefix (block B S) G m 21432 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf21408 pass766
  have pf21456 : Prefix (block B S) G m 21456 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf21432 pass767
  exact pf21456

end ShanDenseSearch.Fano2427FU1.A0
