import F2427FU1A0C272
import F2427FU1A0C273
import F2427FU1A0C274
import F2427FU1A0C275
import F2427FU1A0C276
import F2427FU1A0C277
import F2427FU1A0C278
import F2427FU1A0C279
import F2427FU1A0Glue33

namespace ShanDenseSearch.Fano2427FU1.A0
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo23184 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 23184 := by
  have pf22608 : Prefix (block B S) G m 22608 := prefixTo22608 coh sub hslots
  have pf22632 : Prefix (block B S) G m 22632 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf22608 pass816
  have pf22656 : Prefix (block B S) G m 22656 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf22632 pass817
  have pf22680 : Prefix (block B S) G m 22680 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf22656 pass818
  have pf22704 : Prefix (block B S) G m 22704 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf22680 pass819
  have pf22728 : Prefix (block B S) G m 22728 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf22704 pass820
  have pf22752 : Prefix (block B S) G m 22752 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf22728 pass821
  have pf22776 : Prefix (block B S) G m 22776 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf22752 pass822
  have pf22800 : Prefix (block B S) G m 22800 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf22776 pass823
  have pf22824 : Prefix (block B S) G m 22824 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf22800 pass824
  have pf22848 : Prefix (block B S) G m 22848 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf22824 pass825
  have pf22872 : Prefix (block B S) G m 22872 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf22848 pass826
  have pf22896 : Prefix (block B S) G m 22896 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf22872 pass827
  have pf22920 : Prefix (block B S) G m 22920 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf22896 pass828
  have pf22944 : Prefix (block B S) G m 22944 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf22920 pass829
  have pf22968 : Prefix (block B S) G m 22968 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf22944 pass830
  have pf22992 : Prefix (block B S) G m 22992 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf22968 pass831
  have pf23016 : Prefix (block B S) G m 23016 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf22992 pass832
  have pf23040 : Prefix (block B S) G m 23040 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf23016 pass833
  have pf23064 : Prefix (block B S) G m 23064 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf23040 pass834
  have pf23088 : Prefix (block B S) G m 23088 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf23064 pass835
  have pf23112 : Prefix (block B S) G m 23112 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf23088 pass836
  have pf23136 : Prefix (block B S) G m 23136 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf23112 pass837
  have pf23160 : Prefix (block B S) G m 23160 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf23136 pass838
  have pf23184 : Prefix (block B S) G m 23184 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf23160 pass839
  exact pf23184

end ShanDenseSearch.Fano2427FU1.A0
