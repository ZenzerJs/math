import F2427FU1A0C288
import F2427FU1A0C289
import F2427FU1A0C290
import F2427FU1A0C291
import F2427FU1A0C292
import F2427FU1A0C293
import F2427FU1A0C294
import F2427FU1A0C295
import F2427FU1A0Glue35

namespace ShanDenseSearch.Fano2427FU1.A0
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo24336 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 24336 := by
  have pf23760 : Prefix (block B S) G m 23760 := prefixTo23760 coh sub hslots
  have pf23784 : Prefix (block B S) G m 23784 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf23760 pass864
  have pf23808 : Prefix (block B S) G m 23808 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf23784 pass865
  have pf23832 : Prefix (block B S) G m 23832 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf23808 pass866
  have pf23856 : Prefix (block B S) G m 23856 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf23832 pass867
  have pf23880 : Prefix (block B S) G m 23880 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf23856 pass868
  have pf23904 : Prefix (block B S) G m 23904 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf23880 pass869
  have pf23928 : Prefix (block B S) G m 23928 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf23904 pass870
  have pf23952 : Prefix (block B S) G m 23952 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf23928 pass871
  have pf23976 : Prefix (block B S) G m 23976 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf23952 pass872
  have pf24000 : Prefix (block B S) G m 24000 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf23976 pass873
  have pf24024 : Prefix (block B S) G m 24024 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf24000 pass874
  have pf24048 : Prefix (block B S) G m 24048 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf24024 pass875
  have pf24072 : Prefix (block B S) G m 24072 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf24048 pass876
  have pf24096 : Prefix (block B S) G m 24096 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf24072 pass877
  have pf24120 : Prefix (block B S) G m 24120 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf24096 pass878
  have pf24144 : Prefix (block B S) G m 24144 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf24120 pass879
  have pf24168 : Prefix (block B S) G m 24168 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf24144 pass880
  have pf24192 : Prefix (block B S) G m 24192 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf24168 pass881
  have pf24216 : Prefix (block B S) G m 24216 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf24192 pass882
  have pf24240 : Prefix (block B S) G m 24240 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf24216 pass883
  have pf24264 : Prefix (block B S) G m 24264 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf24240 pass884
  have pf24288 : Prefix (block B S) G m 24288 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf24264 pass885
  have pf24312 : Prefix (block B S) G m 24312 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf24288 pass886
  have pf24336 : Prefix (block B S) G m 24336 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf24312 pass887
  exact pf24336

end ShanDenseSearch.Fano2427FU1.A0
