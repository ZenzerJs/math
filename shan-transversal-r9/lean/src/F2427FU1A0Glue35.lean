import F2427FU1A0C280
import F2427FU1A0C281
import F2427FU1A0C282
import F2427FU1A0C283
import F2427FU1A0C284
import F2427FU1A0C285
import F2427FU1A0C286
import F2427FU1A0C287
import F2427FU1A0Glue34

namespace ShanDenseSearch.Fano2427FU1.A0
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo23760 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 23760 := by
  have pf23184 : Prefix (block B S) G m 23184 := prefixTo23184 coh sub hslots
  have pf23208 : Prefix (block B S) G m 23208 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf23184 pass840
  have pf23232 : Prefix (block B S) G m 23232 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf23208 pass841
  have pf23256 : Prefix (block B S) G m 23256 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf23232 pass842
  have pf23280 : Prefix (block B S) G m 23280 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf23256 pass843
  have pf23304 : Prefix (block B S) G m 23304 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf23280 pass844
  have pf23328 : Prefix (block B S) G m 23328 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf23304 pass845
  have pf23352 : Prefix (block B S) G m 23352 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf23328 pass846
  have pf23376 : Prefix (block B S) G m 23376 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf23352 pass847
  have pf23400 : Prefix (block B S) G m 23400 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf23376 pass848
  have pf23424 : Prefix (block B S) G m 23424 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf23400 pass849
  have pf23448 : Prefix (block B S) G m 23448 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf23424 pass850
  have pf23472 : Prefix (block B S) G m 23472 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf23448 pass851
  have pf23496 : Prefix (block B S) G m 23496 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf23472 pass852
  have pf23520 : Prefix (block B S) G m 23520 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf23496 pass853
  have pf23544 : Prefix (block B S) G m 23544 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf23520 pass854
  have pf23568 : Prefix (block B S) G m 23568 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf23544 pass855
  have pf23592 : Prefix (block B S) G m 23592 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf23568 pass856
  have pf23616 : Prefix (block B S) G m 23616 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf23592 pass857
  have pf23640 : Prefix (block B S) G m 23640 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf23616 pass858
  have pf23664 : Prefix (block B S) G m 23664 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf23640 pass859
  have pf23688 : Prefix (block B S) G m 23688 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf23664 pass860
  have pf23712 : Prefix (block B S) G m 23712 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf23688 pass861
  have pf23736 : Prefix (block B S) G m 23736 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf23712 pass862
  have pf23760 : Prefix (block B S) G m 23760 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf23736 pass863
  exact pf23760

end ShanDenseSearch.Fano2427FU1.A0
