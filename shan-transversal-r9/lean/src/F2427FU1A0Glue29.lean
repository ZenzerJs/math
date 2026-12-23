import F2427FU1A0C232
import F2427FU1A0C233
import F2427FU1A0C234
import F2427FU1A0C235
import F2427FU1A0C236
import F2427FU1A0C237
import F2427FU1A0C238
import F2427FU1A0C239
import F2427FU1A0Glue28

namespace ShanDenseSearch.Fano2427FU1.A0
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo20304 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 20304 := by
  have pf19728 : Prefix (block B S) G m 19728 := prefixTo19728 coh sub hslots
  have pf19752 : Prefix (block B S) G m 19752 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf19728 pass696
  have pf19776 : Prefix (block B S) G m 19776 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf19752 pass697
  have pf19800 : Prefix (block B S) G m 19800 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf19776 pass698
  have pf19824 : Prefix (block B S) G m 19824 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf19800 pass699
  have pf19848 : Prefix (block B S) G m 19848 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf19824 pass700
  have pf19872 : Prefix (block B S) G m 19872 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf19848 pass701
  have pf19896 : Prefix (block B S) G m 19896 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf19872 pass702
  have pf19920 : Prefix (block B S) G m 19920 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf19896 pass703
  have pf19944 : Prefix (block B S) G m 19944 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf19920 pass704
  have pf19968 : Prefix (block B S) G m 19968 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf19944 pass705
  have pf19992 : Prefix (block B S) G m 19992 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf19968 pass706
  have pf20016 : Prefix (block B S) G m 20016 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf19992 pass707
  have pf20040 : Prefix (block B S) G m 20040 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf20016 pass708
  have pf20064 : Prefix (block B S) G m 20064 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf20040 pass709
  have pf20088 : Prefix (block B S) G m 20088 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf20064 pass710
  have pf20112 : Prefix (block B S) G m 20112 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf20088 pass711
  have pf20136 : Prefix (block B S) G m 20136 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf20112 pass712
  have pf20160 : Prefix (block B S) G m 20160 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf20136 pass713
  have pf20184 : Prefix (block B S) G m 20184 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf20160 pass714
  have pf20208 : Prefix (block B S) G m 20208 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf20184 pass715
  have pf20232 : Prefix (block B S) G m 20232 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf20208 pass716
  have pf20256 : Prefix (block B S) G m 20256 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf20232 pass717
  have pf20280 : Prefix (block B S) G m 20280 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf20256 pass718
  have pf20304 : Prefix (block B S) G m 20304 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf20280 pass719
  exact pf20304

end ShanDenseSearch.Fano2427FU1.A0
