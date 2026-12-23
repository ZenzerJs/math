import F2427FU1A0C312
import F2427FU1A0C313
import F2427FU1A0C314
import F2427FU1A0C315
import F2427FU1A0C316
import F2427FU1A0C317
import F2427FU1A0C318
import F2427FU1A0C319
import F2427FU1A0Glue38

namespace ShanDenseSearch.Fano2427FU1.A0
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo26064 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 26064 := by
  have pf25488 : Prefix (block B S) G m 25488 := prefixTo25488 coh sub hslots
  have pf25512 : Prefix (block B S) G m 25512 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf25488 pass936
  have pf25536 : Prefix (block B S) G m 25536 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf25512 pass937
  have pf25560 : Prefix (block B S) G m 25560 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf25536 pass938
  have pf25584 : Prefix (block B S) G m 25584 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf25560 pass939
  have pf25608 : Prefix (block B S) G m 25608 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf25584 pass940
  have pf25632 : Prefix (block B S) G m 25632 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf25608 pass941
  have pf25656 : Prefix (block B S) G m 25656 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf25632 pass942
  have pf25680 : Prefix (block B S) G m 25680 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf25656 pass943
  have pf25704 : Prefix (block B S) G m 25704 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf25680 pass944
  have pf25728 : Prefix (block B S) G m 25728 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf25704 pass945
  have pf25752 : Prefix (block B S) G m 25752 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf25728 pass946
  have pf25776 : Prefix (block B S) G m 25776 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf25752 pass947
  have pf25800 : Prefix (block B S) G m 25800 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf25776 pass948
  have pf25824 : Prefix (block B S) G m 25824 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf25800 pass949
  have pf25848 : Prefix (block B S) G m 25848 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf25824 pass950
  have pf25872 : Prefix (block B S) G m 25872 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf25848 pass951
  have pf25896 : Prefix (block B S) G m 25896 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf25872 pass952
  have pf25920 : Prefix (block B S) G m 25920 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf25896 pass953
  have pf25944 : Prefix (block B S) G m 25944 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf25920 pass954
  have pf25968 : Prefix (block B S) G m 25968 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf25944 pass955
  have pf25992 : Prefix (block B S) G m 25992 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf25968 pass956
  have pf26016 : Prefix (block B S) G m 26016 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf25992 pass957
  have pf26040 : Prefix (block B S) G m 26040 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf26016 pass958
  have pf26064 : Prefix (block B S) G m 26064 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf26040 pass959
  exact pf26064

end ShanDenseSearch.Fano2427FU1.A0
