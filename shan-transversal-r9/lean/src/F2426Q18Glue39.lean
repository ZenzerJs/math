import F2426Q18C312
import F2426Q18C313
import F2426Q18C314
import F2426Q18Glue38

namespace ShanDenseSearch.Fano2426Numeric.Q18
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo25693 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 25693 := by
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
  have pf25693 : Prefix (block B S) G m 25693 :=
    Fano2424.Fast.extend (len:=13) eok coh sub hslots pf25680 pass944
  exact pf25693

end ShanDenseSearch.Fano2426Numeric.Q18
