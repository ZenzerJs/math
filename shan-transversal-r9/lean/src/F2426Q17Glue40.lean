import F2426Q17C320
import F2426Q17C321
import F2426Q17C322
import F2426Q17C323
import F2426Q17Glue39

namespace ShanDenseSearch.Fano2426Numeric.Q17
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo26322 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 26322 := by
  have pf26064 : Prefix (block B S) G m 26064 := prefixTo26064 coh sub hslots
  have pf26088 : Prefix (block B S) G m 26088 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf26064 pass960
  have pf26112 : Prefix (block B S) G m 26112 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf26088 pass961
  have pf26136 : Prefix (block B S) G m 26136 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf26112 pass962
  have pf26160 : Prefix (block B S) G m 26160 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf26136 pass963
  have pf26184 : Prefix (block B S) G m 26184 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf26160 pass964
  have pf26208 : Prefix (block B S) G m 26208 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf26184 pass965
  have pf26232 : Prefix (block B S) G m 26232 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf26208 pass966
  have pf26256 : Prefix (block B S) G m 26256 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf26232 pass967
  have pf26280 : Prefix (block B S) G m 26280 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf26256 pass968
  have pf26304 : Prefix (block B S) G m 26304 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf26280 pass969
  have pf26322 : Prefix (block B S) G m 26322 :=
    Fano2424.Fast.extend (len:=18) eok coh sub hslots pf26304 pass970
  exact pf26322

end ShanDenseSearch.Fano2426Numeric.Q17
