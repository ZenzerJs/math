import F2427FU1A10C48
import F2427FU1A10C49
import F2427FU1A10C50
import F2427FU1A10Glue5

namespace ShanDenseSearch.Fano2427FU1.A10
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo6636 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 6636 := by
  have pf6480 : Prefix (block B S) G m 6480 := prefixTo6480 coh sub hslots
  have pf6504 : Prefix (block B S) G m 6504 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf6480 pass144
  have pf6528 : Prefix (block B S) G m 6528 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf6504 pass145
  have pf6552 : Prefix (block B S) G m 6552 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf6528 pass146
  have pf6576 : Prefix (block B S) G m 6576 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf6552 pass147
  have pf6600 : Prefix (block B S) G m 6600 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf6576 pass148
  have pf6624 : Prefix (block B S) G m 6624 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf6600 pass149
  have pf6636 : Prefix (block B S) G m 6636 :=
    Fano2424.Fast.extend (len:=12) eok coh sub hslots pf6624 pass150
  exact pf6636

end ShanDenseSearch.Fano2427FU1.A10
