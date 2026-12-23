import F2427FU1A6C88
import F2427FU1A6C89
import F2427FU1A6C90
import F2427FU1A6Glue10

namespace ShanDenseSearch.Fano2427FU1.A6
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo9511 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 9511 := by
  have pf9360 : Prefix (block B S) G m 9360 := prefixTo9360 coh sub hslots
  have pf9384 : Prefix (block B S) G m 9384 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf9360 pass264
  have pf9408 : Prefix (block B S) G m 9408 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf9384 pass265
  have pf9432 : Prefix (block B S) G m 9432 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf9408 pass266
  have pf9456 : Prefix (block B S) G m 9456 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf9432 pass267
  have pf9480 : Prefix (block B S) G m 9480 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf9456 pass268
  have pf9504 : Prefix (block B S) G m 9504 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf9480 pass269
  have pf9511 : Prefix (block B S) G m 9511 :=
    Fano2424.Fast.extend (len:=7) eok coh sub hslots pf9504 pass270
  exact pf9511

end ShanDenseSearch.Fano2427FU1.A6
