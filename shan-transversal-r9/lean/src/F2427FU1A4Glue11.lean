import F2427FU1A4C88
import F2427FU1A4C89
import F2427FU1A4C90
import F2427FU1A4C91
import F2427FU1A4C92
import F2427FU1A4C93
import F2427FU1A4C94
import F2427FU1A4C95
import F2427FU1A4Glue10

namespace ShanDenseSearch.Fano2427FU1.A4
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo9936 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 9936 := by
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
  have pf9528 : Prefix (block B S) G m 9528 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf9504 pass270
  have pf9552 : Prefix (block B S) G m 9552 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf9528 pass271
  have pf9576 : Prefix (block B S) G m 9576 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf9552 pass272
  have pf9600 : Prefix (block B S) G m 9600 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf9576 pass273
  have pf9624 : Prefix (block B S) G m 9624 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf9600 pass274
  have pf9648 : Prefix (block B S) G m 9648 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf9624 pass275
  have pf9672 : Prefix (block B S) G m 9672 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf9648 pass276
  have pf9696 : Prefix (block B S) G m 9696 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf9672 pass277
  have pf9720 : Prefix (block B S) G m 9720 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf9696 pass278
  have pf9744 : Prefix (block B S) G m 9744 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf9720 pass279
  have pf9768 : Prefix (block B S) G m 9768 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf9744 pass280
  have pf9792 : Prefix (block B S) G m 9792 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf9768 pass281
  have pf9816 : Prefix (block B S) G m 9816 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf9792 pass282
  have pf9840 : Prefix (block B S) G m 9840 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf9816 pass283
  have pf9864 : Prefix (block B S) G m 9864 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf9840 pass284
  have pf9888 : Prefix (block B S) G m 9888 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf9864 pass285
  have pf9912 : Prefix (block B S) G m 9912 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf9888 pass286
  have pf9936 : Prefix (block B S) G m 9936 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf9912 pass287
  exact pf9936

end ShanDenseSearch.Fano2427FU1.A4
