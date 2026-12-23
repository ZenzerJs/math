import F2427FU1A6C80
import F2427FU1A6C81
import F2427FU1A6C82
import F2427FU1A6C83
import F2427FU1A6C84
import F2427FU1A6C85
import F2427FU1A6C86
import F2427FU1A6C87
import F2427FU1A6Glue9

namespace ShanDenseSearch.Fano2427FU1.A6
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo9360 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 9360 := by
  have pf8784 : Prefix (block B S) G m 8784 := prefixTo8784 coh sub hslots
  have pf8808 : Prefix (block B S) G m 8808 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf8784 pass240
  have pf8832 : Prefix (block B S) G m 8832 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf8808 pass241
  have pf8856 : Prefix (block B S) G m 8856 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf8832 pass242
  have pf8880 : Prefix (block B S) G m 8880 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf8856 pass243
  have pf8904 : Prefix (block B S) G m 8904 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf8880 pass244
  have pf8928 : Prefix (block B S) G m 8928 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf8904 pass245
  have pf8952 : Prefix (block B S) G m 8952 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf8928 pass246
  have pf8976 : Prefix (block B S) G m 8976 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf8952 pass247
  have pf9000 : Prefix (block B S) G m 9000 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf8976 pass248
  have pf9024 : Prefix (block B S) G m 9024 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf9000 pass249
  have pf9048 : Prefix (block B S) G m 9048 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf9024 pass250
  have pf9072 : Prefix (block B S) G m 9072 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf9048 pass251
  have pf9096 : Prefix (block B S) G m 9096 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf9072 pass252
  have pf9120 : Prefix (block B S) G m 9120 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf9096 pass253
  have pf9144 : Prefix (block B S) G m 9144 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf9120 pass254
  have pf9168 : Prefix (block B S) G m 9168 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf9144 pass255
  have pf9192 : Prefix (block B S) G m 9192 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf9168 pass256
  have pf9216 : Prefix (block B S) G m 9216 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf9192 pass257
  have pf9240 : Prefix (block B S) G m 9240 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf9216 pass258
  have pf9264 : Prefix (block B S) G m 9264 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf9240 pass259
  have pf9288 : Prefix (block B S) G m 9288 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf9264 pass260
  have pf9312 : Prefix (block B S) G m 9312 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf9288 pass261
  have pf9336 : Prefix (block B S) G m 9336 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf9312 pass262
  have pf9360 : Prefix (block B S) G m 9360 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf9336 pass263
  exact pf9360

end ShanDenseSearch.Fano2427FU1.A6
