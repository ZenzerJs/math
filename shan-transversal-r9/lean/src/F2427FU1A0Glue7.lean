import F2427FU1A0C56
import F2427FU1A0C57
import F2427FU1A0C58
import F2427FU1A0C59
import F2427FU1A0C60
import F2427FU1A0C61
import F2427FU1A0C62
import F2427FU1A0C63
import F2427FU1A0Glue6

namespace ShanDenseSearch.Fano2427FU1.A0
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo7632 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 7632 := by
  have pf7056 : Prefix (block B S) G m 7056 := prefixTo7056 coh sub hslots
  have pf7080 : Prefix (block B S) G m 7080 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf7056 pass168
  have pf7104 : Prefix (block B S) G m 7104 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf7080 pass169
  have pf7128 : Prefix (block B S) G m 7128 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf7104 pass170
  have pf7152 : Prefix (block B S) G m 7152 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf7128 pass171
  have pf7176 : Prefix (block B S) G m 7176 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf7152 pass172
  have pf7200 : Prefix (block B S) G m 7200 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf7176 pass173
  have pf7224 : Prefix (block B S) G m 7224 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf7200 pass174
  have pf7248 : Prefix (block B S) G m 7248 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf7224 pass175
  have pf7272 : Prefix (block B S) G m 7272 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf7248 pass176
  have pf7296 : Prefix (block B S) G m 7296 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf7272 pass177
  have pf7320 : Prefix (block B S) G m 7320 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf7296 pass178
  have pf7344 : Prefix (block B S) G m 7344 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf7320 pass179
  have pf7368 : Prefix (block B S) G m 7368 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf7344 pass180
  have pf7392 : Prefix (block B S) G m 7392 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf7368 pass181
  have pf7416 : Prefix (block B S) G m 7416 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf7392 pass182
  have pf7440 : Prefix (block B S) G m 7440 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf7416 pass183
  have pf7464 : Prefix (block B S) G m 7464 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf7440 pass184
  have pf7488 : Prefix (block B S) G m 7488 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf7464 pass185
  have pf7512 : Prefix (block B S) G m 7512 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf7488 pass186
  have pf7536 : Prefix (block B S) G m 7536 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf7512 pass187
  have pf7560 : Prefix (block B S) G m 7560 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf7536 pass188
  have pf7584 : Prefix (block B S) G m 7584 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf7560 pass189
  have pf7608 : Prefix (block B S) G m 7608 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf7584 pass190
  have pf7632 : Prefix (block B S) G m 7632 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf7608 pass191
  exact pf7632

end ShanDenseSearch.Fano2427FU1.A0
