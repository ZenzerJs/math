import F2426Q12C424
import F2426Q12C425
import F2426Q12C426
import F2426Q12C427
import F2426Q12C428
import F2426Q12C429
import F2426Q12C430
import F2426Q12C431
import F2426Q12Glue52

namespace ShanDenseSearch.Fano2426Numeric.Q12
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo34128 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 34128 := by
  have pf33552 : Prefix (block B S) G m 33552 := prefixTo33552 coh sub hslots
  have pf33576 : Prefix (block B S) G m 33576 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf33552 pass1272
  have pf33600 : Prefix (block B S) G m 33600 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf33576 pass1273
  have pf33624 : Prefix (block B S) G m 33624 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf33600 pass1274
  have pf33648 : Prefix (block B S) G m 33648 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf33624 pass1275
  have pf33672 : Prefix (block B S) G m 33672 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf33648 pass1276
  have pf33696 : Prefix (block B S) G m 33696 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf33672 pass1277
  have pf33720 : Prefix (block B S) G m 33720 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf33696 pass1278
  have pf33744 : Prefix (block B S) G m 33744 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf33720 pass1279
  have pf33768 : Prefix (block B S) G m 33768 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf33744 pass1280
  have pf33792 : Prefix (block B S) G m 33792 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf33768 pass1281
  have pf33816 : Prefix (block B S) G m 33816 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf33792 pass1282
  have pf33840 : Prefix (block B S) G m 33840 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf33816 pass1283
  have pf33864 : Prefix (block B S) G m 33864 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf33840 pass1284
  have pf33888 : Prefix (block B S) G m 33888 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf33864 pass1285
  have pf33912 : Prefix (block B S) G m 33912 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf33888 pass1286
  have pf33936 : Prefix (block B S) G m 33936 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf33912 pass1287
  have pf33960 : Prefix (block B S) G m 33960 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf33936 pass1288
  have pf33984 : Prefix (block B S) G m 33984 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf33960 pass1289
  have pf34008 : Prefix (block B S) G m 34008 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf33984 pass1290
  have pf34032 : Prefix (block B S) G m 34032 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf34008 pass1291
  have pf34056 : Prefix (block B S) G m 34056 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf34032 pass1292
  have pf34080 : Prefix (block B S) G m 34080 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf34056 pass1293
  have pf34104 : Prefix (block B S) G m 34104 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf34080 pass1294
  have pf34128 : Prefix (block B S) G m 34128 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf34104 pass1295
  exact pf34128

end ShanDenseSearch.Fano2426Numeric.Q12
