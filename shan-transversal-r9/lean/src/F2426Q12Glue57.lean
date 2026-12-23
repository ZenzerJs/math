import F2426Q12C456
import F2426Q12C457
import F2426Q12C458
import F2426Q12Glue56

namespace ShanDenseSearch.Fano2426Numeric.Q12
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo36031 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 36031 := by
  have pf35856 : Prefix (block B S) G m 35856 := prefixTo35856 coh sub hslots
  have pf35880 : Prefix (block B S) G m 35880 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf35856 pass1368
  have pf35904 : Prefix (block B S) G m 35904 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf35880 pass1369
  have pf35928 : Prefix (block B S) G m 35928 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf35904 pass1370
  have pf35952 : Prefix (block B S) G m 35952 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf35928 pass1371
  have pf35976 : Prefix (block B S) G m 35976 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf35952 pass1372
  have pf36000 : Prefix (block B S) G m 36000 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf35976 pass1373
  have pf36024 : Prefix (block B S) G m 36024 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf36000 pass1374
  have pf36031 : Prefix (block B S) G m 36031 :=
    Fano2424.Fast.extend (len:=7) eok coh sub hslots pf36024 pass1375
  exact pf36031

end ShanDenseSearch.Fano2426Numeric.Q12
