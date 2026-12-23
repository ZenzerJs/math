import F2427FU1A0C152
import F2427FU1A0C153
import F2427FU1A0C154
import F2427FU1A0C155
import F2427FU1A0C156
import F2427FU1A0C157
import F2427FU1A0C158
import F2427FU1A0C159
import F2427FU1A0Glue18

namespace ShanDenseSearch.Fano2427FU1.A0
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo14544 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 14544 := by
  have pf13968 : Prefix (block B S) G m 13968 := prefixTo13968 coh sub hslots
  have pf13992 : Prefix (block B S) G m 13992 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf13968 pass456
  have pf14016 : Prefix (block B S) G m 14016 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf13992 pass457
  have pf14040 : Prefix (block B S) G m 14040 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf14016 pass458
  have pf14064 : Prefix (block B S) G m 14064 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf14040 pass459
  have pf14088 : Prefix (block B S) G m 14088 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf14064 pass460
  have pf14112 : Prefix (block B S) G m 14112 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf14088 pass461
  have pf14136 : Prefix (block B S) G m 14136 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf14112 pass462
  have pf14160 : Prefix (block B S) G m 14160 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf14136 pass463
  have pf14184 : Prefix (block B S) G m 14184 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf14160 pass464
  have pf14208 : Prefix (block B S) G m 14208 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf14184 pass465
  have pf14232 : Prefix (block B S) G m 14232 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf14208 pass466
  have pf14256 : Prefix (block B S) G m 14256 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf14232 pass467
  have pf14280 : Prefix (block B S) G m 14280 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf14256 pass468
  have pf14304 : Prefix (block B S) G m 14304 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf14280 pass469
  have pf14328 : Prefix (block B S) G m 14328 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf14304 pass470
  have pf14352 : Prefix (block B S) G m 14352 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf14328 pass471
  have pf14376 : Prefix (block B S) G m 14376 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf14352 pass472
  have pf14400 : Prefix (block B S) G m 14400 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf14376 pass473
  have pf14424 : Prefix (block B S) G m 14424 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf14400 pass474
  have pf14448 : Prefix (block B S) G m 14448 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf14424 pass475
  have pf14472 : Prefix (block B S) G m 14472 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf14448 pass476
  have pf14496 : Prefix (block B S) G m 14496 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf14472 pass477
  have pf14520 : Prefix (block B S) G m 14520 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf14496 pass478
  have pf14544 : Prefix (block B S) G m 14544 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf14520 pass479
  exact pf14544

end ShanDenseSearch.Fano2427FU1.A0
