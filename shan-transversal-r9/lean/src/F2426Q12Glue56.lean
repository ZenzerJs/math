import F2426Q12C448
import F2426Q12C449
import F2426Q12C450
import F2426Q12C451
import F2426Q12C452
import F2426Q12C453
import F2426Q12C454
import F2426Q12C455
import F2426Q12Glue55

namespace ShanDenseSearch.Fano2426Numeric.Q12
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo35856 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 35856 := by
  have pf35280 : Prefix (block B S) G m 35280 := prefixTo35280 coh sub hslots
  have pf35304 : Prefix (block B S) G m 35304 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf35280 pass1344
  have pf35328 : Prefix (block B S) G m 35328 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf35304 pass1345
  have pf35352 : Prefix (block B S) G m 35352 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf35328 pass1346
  have pf35376 : Prefix (block B S) G m 35376 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf35352 pass1347
  have pf35400 : Prefix (block B S) G m 35400 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf35376 pass1348
  have pf35424 : Prefix (block B S) G m 35424 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf35400 pass1349
  have pf35448 : Prefix (block B S) G m 35448 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf35424 pass1350
  have pf35472 : Prefix (block B S) G m 35472 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf35448 pass1351
  have pf35496 : Prefix (block B S) G m 35496 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf35472 pass1352
  have pf35520 : Prefix (block B S) G m 35520 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf35496 pass1353
  have pf35544 : Prefix (block B S) G m 35544 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf35520 pass1354
  have pf35568 : Prefix (block B S) G m 35568 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf35544 pass1355
  have pf35592 : Prefix (block B S) G m 35592 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf35568 pass1356
  have pf35616 : Prefix (block B S) G m 35616 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf35592 pass1357
  have pf35640 : Prefix (block B S) G m 35640 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf35616 pass1358
  have pf35664 : Prefix (block B S) G m 35664 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf35640 pass1359
  have pf35688 : Prefix (block B S) G m 35688 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf35664 pass1360
  have pf35712 : Prefix (block B S) G m 35712 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf35688 pass1361
  have pf35736 : Prefix (block B S) G m 35736 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf35712 pass1362
  have pf35760 : Prefix (block B S) G m 35760 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf35736 pass1363
  have pf35784 : Prefix (block B S) G m 35784 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf35760 pass1364
  have pf35808 : Prefix (block B S) G m 35808 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf35784 pass1365
  have pf35832 : Prefix (block B S) G m 35832 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf35808 pass1366
  have pf35856 : Prefix (block B S) G m 35856 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf35832 pass1367
  exact pf35856

end ShanDenseSearch.Fano2426Numeric.Q12
