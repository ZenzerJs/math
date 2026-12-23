import F2427FU1A0C320
import F2427FU1A0C321
import F2427FU1A0C322
import F2427FU1A0C323
import F2427FU1A0C324
import F2427FU1A0C325
import F2427FU1A0C326
import F2427FU1A0C327
import F2427FU1A0Glue39

namespace ShanDenseSearch.Fano2427FU1.A0
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo26640 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 26640 := by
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
  have pf26328 : Prefix (block B S) G m 26328 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf26304 pass970
  have pf26352 : Prefix (block B S) G m 26352 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf26328 pass971
  have pf26376 : Prefix (block B S) G m 26376 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf26352 pass972
  have pf26400 : Prefix (block B S) G m 26400 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf26376 pass973
  have pf26424 : Prefix (block B S) G m 26424 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf26400 pass974
  have pf26448 : Prefix (block B S) G m 26448 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf26424 pass975
  have pf26472 : Prefix (block B S) G m 26472 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf26448 pass976
  have pf26496 : Prefix (block B S) G m 26496 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf26472 pass977
  have pf26520 : Prefix (block B S) G m 26520 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf26496 pass978
  have pf26544 : Prefix (block B S) G m 26544 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf26520 pass979
  have pf26568 : Prefix (block B S) G m 26568 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf26544 pass980
  have pf26592 : Prefix (block B S) G m 26592 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf26568 pass981
  have pf26616 : Prefix (block B S) G m 26616 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf26592 pass982
  have pf26640 : Prefix (block B S) G m 26640 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf26616 pass983
  exact pf26640

end ShanDenseSearch.Fano2427FU1.A0
