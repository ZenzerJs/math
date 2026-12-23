import F2427FU1A0C240
import F2427FU1A0C241
import F2427FU1A0C242
import F2427FU1A0C243
import F2427FU1A0C244
import F2427FU1A0C245
import F2427FU1A0C246
import F2427FU1A0C247
import F2427FU1A0Glue29

namespace ShanDenseSearch.Fano2427FU1.A0
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo20880 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 20880 := by
  have pf20304 : Prefix (block B S) G m 20304 := prefixTo20304 coh sub hslots
  have pf20328 : Prefix (block B S) G m 20328 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf20304 pass720
  have pf20352 : Prefix (block B S) G m 20352 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf20328 pass721
  have pf20376 : Prefix (block B S) G m 20376 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf20352 pass722
  have pf20400 : Prefix (block B S) G m 20400 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf20376 pass723
  have pf20424 : Prefix (block B S) G m 20424 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf20400 pass724
  have pf20448 : Prefix (block B S) G m 20448 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf20424 pass725
  have pf20472 : Prefix (block B S) G m 20472 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf20448 pass726
  have pf20496 : Prefix (block B S) G m 20496 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf20472 pass727
  have pf20520 : Prefix (block B S) G m 20520 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf20496 pass728
  have pf20544 : Prefix (block B S) G m 20544 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf20520 pass729
  have pf20568 : Prefix (block B S) G m 20568 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf20544 pass730
  have pf20592 : Prefix (block B S) G m 20592 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf20568 pass731
  have pf20616 : Prefix (block B S) G m 20616 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf20592 pass732
  have pf20640 : Prefix (block B S) G m 20640 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf20616 pass733
  have pf20664 : Prefix (block B S) G m 20664 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf20640 pass734
  have pf20688 : Prefix (block B S) G m 20688 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf20664 pass735
  have pf20712 : Prefix (block B S) G m 20712 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf20688 pass736
  have pf20736 : Prefix (block B S) G m 20736 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf20712 pass737
  have pf20760 : Prefix (block B S) G m 20760 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf20736 pass738
  have pf20784 : Prefix (block B S) G m 20784 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf20760 pass739
  have pf20808 : Prefix (block B S) G m 20808 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf20784 pass740
  have pf20832 : Prefix (block B S) G m 20832 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf20808 pass741
  have pf20856 : Prefix (block B S) G m 20856 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf20832 pass742
  have pf20880 : Prefix (block B S) G m 20880 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf20856 pass743
  exact pf20880

end ShanDenseSearch.Fano2427FU1.A0
