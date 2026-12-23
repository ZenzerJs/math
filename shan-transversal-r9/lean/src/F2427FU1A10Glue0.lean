import F2427FU1A10C0
import F2427FU1A10C1
import F2427FU1A10C2
import F2427FU1A10C3
import F2427FU1A10C4
import F2427FU1A10C5
import F2427FU1A10C6
import F2427FU1A10C7

namespace ShanDenseSearch.Fano2427FU1.A10
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo1152 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 1152 := by
  have pf0 : Prefix (block B S) G m 0 := by intro j hj; omega
  have pf48 : Prefix (block B S) G m 48 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf0 pass0
  have pf96 : Prefix (block B S) G m 96 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf48 pass1
  have pf144 : Prefix (block B S) G m 144 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf96 pass2
  have pf192 : Prefix (block B S) G m 192 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf144 pass3
  have pf240 : Prefix (block B S) G m 240 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf192 pass4
  have pf288 : Prefix (block B S) G m 288 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf240 pass5
  have pf336 : Prefix (block B S) G m 336 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf288 pass6
  have pf384 : Prefix (block B S) G m 384 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf336 pass7
  have pf432 : Prefix (block B S) G m 432 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf384 pass8
  have pf480 : Prefix (block B S) G m 480 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf432 pass9
  have pf528 : Prefix (block B S) G m 528 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf480 pass10
  have pf576 : Prefix (block B S) G m 576 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf528 pass11
  have pf624 : Prefix (block B S) G m 624 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf576 pass12
  have pf672 : Prefix (block B S) G m 672 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf624 pass13
  have pf720 : Prefix (block B S) G m 720 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf672 pass14
  have pf768 : Prefix (block B S) G m 768 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf720 pass15
  have pf816 : Prefix (block B S) G m 816 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf768 pass16
  have pf864 : Prefix (block B S) G m 864 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf816 pass17
  have pf912 : Prefix (block B S) G m 912 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf864 pass18
  have pf960 : Prefix (block B S) G m 960 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf912 pass19
  have pf1008 : Prefix (block B S) G m 1008 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf960 pass20
  have pf1056 : Prefix (block B S) G m 1056 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf1008 pass21
  have pf1104 : Prefix (block B S) G m 1104 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf1056 pass22
  have pf1152 : Prefix (block B S) G m 1152 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf1104 pass23
  exact pf1152

end ShanDenseSearch.Fano2427FU1.A10
