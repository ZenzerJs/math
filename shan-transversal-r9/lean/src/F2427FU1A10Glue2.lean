import F2427FU1A10C16
import F2427FU1A10C17
import F2427FU1A10C18
import F2427FU1A10C19
import F2427FU1A10C20
import F2427FU1A10C21
import F2427FU1A10C22
import F2427FU1A10C23
import F2427FU1A10Glue1

namespace ShanDenseSearch.Fano2427FU1.A10
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo3456 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 3456 := by
  have pf2304 : Prefix (block B S) G m 2304 := prefixTo2304 coh sub hslots
  have pf2352 : Prefix (block B S) G m 2352 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf2304 pass48
  have pf2400 : Prefix (block B S) G m 2400 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf2352 pass49
  have pf2448 : Prefix (block B S) G m 2448 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf2400 pass50
  have pf2496 : Prefix (block B S) G m 2496 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf2448 pass51
  have pf2544 : Prefix (block B S) G m 2544 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf2496 pass52
  have pf2592 : Prefix (block B S) G m 2592 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf2544 pass53
  have pf2640 : Prefix (block B S) G m 2640 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf2592 pass54
  have pf2688 : Prefix (block B S) G m 2688 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf2640 pass55
  have pf2736 : Prefix (block B S) G m 2736 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf2688 pass56
  have pf2784 : Prefix (block B S) G m 2784 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf2736 pass57
  have pf2832 : Prefix (block B S) G m 2832 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf2784 pass58
  have pf2880 : Prefix (block B S) G m 2880 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf2832 pass59
  have pf2928 : Prefix (block B S) G m 2928 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf2880 pass60
  have pf2976 : Prefix (block B S) G m 2976 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf2928 pass61
  have pf3024 : Prefix (block B S) G m 3024 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf2976 pass62
  have pf3072 : Prefix (block B S) G m 3072 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf3024 pass63
  have pf3120 : Prefix (block B S) G m 3120 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf3072 pass64
  have pf3168 : Prefix (block B S) G m 3168 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf3120 pass65
  have pf3216 : Prefix (block B S) G m 3216 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf3168 pass66
  have pf3264 : Prefix (block B S) G m 3264 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf3216 pass67
  have pf3312 : Prefix (block B S) G m 3312 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf3264 pass68
  have pf3360 : Prefix (block B S) G m 3360 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf3312 pass69
  have pf3408 : Prefix (block B S) G m 3408 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf3360 pass70
  have pf3456 : Prefix (block B S) G m 3456 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf3408 pass71
  exact pf3456

end ShanDenseSearch.Fano2427FU1.A10
