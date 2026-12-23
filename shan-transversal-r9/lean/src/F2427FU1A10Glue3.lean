import F2427FU1A10C24
import F2427FU1A10C25
import F2427FU1A10C26
import F2427FU1A10C27
import F2427FU1A10C28
import F2427FU1A10C29
import F2427FU1A10C30
import F2427FU1A10C31
import F2427FU1A10Glue2

namespace ShanDenseSearch.Fano2427FU1.A10
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo4608 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 4608 := by
  have pf3456 : Prefix (block B S) G m 3456 := prefixTo3456 coh sub hslots
  have pf3504 : Prefix (block B S) G m 3504 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf3456 pass72
  have pf3552 : Prefix (block B S) G m 3552 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf3504 pass73
  have pf3600 : Prefix (block B S) G m 3600 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf3552 pass74
  have pf3648 : Prefix (block B S) G m 3648 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf3600 pass75
  have pf3696 : Prefix (block B S) G m 3696 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf3648 pass76
  have pf3744 : Prefix (block B S) G m 3744 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf3696 pass77
  have pf3792 : Prefix (block B S) G m 3792 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf3744 pass78
  have pf3840 : Prefix (block B S) G m 3840 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf3792 pass79
  have pf3888 : Prefix (block B S) G m 3888 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf3840 pass80
  have pf3936 : Prefix (block B S) G m 3936 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf3888 pass81
  have pf3984 : Prefix (block B S) G m 3984 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf3936 pass82
  have pf4032 : Prefix (block B S) G m 4032 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf3984 pass83
  have pf4080 : Prefix (block B S) G m 4080 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf4032 pass84
  have pf4128 : Prefix (block B S) G m 4128 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf4080 pass85
  have pf4176 : Prefix (block B S) G m 4176 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf4128 pass86
  have pf4224 : Prefix (block B S) G m 4224 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf4176 pass87
  have pf4272 : Prefix (block B S) G m 4272 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf4224 pass88
  have pf4320 : Prefix (block B S) G m 4320 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf4272 pass89
  have pf4368 : Prefix (block B S) G m 4368 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf4320 pass90
  have pf4416 : Prefix (block B S) G m 4416 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf4368 pass91
  have pf4464 : Prefix (block B S) G m 4464 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf4416 pass92
  have pf4512 : Prefix (block B S) G m 4512 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf4464 pass93
  have pf4560 : Prefix (block B S) G m 4560 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf4512 pass94
  have pf4608 : Prefix (block B S) G m 4608 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf4560 pass95
  exact pf4608

end ShanDenseSearch.Fano2427FU1.A10
