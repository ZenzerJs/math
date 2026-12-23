import F2427FU1A7C48
import F2427FU1A7C49
import F2427FU1A7C50
import F2427FU1A7C51
import F2427FU1A7C52
import F2427FU1A7C53
import F2427FU1A7Glue5

namespace ShanDenseSearch.Fano2427FU1.A7
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo6845 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 6845 := by
  have pf6480 : Prefix (block B S) G m 6480 := prefixTo6480 coh sub hslots
  have pf6504 : Prefix (block B S) G m 6504 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf6480 pass144
  have pf6528 : Prefix (block B S) G m 6528 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf6504 pass145
  have pf6552 : Prefix (block B S) G m 6552 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf6528 pass146
  have pf6576 : Prefix (block B S) G m 6576 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf6552 pass147
  have pf6600 : Prefix (block B S) G m 6600 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf6576 pass148
  have pf6624 : Prefix (block B S) G m 6624 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf6600 pass149
  have pf6648 : Prefix (block B S) G m 6648 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf6624 pass150
  have pf6672 : Prefix (block B S) G m 6672 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf6648 pass151
  have pf6696 : Prefix (block B S) G m 6696 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf6672 pass152
  have pf6720 : Prefix (block B S) G m 6720 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf6696 pass153
  have pf6744 : Prefix (block B S) G m 6744 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf6720 pass154
  have pf6768 : Prefix (block B S) G m 6768 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf6744 pass155
  have pf6792 : Prefix (block B S) G m 6792 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf6768 pass156
  have pf6816 : Prefix (block B S) G m 6816 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf6792 pass157
  have pf6840 : Prefix (block B S) G m 6840 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf6816 pass158
  have pf6845 : Prefix (block B S) G m 6845 :=
    Fano2424.Fast.extend (len:=5) eok coh sub hslots pf6840 pass159
  exact pf6845

end ShanDenseSearch.Fano2427FU1.A7
