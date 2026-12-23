import F2427FU1A0C216
import F2427FU1A0C217
import F2427FU1A0C218
import F2427FU1A0C219
import F2427FU1A0C220
import F2427FU1A0C221
import F2427FU1A0C222
import F2427FU1A0C223
import F2427FU1A0Glue26

namespace ShanDenseSearch.Fano2427FU1.A0
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo19152 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 19152 := by
  have pf18576 : Prefix (block B S) G m 18576 := prefixTo18576 coh sub hslots
  have pf18600 : Prefix (block B S) G m 18600 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf18576 pass648
  have pf18624 : Prefix (block B S) G m 18624 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf18600 pass649
  have pf18648 : Prefix (block B S) G m 18648 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf18624 pass650
  have pf18672 : Prefix (block B S) G m 18672 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf18648 pass651
  have pf18696 : Prefix (block B S) G m 18696 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf18672 pass652
  have pf18720 : Prefix (block B S) G m 18720 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf18696 pass653
  have pf18744 : Prefix (block B S) G m 18744 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf18720 pass654
  have pf18768 : Prefix (block B S) G m 18768 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf18744 pass655
  have pf18792 : Prefix (block B S) G m 18792 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf18768 pass656
  have pf18816 : Prefix (block B S) G m 18816 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf18792 pass657
  have pf18840 : Prefix (block B S) G m 18840 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf18816 pass658
  have pf18864 : Prefix (block B S) G m 18864 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf18840 pass659
  have pf18888 : Prefix (block B S) G m 18888 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf18864 pass660
  have pf18912 : Prefix (block B S) G m 18912 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf18888 pass661
  have pf18936 : Prefix (block B S) G m 18936 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf18912 pass662
  have pf18960 : Prefix (block B S) G m 18960 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf18936 pass663
  have pf18984 : Prefix (block B S) G m 18984 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf18960 pass664
  have pf19008 : Prefix (block B S) G m 19008 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf18984 pass665
  have pf19032 : Prefix (block B S) G m 19032 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf19008 pass666
  have pf19056 : Prefix (block B S) G m 19056 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf19032 pass667
  have pf19080 : Prefix (block B S) G m 19080 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf19056 pass668
  have pf19104 : Prefix (block B S) G m 19104 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf19080 pass669
  have pf19128 : Prefix (block B S) G m 19128 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf19104 pass670
  have pf19152 : Prefix (block B S) G m 19152 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf19128 pass671
  exact pf19152

end ShanDenseSearch.Fano2427FU1.A0
