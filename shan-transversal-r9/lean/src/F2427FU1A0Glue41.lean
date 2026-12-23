import F2427FU1A0C328
import F2427FU1A0C329
import F2427FU1A0C330
import F2427FU1A0C331
import F2427FU1A0C332
import F2427FU1A0C333
import F2427FU1A0C334
import F2427FU1A0C335
import F2427FU1A0Glue40

namespace ShanDenseSearch.Fano2427FU1.A0
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo27216 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 27216 := by
  have pf26640 : Prefix (block B S) G m 26640 := prefixTo26640 coh sub hslots
  have pf26664 : Prefix (block B S) G m 26664 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf26640 pass984
  have pf26688 : Prefix (block B S) G m 26688 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf26664 pass985
  have pf26712 : Prefix (block B S) G m 26712 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf26688 pass986
  have pf26736 : Prefix (block B S) G m 26736 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf26712 pass987
  have pf26760 : Prefix (block B S) G m 26760 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf26736 pass988
  have pf26784 : Prefix (block B S) G m 26784 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf26760 pass989
  have pf26808 : Prefix (block B S) G m 26808 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf26784 pass990
  have pf26832 : Prefix (block B S) G m 26832 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf26808 pass991
  have pf26856 : Prefix (block B S) G m 26856 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf26832 pass992
  have pf26880 : Prefix (block B S) G m 26880 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf26856 pass993
  have pf26904 : Prefix (block B S) G m 26904 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf26880 pass994
  have pf26928 : Prefix (block B S) G m 26928 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf26904 pass995
  have pf26952 : Prefix (block B S) G m 26952 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf26928 pass996
  have pf26976 : Prefix (block B S) G m 26976 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf26952 pass997
  have pf27000 : Prefix (block B S) G m 27000 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf26976 pass998
  have pf27024 : Prefix (block B S) G m 27024 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf27000 pass999
  have pf27048 : Prefix (block B S) G m 27048 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf27024 pass1000
  have pf27072 : Prefix (block B S) G m 27072 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf27048 pass1001
  have pf27096 : Prefix (block B S) G m 27096 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf27072 pass1002
  have pf27120 : Prefix (block B S) G m 27120 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf27096 pass1003
  have pf27144 : Prefix (block B S) G m 27144 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf27120 pass1004
  have pf27168 : Prefix (block B S) G m 27168 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf27144 pass1005
  have pf27192 : Prefix (block B S) G m 27192 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf27168 pass1006
  have pf27216 : Prefix (block B S) G m 27216 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf27192 pass1007
  exact pf27216

end ShanDenseSearch.Fano2427FU1.A0
