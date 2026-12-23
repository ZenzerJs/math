import F2427FU1A0C344
import F2427FU1A0C345
import F2427FU1A0C346
import F2427FU1A0C347
import F2427FU1A0C348
import F2427FU1A0C349
import F2427FU1A0C350
import F2427FU1A0C351
import F2427FU1A0Glue42

namespace ShanDenseSearch.Fano2427FU1.A0
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo28368 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 28368 := by
  have pf27792 : Prefix (block B S) G m 27792 := prefixTo27792 coh sub hslots
  have pf27816 : Prefix (block B S) G m 27816 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf27792 pass1032
  have pf27840 : Prefix (block B S) G m 27840 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf27816 pass1033
  have pf27864 : Prefix (block B S) G m 27864 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf27840 pass1034
  have pf27888 : Prefix (block B S) G m 27888 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf27864 pass1035
  have pf27912 : Prefix (block B S) G m 27912 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf27888 pass1036
  have pf27936 : Prefix (block B S) G m 27936 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf27912 pass1037
  have pf27960 : Prefix (block B S) G m 27960 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf27936 pass1038
  have pf27984 : Prefix (block B S) G m 27984 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf27960 pass1039
  have pf28008 : Prefix (block B S) G m 28008 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf27984 pass1040
  have pf28032 : Prefix (block B S) G m 28032 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf28008 pass1041
  have pf28056 : Prefix (block B S) G m 28056 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf28032 pass1042
  have pf28080 : Prefix (block B S) G m 28080 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf28056 pass1043
  have pf28104 : Prefix (block B S) G m 28104 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf28080 pass1044
  have pf28128 : Prefix (block B S) G m 28128 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf28104 pass1045
  have pf28152 : Prefix (block B S) G m 28152 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf28128 pass1046
  have pf28176 : Prefix (block B S) G m 28176 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf28152 pass1047
  have pf28200 : Prefix (block B S) G m 28200 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf28176 pass1048
  have pf28224 : Prefix (block B S) G m 28224 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf28200 pass1049
  have pf28248 : Prefix (block B S) G m 28248 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf28224 pass1050
  have pf28272 : Prefix (block B S) G m 28272 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf28248 pass1051
  have pf28296 : Prefix (block B S) G m 28296 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf28272 pass1052
  have pf28320 : Prefix (block B S) G m 28320 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf28296 pass1053
  have pf28344 : Prefix (block B S) G m 28344 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf28320 pass1054
  have pf28368 : Prefix (block B S) G m 28368 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf28344 pass1055
  exact pf28368

end ShanDenseSearch.Fano2427FU1.A0
