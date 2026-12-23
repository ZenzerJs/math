import F2427FU1A0C352
import F2427FU1A0C353
import F2427FU1A0C354
import F2427FU1A0C355
import F2427FU1A0C356
import F2427FU1A0C357
import F2427FU1A0C358
import F2427FU1A0C359
import F2427FU1A0Glue43

namespace ShanDenseSearch.Fano2427FU1.A0
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo28944 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 28944 := by
  have pf28368 : Prefix (block B S) G m 28368 := prefixTo28368 coh sub hslots
  have pf28392 : Prefix (block B S) G m 28392 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf28368 pass1056
  have pf28416 : Prefix (block B S) G m 28416 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf28392 pass1057
  have pf28440 : Prefix (block B S) G m 28440 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf28416 pass1058
  have pf28464 : Prefix (block B S) G m 28464 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf28440 pass1059
  have pf28488 : Prefix (block B S) G m 28488 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf28464 pass1060
  have pf28512 : Prefix (block B S) G m 28512 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf28488 pass1061
  have pf28536 : Prefix (block B S) G m 28536 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf28512 pass1062
  have pf28560 : Prefix (block B S) G m 28560 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf28536 pass1063
  have pf28584 : Prefix (block B S) G m 28584 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf28560 pass1064
  have pf28608 : Prefix (block B S) G m 28608 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf28584 pass1065
  have pf28632 : Prefix (block B S) G m 28632 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf28608 pass1066
  have pf28656 : Prefix (block B S) G m 28656 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf28632 pass1067
  have pf28680 : Prefix (block B S) G m 28680 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf28656 pass1068
  have pf28704 : Prefix (block B S) G m 28704 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf28680 pass1069
  have pf28728 : Prefix (block B S) G m 28728 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf28704 pass1070
  have pf28752 : Prefix (block B S) G m 28752 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf28728 pass1071
  have pf28776 : Prefix (block B S) G m 28776 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf28752 pass1072
  have pf28800 : Prefix (block B S) G m 28800 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf28776 pass1073
  have pf28824 : Prefix (block B S) G m 28824 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf28800 pass1074
  have pf28848 : Prefix (block B S) G m 28848 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf28824 pass1075
  have pf28872 : Prefix (block B S) G m 28872 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf28848 pass1076
  have pf28896 : Prefix (block B S) G m 28896 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf28872 pass1077
  have pf28920 : Prefix (block B S) G m 28920 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf28896 pass1078
  have pf28944 : Prefix (block B S) G m 28944 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf28920 pass1079
  exact pf28944

end ShanDenseSearch.Fano2427FU1.A0
