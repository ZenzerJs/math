import F2427FU1A0C360
import F2427FU1A0C361
import F2427FU1A0C362
import F2427FU1A0C363
import F2427FU1A0C364
import F2427FU1A0C365
import F2427FU1A0C366
import F2427FU1A0C367
import F2427FU1A0Glue44

namespace ShanDenseSearch.Fano2427FU1.A0
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo29520 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 29520 := by
  have pf28944 : Prefix (block B S) G m 28944 := prefixTo28944 coh sub hslots
  have pf28968 : Prefix (block B S) G m 28968 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf28944 pass1080
  have pf28992 : Prefix (block B S) G m 28992 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf28968 pass1081
  have pf29016 : Prefix (block B S) G m 29016 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf28992 pass1082
  have pf29040 : Prefix (block B S) G m 29040 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf29016 pass1083
  have pf29064 : Prefix (block B S) G m 29064 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf29040 pass1084
  have pf29088 : Prefix (block B S) G m 29088 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf29064 pass1085
  have pf29112 : Prefix (block B S) G m 29112 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf29088 pass1086
  have pf29136 : Prefix (block B S) G m 29136 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf29112 pass1087
  have pf29160 : Prefix (block B S) G m 29160 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf29136 pass1088
  have pf29184 : Prefix (block B S) G m 29184 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf29160 pass1089
  have pf29208 : Prefix (block B S) G m 29208 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf29184 pass1090
  have pf29232 : Prefix (block B S) G m 29232 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf29208 pass1091
  have pf29256 : Prefix (block B S) G m 29256 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf29232 pass1092
  have pf29280 : Prefix (block B S) G m 29280 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf29256 pass1093
  have pf29304 : Prefix (block B S) G m 29304 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf29280 pass1094
  have pf29328 : Prefix (block B S) G m 29328 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf29304 pass1095
  have pf29352 : Prefix (block B S) G m 29352 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf29328 pass1096
  have pf29376 : Prefix (block B S) G m 29376 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf29352 pass1097
  have pf29400 : Prefix (block B S) G m 29400 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf29376 pass1098
  have pf29424 : Prefix (block B S) G m 29424 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf29400 pass1099
  have pf29448 : Prefix (block B S) G m 29448 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf29424 pass1100
  have pf29472 : Prefix (block B S) G m 29472 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf29448 pass1101
  have pf29496 : Prefix (block B S) G m 29496 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf29472 pass1102
  have pf29520 : Prefix (block B S) G m 29520 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf29496 pass1103
  exact pf29520

end ShanDenseSearch.Fano2427FU1.A0
