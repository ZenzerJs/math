import F2427FU1A10C40
import F2427FU1A10C41
import F2427FU1A10C42
import F2427FU1A10C43
import F2427FU1A10C44
import F2427FU1A10C45
import F2427FU1A10C46
import F2427FU1A10C47
import F2427FU1A10Glue4

namespace ShanDenseSearch.Fano2427FU1.A10
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo6480 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 6480 := by
  have pf5760 : Prefix (block B S) G m 5760 := prefixTo5760 coh sub hslots
  have pf5808 : Prefix (block B S) G m 5808 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf5760 pass120
  have pf5856 : Prefix (block B S) G m 5856 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf5808 pass121
  have pf5904 : Prefix (block B S) G m 5904 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf5856 pass122
  have pf5952 : Prefix (block B S) G m 5952 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf5904 pass123
  have pf6000 : Prefix (block B S) G m 6000 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf5952 pass124
  have pf6048 : Prefix (block B S) G m 6048 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf6000 pass125
  have pf6072 : Prefix (block B S) G m 6072 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf6048 pass126
  have pf6096 : Prefix (block B S) G m 6096 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf6072 pass127
  have pf6120 : Prefix (block B S) G m 6120 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf6096 pass128
  have pf6144 : Prefix (block B S) G m 6144 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf6120 pass129
  have pf6168 : Prefix (block B S) G m 6168 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf6144 pass130
  have pf6192 : Prefix (block B S) G m 6192 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf6168 pass131
  have pf6216 : Prefix (block B S) G m 6216 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf6192 pass132
  have pf6240 : Prefix (block B S) G m 6240 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf6216 pass133
  have pf6264 : Prefix (block B S) G m 6264 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf6240 pass134
  have pf6288 : Prefix (block B S) G m 6288 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf6264 pass135
  have pf6312 : Prefix (block B S) G m 6312 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf6288 pass136
  have pf6336 : Prefix (block B S) G m 6336 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf6312 pass137
  have pf6360 : Prefix (block B S) G m 6360 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf6336 pass138
  have pf6384 : Prefix (block B S) G m 6384 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf6360 pass139
  have pf6408 : Prefix (block B S) G m 6408 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf6384 pass140
  have pf6432 : Prefix (block B S) G m 6432 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf6408 pass141
  have pf6456 : Prefix (block B S) G m 6456 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf6432 pass142
  have pf6480 : Prefix (block B S) G m 6480 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf6456 pass143
  exact pf6480

end ShanDenseSearch.Fano2427FU1.A10
