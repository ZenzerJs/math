import F2426Q12C376
import F2426Q12C377
import F2426Q12C378
import F2426Q12C379
import F2426Q12C380
import F2426Q12C381
import F2426Q12C382
import F2426Q12C383
import F2426Q12Glue46

namespace ShanDenseSearch.Fano2426Numeric.Q12
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo30672 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 30672 := by
  have pf30096 : Prefix (block B S) G m 30096 := prefixTo30096 coh sub hslots
  have pf30120 : Prefix (block B S) G m 30120 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf30096 pass1128
  have pf30144 : Prefix (block B S) G m 30144 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf30120 pass1129
  have pf30168 : Prefix (block B S) G m 30168 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf30144 pass1130
  have pf30192 : Prefix (block B S) G m 30192 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf30168 pass1131
  have pf30216 : Prefix (block B S) G m 30216 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf30192 pass1132
  have pf30240 : Prefix (block B S) G m 30240 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf30216 pass1133
  have pf30264 : Prefix (block B S) G m 30264 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf30240 pass1134
  have pf30288 : Prefix (block B S) G m 30288 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf30264 pass1135
  have pf30312 : Prefix (block B S) G m 30312 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf30288 pass1136
  have pf30336 : Prefix (block B S) G m 30336 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf30312 pass1137
  have pf30360 : Prefix (block B S) G m 30360 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf30336 pass1138
  have pf30384 : Prefix (block B S) G m 30384 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf30360 pass1139
  have pf30408 : Prefix (block B S) G m 30408 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf30384 pass1140
  have pf30432 : Prefix (block B S) G m 30432 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf30408 pass1141
  have pf30456 : Prefix (block B S) G m 30456 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf30432 pass1142
  have pf30480 : Prefix (block B S) G m 30480 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf30456 pass1143
  have pf30504 : Prefix (block B S) G m 30504 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf30480 pass1144
  have pf30528 : Prefix (block B S) G m 30528 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf30504 pass1145
  have pf30552 : Prefix (block B S) G m 30552 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf30528 pass1146
  have pf30576 : Prefix (block B S) G m 30576 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf30552 pass1147
  have pf30600 : Prefix (block B S) G m 30600 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf30576 pass1148
  have pf30624 : Prefix (block B S) G m 30624 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf30600 pass1149
  have pf30648 : Prefix (block B S) G m 30648 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf30624 pass1150
  have pf30672 : Prefix (block B S) G m 30672 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf30648 pass1151
  exact pf30672

end ShanDenseSearch.Fano2426Numeric.Q12
