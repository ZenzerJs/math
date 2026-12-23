import F2426Q12C384
import F2426Q12C385
import F2426Q12C386
import F2426Q12C387
import F2426Q12C388
import F2426Q12C389
import F2426Q12C390
import F2426Q12C391
import F2426Q12Glue47

namespace ShanDenseSearch.Fano2426Numeric.Q12
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo31248 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 31248 := by
  have pf30672 : Prefix (block B S) G m 30672 := prefixTo30672 coh sub hslots
  have pf30696 : Prefix (block B S) G m 30696 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf30672 pass1152
  have pf30720 : Prefix (block B S) G m 30720 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf30696 pass1153
  have pf30744 : Prefix (block B S) G m 30744 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf30720 pass1154
  have pf30768 : Prefix (block B S) G m 30768 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf30744 pass1155
  have pf30792 : Prefix (block B S) G m 30792 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf30768 pass1156
  have pf30816 : Prefix (block B S) G m 30816 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf30792 pass1157
  have pf30840 : Prefix (block B S) G m 30840 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf30816 pass1158
  have pf30864 : Prefix (block B S) G m 30864 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf30840 pass1159
  have pf30888 : Prefix (block B S) G m 30888 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf30864 pass1160
  have pf30912 : Prefix (block B S) G m 30912 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf30888 pass1161
  have pf30936 : Prefix (block B S) G m 30936 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf30912 pass1162
  have pf30960 : Prefix (block B S) G m 30960 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf30936 pass1163
  have pf30984 : Prefix (block B S) G m 30984 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf30960 pass1164
  have pf31008 : Prefix (block B S) G m 31008 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf30984 pass1165
  have pf31032 : Prefix (block B S) G m 31032 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf31008 pass1166
  have pf31056 : Prefix (block B S) G m 31056 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf31032 pass1167
  have pf31080 : Prefix (block B S) G m 31080 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf31056 pass1168
  have pf31104 : Prefix (block B S) G m 31104 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf31080 pass1169
  have pf31128 : Prefix (block B S) G m 31128 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf31104 pass1170
  have pf31152 : Prefix (block B S) G m 31152 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf31128 pass1171
  have pf31176 : Prefix (block B S) G m 31176 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf31152 pass1172
  have pf31200 : Prefix (block B S) G m 31200 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf31176 pass1173
  have pf31224 : Prefix (block B S) G m 31224 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf31200 pass1174
  have pf31248 : Prefix (block B S) G m 31248 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf31224 pass1175
  exact pf31248

end ShanDenseSearch.Fano2426Numeric.Q12
