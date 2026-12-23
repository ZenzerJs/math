import F2426Q12C392
import F2426Q12C393
import F2426Q12C394
import F2426Q12C395
import F2426Q12C396
import F2426Q12C397
import F2426Q12C398
import F2426Q12C399
import F2426Q12Glue48

namespace ShanDenseSearch.Fano2426Numeric.Q12
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo31824 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 31824 := by
  have pf31248 : Prefix (block B S) G m 31248 := prefixTo31248 coh sub hslots
  have pf31272 : Prefix (block B S) G m 31272 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf31248 pass1176
  have pf31296 : Prefix (block B S) G m 31296 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf31272 pass1177
  have pf31320 : Prefix (block B S) G m 31320 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf31296 pass1178
  have pf31344 : Prefix (block B S) G m 31344 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf31320 pass1179
  have pf31368 : Prefix (block B S) G m 31368 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf31344 pass1180
  have pf31392 : Prefix (block B S) G m 31392 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf31368 pass1181
  have pf31416 : Prefix (block B S) G m 31416 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf31392 pass1182
  have pf31440 : Prefix (block B S) G m 31440 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf31416 pass1183
  have pf31464 : Prefix (block B S) G m 31464 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf31440 pass1184
  have pf31488 : Prefix (block B S) G m 31488 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf31464 pass1185
  have pf31512 : Prefix (block B S) G m 31512 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf31488 pass1186
  have pf31536 : Prefix (block B S) G m 31536 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf31512 pass1187
  have pf31560 : Prefix (block B S) G m 31560 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf31536 pass1188
  have pf31584 : Prefix (block B S) G m 31584 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf31560 pass1189
  have pf31608 : Prefix (block B S) G m 31608 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf31584 pass1190
  have pf31632 : Prefix (block B S) G m 31632 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf31608 pass1191
  have pf31656 : Prefix (block B S) G m 31656 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf31632 pass1192
  have pf31680 : Prefix (block B S) G m 31680 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf31656 pass1193
  have pf31704 : Prefix (block B S) G m 31704 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf31680 pass1194
  have pf31728 : Prefix (block B S) G m 31728 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf31704 pass1195
  have pf31752 : Prefix (block B S) G m 31752 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf31728 pass1196
  have pf31776 : Prefix (block B S) G m 31776 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf31752 pass1197
  have pf31800 : Prefix (block B S) G m 31800 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf31776 pass1198
  have pf31824 : Prefix (block B S) G m 31824 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf31800 pass1199
  exact pf31824

end ShanDenseSearch.Fano2426Numeric.Q12
