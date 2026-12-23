import F2426Q12C440
import F2426Q12C441
import F2426Q12C442
import F2426Q12C443
import F2426Q12C444
import F2426Q12C445
import F2426Q12C446
import F2426Q12C447
import F2426Q12Glue54

namespace ShanDenseSearch.Fano2426Numeric.Q12
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo35280 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 35280 := by
  have pf34704 : Prefix (block B S) G m 34704 := prefixTo34704 coh sub hslots
  have pf34728 : Prefix (block B S) G m 34728 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf34704 pass1320
  have pf34752 : Prefix (block B S) G m 34752 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf34728 pass1321
  have pf34776 : Prefix (block B S) G m 34776 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf34752 pass1322
  have pf34800 : Prefix (block B S) G m 34800 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf34776 pass1323
  have pf34824 : Prefix (block B S) G m 34824 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf34800 pass1324
  have pf34848 : Prefix (block B S) G m 34848 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf34824 pass1325
  have pf34872 : Prefix (block B S) G m 34872 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf34848 pass1326
  have pf34896 : Prefix (block B S) G m 34896 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf34872 pass1327
  have pf34920 : Prefix (block B S) G m 34920 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf34896 pass1328
  have pf34944 : Prefix (block B S) G m 34944 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf34920 pass1329
  have pf34968 : Prefix (block B S) G m 34968 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf34944 pass1330
  have pf34992 : Prefix (block B S) G m 34992 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf34968 pass1331
  have pf35016 : Prefix (block B S) G m 35016 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf34992 pass1332
  have pf35040 : Prefix (block B S) G m 35040 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf35016 pass1333
  have pf35064 : Prefix (block B S) G m 35064 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf35040 pass1334
  have pf35088 : Prefix (block B S) G m 35088 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf35064 pass1335
  have pf35112 : Prefix (block B S) G m 35112 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf35088 pass1336
  have pf35136 : Prefix (block B S) G m 35136 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf35112 pass1337
  have pf35160 : Prefix (block B S) G m 35160 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf35136 pass1338
  have pf35184 : Prefix (block B S) G m 35184 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf35160 pass1339
  have pf35208 : Prefix (block B S) G m 35208 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf35184 pass1340
  have pf35232 : Prefix (block B S) G m 35232 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf35208 pass1341
  have pf35256 : Prefix (block B S) G m 35256 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf35232 pass1342
  have pf35280 : Prefix (block B S) G m 35280 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf35256 pass1343
  exact pf35280

end ShanDenseSearch.Fano2426Numeric.Q12
