import F2427FU1A0C304
import F2427FU1A0C305
import F2427FU1A0C306
import F2427FU1A0C307
import F2427FU1A0C308
import F2427FU1A0C309
import F2427FU1A0C310
import F2427FU1A0C311
import F2427FU1A0Glue37

namespace ShanDenseSearch.Fano2427FU1.A0
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo25488 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 25488 := by
  have pf24912 : Prefix (block B S) G m 24912 := prefixTo24912 coh sub hslots
  have pf24936 : Prefix (block B S) G m 24936 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf24912 pass912
  have pf24960 : Prefix (block B S) G m 24960 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf24936 pass913
  have pf24984 : Prefix (block B S) G m 24984 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf24960 pass914
  have pf25008 : Prefix (block B S) G m 25008 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf24984 pass915
  have pf25032 : Prefix (block B S) G m 25032 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf25008 pass916
  have pf25056 : Prefix (block B S) G m 25056 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf25032 pass917
  have pf25080 : Prefix (block B S) G m 25080 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf25056 pass918
  have pf25104 : Prefix (block B S) G m 25104 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf25080 pass919
  have pf25128 : Prefix (block B S) G m 25128 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf25104 pass920
  have pf25152 : Prefix (block B S) G m 25152 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf25128 pass921
  have pf25176 : Prefix (block B S) G m 25176 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf25152 pass922
  have pf25200 : Prefix (block B S) G m 25200 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf25176 pass923
  have pf25224 : Prefix (block B S) G m 25224 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf25200 pass924
  have pf25248 : Prefix (block B S) G m 25248 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf25224 pass925
  have pf25272 : Prefix (block B S) G m 25272 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf25248 pass926
  have pf25296 : Prefix (block B S) G m 25296 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf25272 pass927
  have pf25320 : Prefix (block B S) G m 25320 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf25296 pass928
  have pf25344 : Prefix (block B S) G m 25344 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf25320 pass929
  have pf25368 : Prefix (block B S) G m 25368 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf25344 pass930
  have pf25392 : Prefix (block B S) G m 25392 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf25368 pass931
  have pf25416 : Prefix (block B S) G m 25416 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf25392 pass932
  have pf25440 : Prefix (block B S) G m 25440 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf25416 pass933
  have pf25464 : Prefix (block B S) G m 25464 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf25440 pass934
  have pf25488 : Prefix (block B S) G m 25488 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf25464 pass935
  exact pf25488

end ShanDenseSearch.Fano2427FU1.A0
