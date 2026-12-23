import F2427FU1A6C64
import F2427FU1A6C65
import F2427FU1A6C66
import F2427FU1A6C67
import F2427FU1A6C68
import F2427FU1A6C69
import F2427FU1A6C70
import F2427FU1A6C71
import F2427FU1A6Glue7

namespace ShanDenseSearch.Fano2427FU1.A6
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo8208 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 8208 := by
  have pf7632 : Prefix (block B S) G m 7632 := prefixTo7632 coh sub hslots
  have pf7656 : Prefix (block B S) G m 7656 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf7632 pass192
  have pf7680 : Prefix (block B S) G m 7680 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf7656 pass193
  have pf7704 : Prefix (block B S) G m 7704 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf7680 pass194
  have pf7728 : Prefix (block B S) G m 7728 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf7704 pass195
  have pf7752 : Prefix (block B S) G m 7752 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf7728 pass196
  have pf7776 : Prefix (block B S) G m 7776 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf7752 pass197
  have pf7800 : Prefix (block B S) G m 7800 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf7776 pass198
  have pf7824 : Prefix (block B S) G m 7824 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf7800 pass199
  have pf7848 : Prefix (block B S) G m 7848 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf7824 pass200
  have pf7872 : Prefix (block B S) G m 7872 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf7848 pass201
  have pf7896 : Prefix (block B S) G m 7896 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf7872 pass202
  have pf7920 : Prefix (block B S) G m 7920 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf7896 pass203
  have pf7944 : Prefix (block B S) G m 7944 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf7920 pass204
  have pf7968 : Prefix (block B S) G m 7968 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf7944 pass205
  have pf7992 : Prefix (block B S) G m 7992 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf7968 pass206
  have pf8016 : Prefix (block B S) G m 8016 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf7992 pass207
  have pf8040 : Prefix (block B S) G m 8040 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf8016 pass208
  have pf8064 : Prefix (block B S) G m 8064 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf8040 pass209
  have pf8088 : Prefix (block B S) G m 8088 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf8064 pass210
  have pf8112 : Prefix (block B S) G m 8112 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf8088 pass211
  have pf8136 : Prefix (block B S) G m 8136 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf8112 pass212
  have pf8160 : Prefix (block B S) G m 8160 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf8136 pass213
  have pf8184 : Prefix (block B S) G m 8184 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf8160 pass214
  have pf8208 : Prefix (block B S) G m 8208 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf8184 pass215
  exact pf8208

end ShanDenseSearch.Fano2427FU1.A6
