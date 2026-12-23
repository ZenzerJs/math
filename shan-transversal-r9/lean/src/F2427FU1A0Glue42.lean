import F2427FU1A0C336
import F2427FU1A0C337
import F2427FU1A0C338
import F2427FU1A0C339
import F2427FU1A0C340
import F2427FU1A0C341
import F2427FU1A0C342
import F2427FU1A0C343
import F2427FU1A0Glue41

namespace ShanDenseSearch.Fano2427FU1.A0
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo27792 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 27792 := by
  have pf27216 : Prefix (block B S) G m 27216 := prefixTo27216 coh sub hslots
  have pf27240 : Prefix (block B S) G m 27240 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf27216 pass1008
  have pf27264 : Prefix (block B S) G m 27264 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf27240 pass1009
  have pf27288 : Prefix (block B S) G m 27288 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf27264 pass1010
  have pf27312 : Prefix (block B S) G m 27312 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf27288 pass1011
  have pf27336 : Prefix (block B S) G m 27336 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf27312 pass1012
  have pf27360 : Prefix (block B S) G m 27360 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf27336 pass1013
  have pf27384 : Prefix (block B S) G m 27384 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf27360 pass1014
  have pf27408 : Prefix (block B S) G m 27408 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf27384 pass1015
  have pf27432 : Prefix (block B S) G m 27432 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf27408 pass1016
  have pf27456 : Prefix (block B S) G m 27456 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf27432 pass1017
  have pf27480 : Prefix (block B S) G m 27480 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf27456 pass1018
  have pf27504 : Prefix (block B S) G m 27504 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf27480 pass1019
  have pf27528 : Prefix (block B S) G m 27528 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf27504 pass1020
  have pf27552 : Prefix (block B S) G m 27552 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf27528 pass1021
  have pf27576 : Prefix (block B S) G m 27576 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf27552 pass1022
  have pf27600 : Prefix (block B S) G m 27600 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf27576 pass1023
  have pf27624 : Prefix (block B S) G m 27624 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf27600 pass1024
  have pf27648 : Prefix (block B S) G m 27648 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf27624 pass1025
  have pf27672 : Prefix (block B S) G m 27672 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf27648 pass1026
  have pf27696 : Prefix (block B S) G m 27696 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf27672 pass1027
  have pf27720 : Prefix (block B S) G m 27720 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf27696 pass1028
  have pf27744 : Prefix (block B S) G m 27744 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf27720 pass1029
  have pf27768 : Prefix (block B S) G m 27768 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf27744 pass1030
  have pf27792 : Prefix (block B S) G m 27792 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf27768 pass1031
  exact pf27792

end ShanDenseSearch.Fano2427FU1.A0
