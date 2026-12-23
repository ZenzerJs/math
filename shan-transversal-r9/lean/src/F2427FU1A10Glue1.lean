import F2427FU1A10C8
import F2427FU1A10C9
import F2427FU1A10C10
import F2427FU1A10C11
import F2427FU1A10C12
import F2427FU1A10C13
import F2427FU1A10C14
import F2427FU1A10C15
import F2427FU1A10Glue0

namespace ShanDenseSearch.Fano2427FU1.A10
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo2304 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 2304 := by
  have pf1152 : Prefix (block B S) G m 1152 := prefixTo1152 coh sub hslots
  have pf1200 : Prefix (block B S) G m 1200 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf1152 pass24
  have pf1248 : Prefix (block B S) G m 1248 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf1200 pass25
  have pf1296 : Prefix (block B S) G m 1296 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf1248 pass26
  have pf1344 : Prefix (block B S) G m 1344 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf1296 pass27
  have pf1392 : Prefix (block B S) G m 1392 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf1344 pass28
  have pf1440 : Prefix (block B S) G m 1440 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf1392 pass29
  have pf1488 : Prefix (block B S) G m 1488 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf1440 pass30
  have pf1536 : Prefix (block B S) G m 1536 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf1488 pass31
  have pf1584 : Prefix (block B S) G m 1584 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf1536 pass32
  have pf1632 : Prefix (block B S) G m 1632 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf1584 pass33
  have pf1680 : Prefix (block B S) G m 1680 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf1632 pass34
  have pf1728 : Prefix (block B S) G m 1728 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf1680 pass35
  have pf1776 : Prefix (block B S) G m 1776 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf1728 pass36
  have pf1824 : Prefix (block B S) G m 1824 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf1776 pass37
  have pf1872 : Prefix (block B S) G m 1872 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf1824 pass38
  have pf1920 : Prefix (block B S) G m 1920 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf1872 pass39
  have pf1968 : Prefix (block B S) G m 1968 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf1920 pass40
  have pf2016 : Prefix (block B S) G m 2016 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf1968 pass41
  have pf2064 : Prefix (block B S) G m 2064 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf2016 pass42
  have pf2112 : Prefix (block B S) G m 2112 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf2064 pass43
  have pf2160 : Prefix (block B S) G m 2160 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf2112 pass44
  have pf2208 : Prefix (block B S) G m 2208 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf2160 pass45
  have pf2256 : Prefix (block B S) G m 2256 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf2208 pass46
  have pf2304 : Prefix (block B S) G m 2304 :=
    Fano2424.Fast.extend (len:=48) eok coh sub hslots pf2256 pass47
  exact pf2304

end ShanDenseSearch.Fano2427FU1.A10
