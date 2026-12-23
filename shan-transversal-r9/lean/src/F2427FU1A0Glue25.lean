import F2427FU1A0C200
import F2427FU1A0C201
import F2427FU1A0C202
import F2427FU1A0C203
import F2427FU1A0C204
import F2427FU1A0C205
import F2427FU1A0C206
import F2427FU1A0C207
import F2427FU1A0Glue24

namespace ShanDenseSearch.Fano2427FU1.A0
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG Fano2424.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem prefixTo18000 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) :
    Prefix (block B S) G m 18000 := by
  have pf17424 : Prefix (block B S) G m 17424 := prefixTo17424 coh sub hslots
  have pf17448 : Prefix (block B S) G m 17448 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf17424 pass600
  have pf17472 : Prefix (block B S) G m 17472 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf17448 pass601
  have pf17496 : Prefix (block B S) G m 17496 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf17472 pass602
  have pf17520 : Prefix (block B S) G m 17520 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf17496 pass603
  have pf17544 : Prefix (block B S) G m 17544 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf17520 pass604
  have pf17568 : Prefix (block B S) G m 17568 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf17544 pass605
  have pf17592 : Prefix (block B S) G m 17592 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf17568 pass606
  have pf17616 : Prefix (block B S) G m 17616 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf17592 pass607
  have pf17640 : Prefix (block B S) G m 17640 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf17616 pass608
  have pf17664 : Prefix (block B S) G m 17664 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf17640 pass609
  have pf17688 : Prefix (block B S) G m 17688 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf17664 pass610
  have pf17712 : Prefix (block B S) G m 17712 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf17688 pass611
  have pf17736 : Prefix (block B S) G m 17736 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf17712 pass612
  have pf17760 : Prefix (block B S) G m 17760 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf17736 pass613
  have pf17784 : Prefix (block B S) G m 17784 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf17760 pass614
  have pf17808 : Prefix (block B S) G m 17808 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf17784 pass615
  have pf17832 : Prefix (block B S) G m 17832 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf17808 pass616
  have pf17856 : Prefix (block B S) G m 17856 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf17832 pass617
  have pf17880 : Prefix (block B S) G m 17880 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf17856 pass618
  have pf17904 : Prefix (block B S) G m 17904 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf17880 pass619
  have pf17928 : Prefix (block B S) G m 17928 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf17904 pass620
  have pf17952 : Prefix (block B S) G m 17952 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf17928 pass621
  have pf17976 : Prefix (block B S) G m 17976 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf17952 pass622
  have pf18000 : Prefix (block B S) G m 18000 :=
    Fano2424.Fast.extend (len:=24) eok coh sub hslots pf17976 pass623
  exact pf18000

end ShanDenseSearch.Fano2427FU1.A0
