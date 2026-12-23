import Fano2427FU0Complete
import Fano2427FU1Complete
import Fano2427Weak2CompletePilot
import Fano2427RestrictedJoin

namespace ShanDenseSearch.Fano2427Replay22
open ShanDenseSemantics Fano12 Fano13 Fano2427Design

theorem fano2427_excluded {H E : List Mask} (h : FanoSemanticRow 24 2 7 H E) : False :=
  of_remaining_groups (fun S hs _ => Fano2427Weak0.all_AU S hs)
    Fano2427FU1.group1_all_AU Fano2427Weak2.group2_all_AU_except_bad h

#check @fano2427_excluded
#print axioms fano2427_excluded
end ShanDenseSearch.Fano2427Replay22
