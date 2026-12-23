import PaschU3PickedOwners
import PaschU3Prefix
import PairCut
import GroupCut
import Paschr73_011
import Paschr73_014
import Paschr73_044
import Paschw000
import Paschw001
import Paschx73_004
import Paschx73_013
import Paschx73_045
import Paschx73_003

namespace ShanDenseSemantics.PaschU3D73Join
open ShanDenseSearch PaschU3Norm

def d73Owners : List (Nat × Nat × Nat) :=
  [(0,0,0),(0,0,1),(0,0,3),(0,0,4),(0,1,1),(0,1,3),
   (0,1,4),(0,4,4),(0,4,5),(1,1,1),(1,1,2),(1,1,4)]

theorem d73_canonical_excluded {H E : List Mask} (h : BBPhysical 24 3 3 14 H [73] E)
    {o : Nat × Nat × Nat} (ho : o ∈ d73Owners) (hm : threeMasks o.1 o.2.1 o.2.2 ⊆ H) :
    False := by
  simp only [d73Owners,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact PaschSplitCut.excludew000 h (hm (by decide)) (hm (by decide)) (hm (by decide))
  · exact PaschSplitCut.excludew001 h (hm (by decide)) (hm (by decide)) (hm (by decide))
  · exact PaschSplitCut.excludex73_003 h (hm (by decide)) (hm (by decide)) (hm (by decide))
  · exact PaschSplitCut.excludex73_004 h (hm (by decide)) (hm (by decide)) (hm (by decide))
  · exact PaschSplitCut.excluder73_011 h (hm (by decide)) (hm (by decide)) (hm (by decide))
  · exact PaschSplitCut.excludex73_013 h (hm (by decide)) (hm (by decide)) (hm (by decide))
  · exact PaschSplitCut.excluder73_014 h (hm (by decide)) (hm (by decide)) (hm (by decide))
  · exact PaschSplitCut.excluder73_044 h (hm (by decide)) (hm (by decide)) (hm (by decide))
  · exact PaschSplitCut.excludex73_045 h (hm (by decide)) (hm (by decide)) (hm (by decide))
  · exact PaschU3Prefix.exclude_24_3_3_14_fixed_prefix h (hm (by decide)) (hm (by decide)) (hm (by decide))
  · exact PaschPairCut.exclude112 h (hm (by decide)) (hm (by decide)) (hm (by decide))
  · exact PaschGroupCut.exclude114 h (hm (by decide)) (hm (by decide)) (hm (by decide))

#print axioms d73_canonical_excluded
end ShanDenseSemantics.PaschU3D73Join
