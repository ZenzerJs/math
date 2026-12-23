import Fano2427CheckedTwo
import Fano2427StrongComplete

namespace ShanDenseSearch.Fano2427Replay22
open ShanDenseSemantics Fano12 Fano13 Fano2427Census Fano2427Design Fano2427Repair
set_option maxHeartbeats 0

theorem of_remaining_groups
    (g0 : ∀ S ∈ AU, S ≠ capA → DomainExcluded capF S)
    (g1 : ∀ S ∈ AU, DomainExcluded (FU[1]?.getD []) S)
    (g2 : ∀ S ∈ AU, S ≠ badA → DomainExcluded badF S)
    {H E : List Mask} (h : FanoSemanticRow 24 2 7 H E) : False := by
  apply fano2427_by_30_plus_3 _ Fano2427Strong17.strong_complete h
  intro R hr S hs nbad _ ncap
  have classify : ∀ R ∈ FU, R = capF ∨ R = FU[1]?.getD [] ∨ R = badF := by decide +kernel
  intro G coh base hit
  rcases classify R hr with rfl | rfl | rfl
  · exact g0 S hs (fun e => ncap (congrArg (fun x => (capF, x)) e)) coh base hit
  · exact g1 S hs coh base hit
  · exact g2 S hs (fun e => nbad (congrArg (fun x => (badF, x)) e)) coh base hit

#check @of_remaining_groups
#print axioms of_remaining_groups
end ShanDenseSearch.Fano2427Replay22
