import F2427CapR0A8Excluded
import Fano2427PilotEndpoint
namespace ShanDenseSearch.Fano2427Census
open ShanDenseSemantics Fano12 Fano2427Design Fano2427Repair
def capF := FU[0]?.getD []
def capA := AU[8]?.getD []

/-- Uses genuine Coherent 4, not only linearity and no four disjoint triples. -/
theorem cap_R0A8 : DomainExcluded capF capA := by
  intro _ coh base hits
  exact F2427CapR0A8.excluded coh hits base

theorem fano2427_by_30_plus_3
    (weak : ∀ R∈FU, ∀ S∈AU, (R,S)≠(badF,badA) → (R,S)≠(provedF,provedA) →
      (R,S)≠(capF,capA) → DomainExcluded R S)
    (strong : ∀ R∈highF, DomainExcluded R badA)
    {H E : List Mask} (h : FanoSemanticRow 24 2 7 H E) : False := by
  apply fano2427_by_31_plus_3 _ strong h
  intro R hr S hs old plain
  by_cases e : (R,S)=(capF,capA)
  · have hf : R=capF := congrArg Prod.fst e
    have ha : S=capA := congrArg Prod.snd e
    rw [hf,ha]
    exact cap_R0A8
  · exact weak R hr S hs old plain e

def finalWeak := outstandingWeak.erase (capF,capA)
theorem count_live : finalWeak.length=30 ∧ highF.length=3 := by decide +kernel

#print axioms cap_R0A8
#print axioms fano2427_by_30_plus_3
end ShanDenseSearch.Fano2427Census

