import F2427R2A8C18
namespace ShanDenseSearch.Fano2427Census
open ShanDenseSemantics Fano12 Fano2427Design Fano2427Repair

def provedF := FU[2]?.getD []
def provedA := AU[8]?.getD []

theorem pilot_R2A8 : DomainExcluded provedF provedA := from_fast (@F2427R2A8.excluded)

theorem fano2427_by_31_plus_3
    (weak : ∀ R∈FU, ∀ S∈AU, (R,S)≠(badF,badA) → (R,S)≠(provedF,provedA) → DomainExcluded R S)
    (strong : ∀ R∈highF, DomainExcluded R badA)
    {H E : List Mask} (h : FanoSemanticRow 24 2 7 H E) : False := by
  apply fano2427_by_32_plus_3 _ strong h
  intro R hr S hs notBad
  by_cases eq : (R,S)=(provedF,provedA)
  · have a : R=provedF := congrArg Prod.fst eq
    have b : S=provedA := congrArg Prod.snd eq
    rw [a,b]
    exact pilot_R2A8
  · exact weak R hr S hs notBad eq

def outstandingWeak := ((FU.flatMap fun r=>AU.map fun s=>(r,s)).erase (badF,badA)).erase (provedF,provedA)
theorem remaining_count : outstandingWeak.length=31 ∧ highF.length=3 := by decide +kernel

#print axioms pilot_R2A8
#print axioms fano2427_by_31_plus_3
end ShanDenseSearch.Fano2427Census

