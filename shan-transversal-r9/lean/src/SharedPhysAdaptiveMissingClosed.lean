import SharedPhysAdaptiveMissing
import F2426Q14Join
import F2426Q17Join
import F2426Q18Join
import NF3Q65C41
import NF4Q65C39
import FSparse1Excluded
import FSparse6Excluded
namespace ShanDenseSearch.SharedPhysical22.AdaptiveMissing
open ShanDenseSemantics Fano13 Fano12
set_option maxRecDepth 16000
theorem active_off : ∀ z ∈ activeRoster, DomainExcluded z.1 z.2 := by
  intro z hz
  simp only [activeRoster,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact @ShanDenseSearch.Fano2426Numeric.Q14.ordinal14_on_compact_roster
  · exact @ShanDenseSearch.Fano2426Numeric.Q17.ordinal17_on_compact_roster
  · exact @ShanDenseSearch.Fano2426Numeric.Q18.ordinal18_on_compact_roster
  · exact nf_domain (B:=Fano2424.NF3Q65.B) (c:=65) (@Fano2424.NF3Q65.excluded)
  · exact nf_domain (B:=Fano2424.NF4Q65.B) (c:=65) (@Fano2424.NF4Q65.excluded)
  · intro G hc hs hh
    exact Fano2425Compress.FSparse1.excluded hc hh hs
  · intro G hc hs hh
    exact Fano2425Compress.FSparse6.excluded hc hh hs
theorem physical2424 : ∀ {H E : List Mask}, FanoSemanticRow 24 2 4 H E → False := (both_rows active_off).1
theorem physical2525 : ∀ {H E : List Mask}, FanoSemanticRow 25 2 5 H E → False := (both_rows active_off).2
#print physical2424
#print axioms physical2424
#print physical2525
#print axioms physical2525
end ShanDenseSearch.SharedPhysical22.AdaptiveMissing
