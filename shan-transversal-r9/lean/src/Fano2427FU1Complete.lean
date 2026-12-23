import F2427FU1A0Join
import F2427FU1A1Join
import F2427FU1A2Join
import F2427FU1A3Join
import F2427FU1A4Join
import F2427FU1A5Join
import F2427FU1A6Join
import F2427FU1A7Join
import F2427FU1A8Join
import F2427FU1A9Join
import F2427FU1A10Join
namespace ShanDenseSearch.Fano2427FU1
open Fano12 Fano2427Design
theorem group1_all_AU : ∀ S ∈ AU, DomainExcluded (FU[1]?.getD []) S := by
  intro S h
  simp only [AU, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact A0.excluded
  · exact A1.excluded
  · exact A2.excluded
  · exact A3.excluded
  · exact A4.excluded
  · exact A5.excluded
  · exact A6.excluded
  · exact A7.excluded
  · exact A8.excluded
  · exact A9.excluded
  · exact A10.excluded
#print group1_all_AU
#print axioms group1_all_AU
end ShanDenseSearch.Fano2427FU1
