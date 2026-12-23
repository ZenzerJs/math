import SharedPhysTargets
import Fano2424Orbit
namespace ShanDenseSearch.SharedPhysical22
open ShanDenseSemantics Fano12 Fano13
set_option autoImplicit false
theorem nf_hits {B H : List Mask} {c : Mask}
    (h : Fano13.Hits B (FanoMRV.aPairs.erase c) H) : Fano2424.Hits B c H := by
  intro d opts hd
  have hd' : (B.map Fano2424.options ++ (FanoMRV.aPairs.erase c).map Fano2424.aOpts)[d]? = some opts := by
    simpa [Fano2424.block] using hd
  obtain ⟨ix,eq⟩ := List.getElem?_eq_some_iff.mp hd'
  have hm := eq ▸ List.getElem_mem ix
  rcases List.mem_append.mp hm with f | a
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp f
    exact h.1 b hb
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp a
    exact h.2 b hb
theorem nf_domain {B : List Mask} {c : Mask}
    (off : ∀ {H : List Mask}, Coherent 4 H → Fano2424.Hits B c H → Fano2424.seed ⊆ H → False) :
  DomainExcluded B (FanoMRV.aPairs.erase c) := by
  intro H coh sub hit
  exact off coh (nf_hits hit) sub
#print axioms nf_domain
end ShanDenseSearch.SharedPhysical22
