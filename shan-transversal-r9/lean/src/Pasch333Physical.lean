import Pasch333L0
import Pasch333L1
import Pasch333L2
import Pasch333L3
import Pasch333L4
import Pasch333L5
namespace ShanDenseSemantics.Pasch333Cert
open ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem exact_domains : dom.all fillChecks = true := by decide +kernel
theorem exclude333 {H E : List Mask} (h : BBPhysical 24 3 3 14 H [193] E)
    (ha : 8456 ∈ H) (hb : 4616 ∈ H) (hc : 3080 ∈ H) : False := by
  have hs : old ⊆ H := by
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact h.perm.mem_iff.mp (List.mem_append_left _ ht)
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
  have fill := fillAll h hs exact_domains
  have coh := coherent_of_semantics h.triples h.linear h.noFour h.residue
  obtain ⟨x,hx,hH⟩ := fill ([273,529,1041,2065,4113,8209] : List Nat) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact sound coh fill L0.check (List.cons_subset.mpr ⟨hH,hs⟩)
  · exact sound coh fill L1.check (List.cons_subset.mpr ⟨hH,hs⟩)
  · exact sound coh fill L2.check (List.cons_subset.mpr ⟨hH,hs⟩)
  · exact sound coh fill L3.check (List.cons_subset.mpr ⟨hH,hs⟩)
  · exact sound coh fill L4.check (List.cons_subset.mpr ⟨hH,hs⟩)
  · exact sound coh fill L5.check (List.cons_subset.mpr ⟨hH,hs⟩)
#print axioms exclude333
end ShanDenseSemantics.Pasch333Cert
