import Fano2427Repair
import Fano2424Fast

namespace ShanDenseSearch.Fano2427Census
open ShanDenseSemantics Fano13 Fano12
open Fano2424.DAG

theorem seed_eq : Fano2424.seed = Fano2423Orbit.seed := by decide +kernel

theorem h7_physical {R S H} (h : Hits R S H) : H7 (block R S) H := by
  intro d hd
  let D := block R S
  let q := D[d]
  have hq : D[d]? = some q := Array.getElem?_eq_getElem hd
  obtain ⟨t,ht,hm⟩ := block_hits h d q hq
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp ht
  have hqmem : q ∈ R.map optsF ++ S.map optsA :=
    List.getElem_mem (l := R.map optsF ++ S.map optsA) hd
  have len : q.length = 7 := by
    rcases List.mem_append.mp hqmem with hl|hr
    · obtain ⟨_,_,he⟩ := List.mem_map.mp hl
      rw [← he]
      simp [optsF,ALabels]
    · obtain ⟨_,_,he⟩ := List.mem_map.mp hr
      rw [← he]
      simp [optsA,FLabels]
  have hj7 : j < 7 := by omega
  have he : q[j]? = some t := List.getElem?_eq_some_iff.mpr ⟨hj,eq⟩
  refine ⟨j,hj7,?_⟩
  change ed D (7*d+j) ∈ H
  simpa [ed,show (7*d+j)/7=d by omega,show (7*d+j)%7=j by omega,hq,he] using hm

theorem from_fast {R S : List Mask}
    (h : ∀ {H : List Mask}, Coherent 4 H → Hits R S H → Fano2424.seed ⊆ H → False) :
    DomainExcluded R S := by
  intro H co se hit
  exact h co hit (by simpa only [seed_eq] using se)

#print axioms h7_physical
#print axioms from_fast
end ShanDenseSearch.Fano2427Census

