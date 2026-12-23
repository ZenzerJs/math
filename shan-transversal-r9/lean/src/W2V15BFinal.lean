import W2V15B266Join
import W2V15B274Join
import W2V15B530Join
import W2V15B1034Join
import W2V15B1042Join
import W2V15B0L0
import W2V15BOrbit
namespace ShanDenseSemantics.Pasch4616Cap15
open ShanDenseSearch PaschSplitCut PaschGenericDegreeTree
set_option maxRecDepth 60000
set_option maxHeartbeats 0
private theorem pre_sub {m v : Nat} {H E : List Mask} (h : BBPhysical m 3 2 v H [193] E)
    (hf : ([3073,4616] : List Mask) ⊆ H) : pre ⊆ H := by
  exact List.append_subset.mpr ⟨fun _ ht => h.perm.mem_iff.mp (List.mem_append_left _ ht),hf⟩

theorem exclude {m v : Nat} {H E : List Mask} (h : BBPhysical m 3 2 v H [193] E) (hv : 15 ≤ v)
    (hf : ([3073,4616] : List Mask) ⊆ H) : False := by
  by_cases hh : ∃ x ∈ hits, x ∈ H
  · obtain ⟨x,hx,hxH⟩ := hh
    obtain ⟨K,E',r,hp,hK,hr,hrK⟩ := normalize h hf hxH hx
    have hpre := pre_sub hp hK
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl
    · exact sound_caps hp hv x266_0 (by decide +kernel) (by decide +kernel) (List.cons_subset.mpr ⟨hrK,hpre⟩) (by simp) x266_0ok
    · exact sound_caps hp hv x274_0 (by decide +kernel) (by decide +kernel) (List.cons_subset.mpr ⟨hrK,hpre⟩) (by simp) x274_0ok
    · exact sound_caps hp hv x530_0 (by decide +kernel) (by decide +kernel) (List.cons_subset.mpr ⟨hrK,hpre⟩) (by simp) x530_0ok
    · exact sound_caps hp hv x1034_0 (by decide +kernel) (by decide +kernel) (List.cons_subset.mpr ⟨hrK,hpre⟩) (by simp) x1034_0ok
    · exact sound_caps hp hv x1042_0 (by decide +kernel) (by decide +kernel) (List.cons_subset.mpr ⟨hrK,hpre⟩) (by simp) x1042_0ok
  · have hb : ∀ t ∈ hits, t ∉ H := fun t ht hin => hh ⟨t,ht,hin⟩
    exact sound_caps h hv x0_0 (by decide +kernel) (by decide +kernel) (pre_sub h hf) hb x0_0ok
#print axioms exclude
end ShanDenseSemantics.Pasch4616Cap15
