import W2DBTop
import W2DBOrbit
import W2DBInner266
import W2DBLeaf266_578
import W2DBLeaf266_648
import W2DBLeaf266_2128
import W2DBLeaf266_4232
import W2DBLeaf266_8264
import W2DBInner522
import W2DBLeaf522_328
import W2DBLeaf522_336
import W2DBLeaf522_592
import W2DBLeaf522_656
import W2DBLeaf522_4162
import W2DBLeaf522_4168
import W2DBLeaf522_4176
import W2DBLeaf522_4226
import W2DBLeaf522_4232
import W2DBLeaf522_4240
import W2DBLeaf522_8328

namespace ShanDenseSemantics.D193b
open ShanDenseSearch
theorem excluded {m v : Nat} {H E : List Mask} (h : BBPhysical m 3 2 v H [193] E)
    (ha : 3073 ∈ H) (hb : 4609 ∈ H) (hv : 15 ≤ v) : False := by
  have fsub : [3073,4609] ⊆ H := by
    simp only [List.cons_subset,List.nil_subset,and_true]
    exact ⟨ha,hb⟩
  have hOld : (paschPartialSeed [193] ++ [3073,4609]) ⊆ H :=
    List.append_subset.mpr ⟨fun _ ht => h.perm.mem_iff.mp (List.mem_append_left _ ht),fsub⟩
  have existsHit : ∃ x ∈ hits, x ∈ H := by
    apply Classical.byContradiction
    intro no
    exact TopCut h hv hOld (fun t ht hm=> no ⟨t,ht,hm⟩)
  obtain ⟨x,hx,hh⟩ := existsHit
  obtain ⟨K,E',r,hp,hs,hr,hm⟩ := normalize h fsub hh hx
  have base : (paschPartialSeed [193] ++ [3073,4609]) ⊆ K :=
    List.append_subset.mpr ⟨fun _ ht=>hp.perm.mem_iff.mp (List.mem_append_left _ ht),hs⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl
  · have tailSub := List.cons_subset.mpr ⟨hm,base⟩
    have hey : ∃ y ∈ ([578,648,2128,4232,8264] : List Nat), y ∈ K := by
      apply Classical.byContradiction
      intro no
      exact Inner266Cut hp hv tailSub (fun t ht hmem=>no ⟨t,ht,hmem⟩)
    obtain ⟨y,hy,hyK⟩ := hey
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · exact Leaf266_578Cut hp hv (List.cons_subset.mpr ⟨hyK,tailSub⟩) (by simp)
    · exact Leaf266_648Cut hp hv (List.cons_subset.mpr ⟨hyK,tailSub⟩) (by simp)
    · exact Leaf266_2128Cut hp hv (List.cons_subset.mpr ⟨hyK,tailSub⟩) (by simp)
    · exact Leaf266_4232Cut hp hv (List.cons_subset.mpr ⟨hyK,tailSub⟩) (by simp)
    · exact Leaf266_8264Cut hp hv (List.cons_subset.mpr ⟨hyK,tailSub⟩) (by simp)
  · have tailSub := List.cons_subset.mpr ⟨hm,base⟩
    have hey : ∃ y ∈ ([328,336,592,656,4162,4168,4176,4226,4232,4240,8328] : List Nat), y ∈ K := by
      apply Classical.byContradiction
      intro no
      exact Inner522Cut hp hv tailSub (fun t ht hmem=>no ⟨t,ht,hmem⟩)
    obtain ⟨y,hy,hyK⟩ := hey
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Leaf522_328Cut hp hv (List.cons_subset.mpr ⟨hyK,tailSub⟩) (by simp)
    · exact Leaf522_336Cut hp hv (List.cons_subset.mpr ⟨hyK,tailSub⟩) (by simp)
    · exact Leaf522_592Cut hp hv (List.cons_subset.mpr ⟨hyK,tailSub⟩) (by simp)
    · exact Leaf522_656Cut hp hv (List.cons_subset.mpr ⟨hyK,tailSub⟩) (by simp)
    · exact Leaf522_4162Cut hp hv (List.cons_subset.mpr ⟨hyK,tailSub⟩) (by simp)
    · exact Leaf522_4168Cut hp hv (List.cons_subset.mpr ⟨hyK,tailSub⟩) (by simp)
    · exact Leaf522_4176Cut hp hv (List.cons_subset.mpr ⟨hyK,tailSub⟩) (by simp)
    · exact Leaf522_4226Cut hp hv (List.cons_subset.mpr ⟨hyK,tailSub⟩) (by simp)
    · exact Leaf522_4232Cut hp hv (List.cons_subset.mpr ⟨hyK,tailSub⟩) (by simp)
    · exact Leaf522_4240Cut hp hv (List.cons_subset.mpr ⟨hyK,tailSub⟩) (by simp)
    · exact Leaf522_8328Cut hp hv (List.cons_subset.mpr ⟨hyK,tailSub⟩) (by simp)
#print axioms excluded
end ShanDenseSemantics.D193b
