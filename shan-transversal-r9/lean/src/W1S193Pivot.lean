import PaschU3DegreeCutA
import U3NTwoD
namespace ShanDenseSemantics.PaschW1S193
open ShanDenseSearch PaschU3Norm PaschDegreeCut
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def old0 : List Mask := paschPartialSeed [193] ++ [3073]
def opt0 : List Mask := [265,521,4105,8201,273,529,4113,8209,289,545,4129,8225]
theorem fExact {H E : List Mask} (h : BBPhysical 24 3 1 16 H [193] E) (hr : 3073 ∈ H) :
    E.filter (hasTwoOn paschF) = [3073] := by
  have h1 := h.countF
  have ep : (fun t => hasTwoOn paschF t == true) = hasTwoOn paschF := by funext t; cases hasTwoOn paschF t <;> rfl
  rw [ep,List.countP_eq_length_filter] at h1
  obtain ⟨y,hy⟩ := List.length_eq_one_iff.mp h1
  have hrE := (List.mem_append.mp (h.perm.mem_iff.mpr hr)).resolve_left (by decide +kernel : 3073 ∉ paschPartialSeed [193])
  have hm : 3073 ∈ E.filter (hasTwoOn paschF) := List.mem_filter.mpr ⟨hrE,by decide +kernel⟩
  simp only [hy,List.mem_singleton] at hm
  exact hm ▸ hy
theorem force0 {H E : List Mask} (h : BBPhysical 24 3 1 16 H [193] E) (hr : 3073 ∈ H) :
    ∃ t ∈ opt0, t ∈ H := by
  have hs : old0 ⊆ H := List.append_subset.mpr ⟨fun _ hx => h.perm.mem_iff.mp (List.mem_append_left _ hx),by simpa⟩
  have he := fExact h hr
  apply physical_degree_hitsA h (by decide +kernel : old0.Nodup) hs (fun _ hx => List.mem_append_left _ hx) (ban:=[]) (by simp) _ (0 : Fin 14) (by decide +kernel)
  intro t ht hb
  have hm : t ∈ E.filter (hasTwoOn paschF) := List.mem_filter.mpr ⟨ht,hb⟩
  rw [he] at hm
  exact List.mem_append_right _ hm
theorem normalize0 {H E : List Mask} (h : BBPhysical 24 3 1 16 H [193] E) (hr : 3073 ∈ H) :
    ∃ K L, BBPhysical 24 3 1 16 K [193] L ∧ 3073 ∈ K ∧ 265 ∈ K := by
  obtain ⟨t,ht,th⟩ := force0 h hr
  simp only [opt0,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have ok : act 193 193 62129658859368976 62129658859368976 = true := by decide +kernel
    refine ⟨_,_,act_sound ok h,?_,?_⟩
    · exact List.mem_map.mpr ⟨3073,hr,by decide +kernel⟩
    · exact List.mem_map.mpr ⟨265,th,by decide +kernel⟩
  · have ok : act 193 193 57907469784199696 57907469784199696 = true := by decide +kernel
    refine ⟨_,_,act_sound ok h,?_,?_⟩
    · exact List.mem_map.mpr ⟨3073,hr,by decide +kernel⟩
    · exact List.mem_map.mpr ⟨521,th,by decide +kernel⟩
  · have ok : act 193 193 56483945823613456 44380191112573456 = true := by decide +kernel
    refine ⟨_,_,act_sound ok h,?_,?_⟩
    · exact List.mem_map.mpr ⟨3073,hr,by decide +kernel⟩
    · exact List.mem_map.mpr ⟨4105,th,by decide +kernel⟩
  · have ok : act 193 193 39595189522936336 39595189522936336 = true := by decide +kernel
    refine ⟨_,_,act_sound ok h,?_,?_⟩
    · exact List.mem_map.mpr ⟨3073,hr,by decide +kernel⟩
    · exact List.mem_map.mpr ⟨8201,th,by decide +kernel⟩
  · have ok : act 193 193 62129658859307536 62129658859307536 = true := by decide +kernel
    refine ⟨_,_,act_sound ok h,?_,?_⟩
    · exact List.mem_map.mpr ⟨3073,hr,by decide +kernel⟩
    · exact List.mem_map.mpr ⟨273,th,by decide +kernel⟩
  · have ok : act 193 193 57907469784138256 57907469784138256 = true := by decide +kernel
    refine ⟨_,_,act_sound ok h,?_,?_⟩
    · exact List.mem_map.mpr ⟨3073,hr,by decide +kernel⟩
    · exact List.mem_map.mpr ⟨529,th,by decide +kernel⟩
  · have ok : act 193 193 56483945823552016 44380191112512016 = true := by decide +kernel
    refine ⟨_,_,act_sound ok h,?_,?_⟩
    · exact List.mem_map.mpr ⟨3073,hr,by decide +kernel⟩
    · exact List.mem_map.mpr ⟨4113,th,by decide +kernel⟩
  · have ok : act 193 193 39595189522874896 39595189522874896 = true := by decide +kernel
    refine ⟨_,_,act_sound ok h,?_,?_⟩
    · exact List.mem_map.mpr ⟨3073,hr,by decide +kernel⟩
    · exact List.mem_map.mpr ⟨8209,th,by decide +kernel⟩
  · have ok : act 193 193 62129658857341456 62129658858263056 = true := by decide +kernel
    refine ⟨_,_,act_sound ok h,?_,?_⟩
    · exact List.mem_map.mpr ⟨3073,hr,by decide +kernel⟩
    · exact List.mem_map.mpr ⟨289,th,by decide +kernel⟩
  · have ok : act 193 193 57907469782172176 57907469783093776 = true := by decide +kernel
    refine ⟨_,_,act_sound ok h,?_,?_⟩
    · exact List.mem_map.mpr ⟨3073,hr,by decide +kernel⟩
    · exact List.mem_map.mpr ⟨545,th,by decide +kernel⟩
  · have ok : act 193 193 56483945821585936 44380191111467536 = true := by decide +kernel
    refine ⟨_,_,act_sound ok h,?_,?_⟩
    · exact List.mem_map.mpr ⟨3073,hr,by decide +kernel⟩
    · exact List.mem_map.mpr ⟨4129,th,by decide +kernel⟩
  · have ok : act 193 193 39595189520908816 39595189521830416 = true := by decide +kernel
    refine ⟨_,_,act_sound ok h,?_,?_⟩
    · exact List.mem_map.mpr ⟨3073,hr,by decide +kernel⟩
    · exact List.mem_map.mpr ⟨8225,th,by decide +kernel⟩
#print axioms normalize0
def f003 : List Mask := [3073,265]
def old003 : List Mask := paschPartialSeed [193] ++ f003
def pick3 : List Mask := [522,1034,2058,4106,8202,524,1036,2060,4108,8204,584,1096,2120,4168,8264,648,1160,2184,4232,8328]
theorem force003 {H E : List Mask} (h : BBPhysical 24 3 1 16 H [193] E) (hf : f003 ⊆ H) :
    2 ≤ (pick3.filter (fun t => decide (t ∈ H))).length := by
  have hs : old003 ⊆ H := List.append_subset.mpr ⟨fun _ ht => h.perm.mem_iff.mp (List.mem_append_left _ ht),hf⟩
  have he := fExact h (hf (by decide +kernel))
  have inc := physical_stockA_subset h (by decide +kernel : old003.Nodup) hs
    (fun _ ht => List.mem_append_left _ ht) (ban:=[]) (by simp) (by
      intro t ht hb
      have hm : t ∈ E.filter (hasTwoOn paschF) := List.mem_filter.mpr ⟨ht,hb⟩
      rw [he] at hm
      simp only [List.mem_singleton] at hm
      exact hm ▸ (by decide +kernel : 3073 ∈ old003))
  have chk : (stockA [193] old003 []).all (fun t => !t.testBit 3 || [56,265].contains t || pick3.contains t) = true := by decide +kernel
  let R := pick3.filter (fun t => decide (t ∈ H))
  have sub : H.filter (fun t => t.testBit 3) ⊆ [56,265] ++ R := by
    intro t ht
    obtain ⟨hm,hb⟩ := List.mem_filter.mp ht
    have q := List.all_eq_true.mp chk t (inc hm)
    have either : t ∈ [56,265] ∨ t ∈ pick3 := by simpa only [hb,Bool.not_true,Bool.false_or,Bool.or_eq_true_iff,List.contains_iff_mem] using q
    rcases either with a | a
    · exact List.mem_append_left _ a
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨a,decide_eq_true hm⟩)
  have nd : (H.filter (fun t => t.testBit 3)).Nodup := h.nodup.filter _
  have hi := nd.length_le_of_subset sub
  have lo := h.deg (3 : Fin 14)
  change 4 ≤ (H.filter (fun t => t.testBit 3)).length at lo
  change _ ≤ ([56,265] ++ R).length at hi
  simp only [List.length_append,List.length_cons,List.length_nil] at hi
  change 2 ≤ R.length
  omega
#print axioms force003
end ShanDenseSemantics.PaschW1S193
