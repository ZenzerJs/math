import BBDense14U2Adapter
namespace ShanDenseSemantics.PaschU3Pivot
open ShanDenseSearch
def f003 : List Mask := [8449,4609,3080]
def old003 : List Mask := paschPartialSeed [193] ++ f003
def pick3 : List Mask := [266,522,4106,8202,268,524,4108,8204,328,584,4168,8264,392,648,4232,8328]
def good3 (t : Mask) : Bool := !t.testBit 3 || [56,3080].contains t || pick3.contains t || !(admissible 4 old003 t)
private theorem good3_all : (paschSlots [193]).all (fun s => s.2.all good3) = true := by decide +kernel
private theorem seed3 : old003.all (fun t => !t.testBit 3 || [56,3080].contains t) = true := by decide +kernel
theorem force003 {H E : List Mask} (h : BBPhysical 24 3 3 14 H [193] E)
    (hf : f003 ⊆ H) : 2 ≤ (pick3.filter (fun t => decide (t ∈ H))).length := by
  have hs : old003 ⊆ H := by
    intro t ht
    rcases List.mem_append.mp ht with ha | ha
    · exact h.perm.mem_iff.mp (List.mem_append_left _ ha)
    · exact hf ha
  have hp : Pasch25U2W0Audit.PaschCompletion H [193] E :=
    ⟨h.nodup,h.triples,h.linear,h.noFour,h.residue,h.deg,h.perm,h.pureA,h.pureF⟩
  obtain ⟨Z,fit,zp,_⟩ := hp.fits
  have tags := fit.tag_property (P := fun _ t => good3 t = true)
    (fun s hs' t ht => List.all_eq_true.mp (List.all_eq_true.mp good3_all s hs') t ht)
  have coh := coherent_of_semantics h.triples h.linear h.noFour h.residue
  let R := pick3.filter (fun t => decide (t ∈ H))
  have sub : H.filter (fun t => t.testBit 3) ⊆ [56,3080] ++ R := by
    intro t ht
    obtain ⟨htH,htb⟩ := List.mem_filter.mp ht
    by_cases ho : t ∈ old003
    · have hh := List.all_eq_true.mp seed3 t ho
      apply List.mem_append_left
      simpa [htb] using hh
    · have he : t ∈ E := (List.mem_append.mp (h.perm.mem_iff.mpr htH)).resolve_left (fun hm => ho (List.mem_append_left _ hm))
      obtain ⟨z,hz,et⟩ := List.mem_map.mp (zp.mem_iff.mpr he)
      have hh := et ▸ tags z hz
      have ok := coh old003 t (List.nodup_cons.mpr ⟨ho, by decide +kernel⟩) (List.cons_subset.mpr ⟨htH,hs⟩)
      have either : t ∈ [56,3080] ∨ t ∈ pick3 := by simpa [good3,htb,ok] using hh
      rcases either with htL | htR
      · exact List.mem_append_left _ htL
      · exact List.mem_append_right _ (List.mem_filter.mpr ⟨htR,decide_eq_true htH⟩)
  have nd : (H.filter (fun t => t.testBit 3)).Nodup := h.nodup.filter _
  have hi := nd.length_le_of_subset sub
  have lo := h.deg (3 : Fin 14)
  change 4 ≤ (H.filter (fun t => t.testBit 3)).length at lo
  change _ ≤ ([56,3080] ++ R).length at hi
  simp only [List.length_append,List.length_cons,List.length_nil] at hi
  change 2 ≤ R.length
  omega
#print axioms force003
end ShanDenseSemantics.PaschU3Pivot
