import W273Main
namespace ShanDenseSemantics.PaschW273Cert15
open ShanDenseSearch
theorem exactF {m v : Nat} {H E : List Mask} (h : BBPhysical m 3 2 v H [73] E)
    (h1 : 3073 ∈ H) (h2 : 4616 ∈ H) : (E.filter (hasTwoOn paschF)).Perm [3073,4616] := by
  let X := E.filter (hasTwoOn paschF)
  have memX (a : Mask) (hm : a ∈ H) (hne : a ∉ paschPartialSeed [73])
      (hF : hasTwoOn paschF a = true) : a ∈ X := by
    obtain he | he := List.mem_append.mp (h.perm.mem_iff.mpr hm)
    · exact False.elim (hne he)
    · exact List.mem_filter.mpr ⟨he,hF⟩
  have hcnt : X.length = 2 := by
    have hc := h.countF
    simpa [X,← List.countP_eq_length_filter] using hc
  have hx := List.perm_cons_erase (memX 3073 h1 (by decide) (by decide))
  have hy : 4616 ∈ X.erase 3073 :=
    (List.mem_erase_of_ne (by decide : (4616 : Nat) ≠ 3073)).mpr (memX 4616 h2 (by decide) (by decide))
  have hh := List.perm_cons_erase hy
  have hlen := hx.length_eq
  have hlen' := hh.length_eq
  simp only [List.length_cons] at hlen hlen'
  have h0 : ((X.erase 3073).erase 4616).length = 0 := by omega
  have hnil := List.eq_nil_iff_length_eq_zero.mpr h0
  change X.Perm [3073,4616]
  exact hx.trans (List.Perm.cons 3073 (by simpa [hnil] using hh))
#print axioms exactF
end ShanDenseSemantics.PaschW273Cert15
