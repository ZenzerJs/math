import BBDense14U2Adapter
namespace ShanDenseSemantics.PaschU3Prefix
open ShanDenseSearch

/-- A fixed confirmed prefix need not be a prefix of the selected slot order:
    retain its own members and also every possible coherent extension. -/
def allowedAfter (old : List Mask) (t : Mask) : Bool :=
  old.contains t || admissible 4 old t

theorem bb_A_bound_after {m u w v : Nat} {H D E old : List Mask}
    (h : BBPhysical m u w v H D E) (hOld : old.Nodup) (hSub : old ⊆ H) :
    v ≤ sCount ((paschSlots D).map (fun (k,o) => (k,o.filter (allowedAfter old))))
      false (fun _ => true) := by
  have hp : Pasch25U2W0Audit.PaschCompletion H D E :=
    ⟨h.nodup,h.triples,h.linear,h.noFour,h.residue,h.deg,h.perm,h.pureA,h.pureF⟩
  obtain ⟨Z,hFit,hPerm,hCnt⟩ := hp.fits
  have coh := coherent_of_semantics h.triples h.linear h.noFour h.residue
  have hf := hFit.filters (allowedAfter old) (by
    intro z hz
    have htE := hPerm.mem_iff.mp (List.mem_map.mpr ⟨z,hz,rfl⟩)
    have htH := h.perm.mem_iff.mp (List.mem_append_right _ htE)
    by_cases ht : z.2 ∈ old
    · exact Bool.or_eq_true_iff.mpr (.inl (List.contains_iff_mem.mpr ht))
    · apply Bool.or_eq_true_iff.mpr ∘ Or.inr
      apply coh old z.2 (List.nodup_cons.mpr ⟨ht,hOld⟩)
      intro t ht'
      rcases List.mem_cons.mp ht' with rfl | ht'
      · exact htH
      · exact hSub ht')
  have hb := fits_count hf false (fun _ => true)
  rw [hCnt false,h.countA] at hb
  exact hb

def badOld : List Mask := [7,56,73,1792,6400,10752,13312,8450,4610,3074]
theorem bad_prefix_cap :
    sCount ((paschSlots [73]).map (fun (k,o) => (k,o.filter (allowedAfter badOld))))
      false (fun _ => true) = 13 := by decide +kernel

theorem exclude_24_3_3_14_fixed_prefix {H E : List Mask}
    (h : BBPhysical 24 3 3 14 H [73] E)
    (h8450 : 8450 ∈ H) (h4610 : 4610 ∈ H) (h3074 : 3074 ∈ H) : False := by
  have hSub : badOld ⊆ H := by
    intro t ht
    have hsplit : badOld = paschPartialSeed [73] ++ [8450,4610,3074] := by decide +kernel
    rw [hsplit] at ht
    rcases List.mem_append.mp ht with ht | ht
    · exact h.perm.mem_iff.mp (List.mem_append_left _ ht)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
  have hb := bb_A_bound_after h (old := badOld) (by decide +kernel) hSub
  rw [bad_prefix_cap] at hb
  omega

#print axioms exclude_24_3_3_14_fixed_prefix
end ShanDenseSemantics.PaschU3Prefix
