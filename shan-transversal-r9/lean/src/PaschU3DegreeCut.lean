import BBDense14U2Adapter
namespace ShanDenseSemantics.PaschDegreeCut
open ShanDenseSearch

def stock (D old ban : List Mask) : List Mask :=
  old ++ ((paschSlots D).flatMap Prod.snd).filter (fun t =>
    !ban.contains t && admissible 4 old t)

theorem physical_stock_subset {m u w v : Nat} {H D E old ban : List Mask}
    (h : BBPhysical m u w v H D E) (hold : old.Nodup) (hs : old ⊆ H)
    (hseed : paschPartialSeed D ⊆ old) (hb : ∀ t ∈ ban, t ∉ H) :
    H ⊆ stock D old ban := by
  intro t ht
  by_cases ho : t ∈ old
  · exact List.mem_append_left _ ho
  have hE : t ∈ E := by
    rcases List.mem_append.mp (h.perm.mem_iff.mpr ht) with hp | he
    · exact False.elim (ho (hseed hp))
    · exact he
  have pc : Pasch25U2W0Audit.PaschCompletion H D E :=
    ⟨h.nodup,h.triples,h.linear,h.noFour,h.residue,h.deg,h.perm,h.pureA,h.pureF⟩
  obtain ⟨Z,fit,eqE,_⟩ := pc.fits
  have every := fit.tag_property (P := fun _ q => q ∈ (paschSlots D).flatMap Prod.snd)
    (fun s sh q qh => List.mem_flatMap.mpr ⟨s,sh,qh⟩)
  obtain ⟨z,zh,ze⟩ := List.mem_map.mp (eqE.mem_iff.mpr hE)
  have hstock := ze ▸ every z zh
  have hadm := coherent_of_semantics h.triples h.linear h.noFour h.residue old t
    (List.nodup_cons.mpr ⟨ho,hold⟩) (List.cons_subset.mpr ⟨ht,hs⟩)
  exact List.mem_append_right _ (List.mem_filter.mpr ⟨hstock, by
    simp [hadm,show t ∉ ban from fun hban => hb _ hban ht]⟩)

theorem physical_degree_stock {m u w v : Nat} {H D E old ban : List Mask}
    (h : BBPhysical m u w v H D E) (hold : old.Nodup) (hs : old ⊆ H)
    (hseed : paschPartialSeed D ⊆ old) (hb : ∀ t ∈ ban, t ∉ H) (i : Label) :
    4 ≤ ((stock D old ban).filter fun t => t.testBit i.val).length := by
  have inc := physical_stock_subset h hold hs hseed hb
  exact Nat.le_trans (h.deg i) (List.Nodup.length_le_of_subset (h.nodup.filter _) (by
      intro t ht
      obtain ⟨htH,htI⟩ := List.mem_filter.mp ht
      exact List.mem_filter.mpr ⟨inc htH,htI⟩))

theorem physical_degree_force {m u w v a : Nat} {H D E old ban : List Mask}
    (h : BBPhysical m u w v H D E) (hold : old.Nodup) (hs : old ⊆ H)
    (hseed : paschPartialSeed D ⊆ old) (hb : ∀ t ∈ ban, t ∉ H) (i : Label)
    (short : ((stock D old (a::ban)).filter fun t => t.testBit i.val).length < 4) :
    a ∈ H := by
  apply Classical.byContradiction
  intro ha
  have hb' : ∀ t ∈ a::ban, t ∉ H := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | hm
    · exact ha
    · exact hb _ hm
  exact (Nat.not_lt_of_ge (physical_degree_stock h hold hs hseed hb' i)) short

#print axioms physical_degree_force
end ShanDenseSemantics.PaschDegreeCut
