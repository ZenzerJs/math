import PaschU3DegreeCut
import PaschU3PickedOwners

namespace ShanDenseSemantics.PaschDegreeCut
open ShanDenseSearch PaschU3Norm

def stockA (D old ban : List Mask) : List Mask :=
  old ++ ((paschSlots D).flatMap Prod.snd).filter (fun t =>
    !hasTwoOn paschF t && !ban.contains t && admissible 4 old t)

theorem allF_in_prefix {m v d i j k : Nat} {H E : List Mask}
    (h : BBPhysical m 3 3 v H [d] E)
    (hi : i ∈ List.range 8) (hj : j ∈ List.range 8) (hk : k ∈ List.range 8)
    (hmem : threeMasks i j k ⊆ H) :
    ∀ t ∈ E, hasTwoOn paschF t = true → t ∈ threeMasks i j k := by
  have pc : Pasch25U2W0Audit.PaschCompletion H [d] E :=
    ⟨h.nodup,h.triples,h.linear,h.noFour,h.residue,h.deg,h.perm,h.pureA,h.pureF⟩
  obtain ⟨Z,fit,eqE,hcnt⟩ := pc.fits
  have hp := picked_owners h fit eqE ((hcnt true).trans h.countF) hi hj hk hmem
  have sep : ∀ i ∈ paschA, i ∉ paschF := fun i ha hf =>
    Nat.not_le_of_lt (mem_paschA.mp ha) (mem_paschF.mp hf).1
  have tags := fit.tag_property (P := fun b t => b = hasTwoOn paschF t) (slot_tag_hasTwoOn sep)
  intro t ht htF
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (eqE.mem_iff.mpr ht)
  exact hp.mem_iff.mpr (List.mem_map.mpr ⟨z,List.mem_filter.mpr ⟨hz,(tags z hz).trans htF⟩,rfl⟩)

theorem physical_stockA_subset {m u w v : Nat} {H D E old ban : List Mask}
    (h : BBPhysical m u w v H D E) (hold : old.Nodup) (hs : old ⊆ H)
    (hseed : paschPartialSeed D ⊆ old) (hb : ∀ t ∈ ban, t ∉ H)
    (hf : ∀ t ∈ E, hasTwoOn paschF t = true → t ∈ old) :
    H ⊆ stockA D old ban := by
  have hout := physical_stock_subset h hold hs hseed hb
  intro t ht
  by_cases ho : t ∈ old
  · exact List.mem_append_left _ ho
  have he : t ∈ E := (List.mem_append.mp (h.perm.mem_iff.mpr ht)).resolve_left (fun hs => ho (hseed hs))
  have hA : hasTwoOn paschF t = false := by
    cases e : hasTwoOn paschF t
    · rfl
    · exact False.elim (ho (hf t he e))
  have hx := (List.mem_append.mp (hout ht)).resolve_left ho
  obtain ⟨hstock,htf⟩ := List.mem_filter.mp hx
  exact List.mem_append_right _ (List.mem_filter.mpr ⟨hstock,by simpa only [hA,Bool.not_false,Bool.true_and] using htf⟩)

theorem physical_degree_stockA {m u w v : Nat} {H D E old ban : List Mask}
    (h : BBPhysical m u w v H D E) (hold : old.Nodup) (hs : old ⊆ H)
    (hseed : paschPartialSeed D ⊆ old) (hb : ∀ t ∈ ban, t ∉ H)
    (hf : ∀ t ∈ E, hasTwoOn paschF t = true → t ∈ old) (i : Label) :
    4 ≤ ((stockA D old ban).filter fun t => t.testBit i.val).length := by
  have inc := physical_stockA_subset h hold hs hseed hb hf
  exact Nat.le_trans (h.deg i) (List.Nodup.length_le_of_subset (h.nodup.filter _) (by
    intro t ht
    obtain ⟨htH,htI⟩ := List.mem_filter.mp ht
    exact List.mem_filter.mpr ⟨inc htH,htI⟩))

theorem physical_degree_forceA {m u w v a : Nat} {H D E old ban : List Mask}
    (h : BBPhysical m u w v H D E) (hold : old.Nodup) (hs : old ⊆ H)
    (hseed : paschPartialSeed D ⊆ old) (hb : ∀ t ∈ ban, t ∉ H)
    (hf : ∀ t ∈ E, hasTwoOn paschF t = true → t ∈ old) (i : Label)
    (short : ((stockA D old (a::ban)).filter fun t => t.testBit i.val).length < 4) :
    a ∈ H := by
  apply Classical.byContradiction
  intro ha
  have hb' : ∀ t ∈ a::ban, t ∉ H := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | hm
    · exact ha
    · exact hb _ hm
  exact (Nat.not_lt_of_ge (physical_degree_stockA h hold hs hseed hb' hf i)) short

theorem physical_degree_hitsA {m u w v : Nat} {H D E old ban cand : List Mask}
    (h : BBPhysical m u w v H D E) (hold : old.Nodup) (hs : old ⊆ H)
    (hseed : paschPartialSeed D ⊆ old) (hb : ∀ t ∈ ban, t ∉ H)
    (hf : ∀ t ∈ E, hasTwoOn paschF t = true → t ∈ old) (i : Label)
    (short : ((stockA D old (cand ++ ban)).filter fun t => t.testBit i.val).length < 4) :
    ∃ t ∈ cand, t ∈ H := by
  apply Classical.byContradiction
  intro ha
  have hb' : ∀ t ∈ cand ++ ban, t ∉ H := by
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact fun th => ha ⟨t,ht,th⟩
    · exact hb _ ht
  exact (Nat.not_lt_of_ge (physical_degree_stockA h hold hs hseed hb' hf i)) short

#print axioms physical_degree_hitsA
#print axioms allF_in_prefix
#print axioms physical_degree_forceA
end ShanDenseSemantics.PaschDegreeCut
