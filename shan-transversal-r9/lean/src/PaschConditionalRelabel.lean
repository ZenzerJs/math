import PaschSlotTransport
import PaschAllFiveRepsJoin

namespace ShanDenseSemantics.Pasch25U2W0Audit.Next.Patterns
open ShanDenseSearch

def RolesAct (f : Label → Label) (left r : List Mask) : Prop :=
    Function.Injective f ∧
    ((paschPartialSeed []).map (renameMask f)).Perm (paschPartialSeed []) ∧
    (left.map (renameMask f)).Perm r ∧
    (((RightS0.map Prod.snd).map (List.map (renameMask f))).map normSlot).Perm
      ((RightS0.map Prod.snd).map normSlot) ∧
    ((crossSlots.map (List.map (renameMask f))).map normSlot).Perm (crossSlots.map normSlot)

theorem physical_v17_of_roles_coverage
    {m w : Nat} {H D E : List Mask} (h : BBPhysical m 2 w 17 H D E)
    (cover : ∀ left : List Mask, SidePick (LeftS0.map Prod.snd) left →
      left.length = 4 → (paschPartialSeed [] ++ left).Nodup →
      (∀ t ∈ paschPartialSeed [] ++ left, t ∈ H) →
      ∃ f r, r ∈ checkedLeftReps ∧ RolesAct f left r) : False := by
  obtain ⟨left,right,cross,hL,hLn,hR,hRn,hC,hN,hM⟩ := bb_u2_v17_grouped h
  have hs : (paschPartialSeed [] ++ left).Sublist (paschPartialSeed [] ++ left ++ right ++ cross) := by
    simp only [List.append_assoc]
    exact (List.sublist_append_left left (right ++ cross)).append_left (paschPartialSeed [])
  obtain ⟨f,r,hr,hf,hSeed,hLeft,hRight,hCross⟩ := cover left hL hLn (hN.sublist hs)
    (fun t ht => hM t (hs.subset ht))
  let g := renameMask f
  obtain ⟨R,hR',hpR⟩ := transportSidePick hR g hRight
  obtain ⟨C,hC',hpC⟩ := transportFill hC g hCross
  have hLen : R.length = 4 := by simpa only [List.length_map,hRn] using hpR.length_eq
  have hb : ∀ t ∈ H, t < 2^14 := fun t ht => (h.triples t ht).1
  have ht : ∀ t ∈ H.map g, triple t := by
    intro t ht
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
    exact rename_triple hf (h.triples s hs)
  have hc := coherent_of_semantics ht (rename_linear hf h.linear)
    (rename_noFour hf hb h.noFour) (rename_remainderBound hf hb h.residue)
  let base := paschPartialSeed [] ++ left ++ right ++ cross
  have hBase : (base.map g).Nodup := rename_nodup hf (fun e he => hb e (hM e he)) hN
  have hPerm : (base.map g).Perm (paschPartialSeed [] ++ r ++ R ++ C) := by
    simpa only [base,List.map_append] using
      (hSeed.append hLeft |>.append hpR.symm |>.append hpC.symm)
  exact checkedReps_excluded_mod_perm hc hr (.refl _) hR' hLen hC' (by
    intro e he
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (hPerm.mem_iff.mpr he)
    exact List.mem_map.mpr ⟨t,hM t ht,rfl⟩) (hPerm.nodup hBase)

#print axioms physical_v17_of_roles_coverage
end ShanDenseSemantics.Pasch25U2W0Audit.Next.Patterns
