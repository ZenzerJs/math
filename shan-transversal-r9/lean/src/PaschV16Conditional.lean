import PaschV16Quota
import PaschConditionalRelabel

namespace ShanDenseSemantics.Pasch25U2W0Audit.Next.V16
open ShanDenseSearch
open OpenMathLab.PaschV17RepAudit
open Patterns

/-- Exact numerical target, indexed by one of five representatives and one
of fifteen right-domain selections. It assumes no result not passed in. -/
def v16Certificate : Prop :=
  ∀ r ∈ checkedLeftReps, ∀ I ∈ keptIndices,
    quotaSearch (quotaSearch (fun _ => true) OpenMathLab.PaschV17RepAudit.cross 8)
      (slotsAt I) 4 (r ++ seed) = false

theorem exclude_v16_representative {H R C r : List Mask}
    (hc : Coherent 4 H) (hr : r ∈ checkedLeftReps)
    (hR : SidePick (RightS0.map Prod.snd) R) (hl : R.length = 4)
    (hC : SidePick crossSlots C) (hcl : C.length = 8)
    (hm : ∀ e ∈ (r ++ seed) ++ R ++ C, e ∈ H)
    (hn : ((r ++ seed) ++ R ++ C).Nodup) (cf : v16Certificate) : False := by
  obtain ⟨L,hL,hf⟩ := sidePick_coverage hR
  rw [hl, ← numericRight_eq, fourOfSix_list] at hL
  obtain ⟨I,hI,rfl⟩ := List.mem_map.mp hL
  have hh := quota_twice_sound hc hf.toSidePick hC _ hm hn
  rw [hl,hcl, ← numericCross_eq, cf r hr I hI] at hh
  contradiction

theorem exclude_v16_of_action
    {H left right cross r : List Mask} {f : Label → Label}
    (hT : ∀ t ∈ H, triple t) (hLin : Linear H)
    (hF : ¬HasFour H) (hRes : RemainderBound 4 H)
    (hr : r ∈ checkedLeftReps) (ha : RolesAct f left r)
    (hR : SidePick (RightS0.map Prod.snd) right) (hRl : right.length = 4)
    (hC : SidePick crossSlots cross) (hCl : cross.length = 8)
    (hN : (paschPartialSeed [] ++ left ++ right ++ cross).Nodup)
    (hM : ∀ t ∈ paschPartialSeed [] ++ left ++ right ++ cross, t ∈ H)
    (cf : v16Certificate) : False := by
  obtain ⟨hf,hSeed,hLeft,hRight,hCross⟩ := ha
  let g := renameMask f
  obtain ⟨R,hR',hpR⟩ := transportSidePick hR g hRight
  obtain ⟨C,hC',hpC⟩ := transportSidePick hC g hCross
  have hLen : R.length = 4 := by simpa only [List.length_map,hRl] using hpR.length_eq
  have hCLen : C.length = 8 := by simpa only [List.length_map,hCl] using hpC.length_eq
  have hb : ∀ t ∈ H, t < 2^14 := fun t ht => (hT t ht).1
  have ht : ∀ t ∈ H.map g, triple t := by
    intro t ht
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
    exact rename_triple hf (hT s hs)
  have hc := coherent_of_semantics ht (rename_linear hf hLin)
    (rename_noFour hf hb hF) (rename_remainderBound hf hb hRes)
  let base := paschPartialSeed [] ++ left ++ right ++ cross
  have hBase : (base.map g).Nodup := rename_nodup hf (fun e he => hb e (hM e he)) hN
  have hPerm : (base.map g).Perm (paschPartialSeed [] ++ r ++ R ++ C) := by
    simpa only [base,List.map_append] using
      (hSeed.append hLeft |>.append hpR.symm |>.append hpC.symm)
  have ps : (paschPartialSeed [] ++ r).Perm (r ++ seed) := by
    rw [numericSeed_eq]
    exact List.perm_append_comm
  have hPerm' := hPerm.trans ((ps.append_right R).append_right C)
  exact exclude_v16_representative hc hr hR' hLen hC' hCLen (by
    intro e he
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (hPerm'.mem_iff.mpr he)
    exact List.mem_map.mpr ⟨t,hM t ht,rfl⟩) (hPerm'.nodup hBase) cf

#print axioms exclude_v16_representative
#print axioms exclude_v16_of_action
end ShanDenseSemantics.Pasch25U2W0Audit.Next.V16
