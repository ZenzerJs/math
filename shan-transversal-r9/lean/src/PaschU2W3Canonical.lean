import PaschU2AnyGrouped
import PaschU2FRoles
import PaschU2Fchoices
namespace ShanDenseSemantics.Pasch25U2W0Audit.Next.V15
open ShanDenseSearch Patterns
theorem bb_u2_w3_canonical {m v : Nat} {H D E : List Mask} (h : BBPhysical m 2 3 v H D E) :
    ∃ (H' r F R C : List Mask),
      Coherent 4 H' ∧ r ∈ checkedLeftReps ∧ Fill Outside.fSlots F ∧
      SidePick (RightS0.map Prod.snd) R ∧ R.length = 4 ∧ SidePick crossSlots C ∧
      v = 8 + C.length ∧ (F ++ (paschPartialSeed [] ++ r ++ R ++ C)).Nodup ∧
      (∀ t ∈ F ++ (paschPartialSeed [] ++ r ++ R ++ C), t ∈ H') := by
  obtain ⟨l,k,c,hL,hLn,hK,hKn,hC,hV,_hType,hN,hM⟩ := U2.bb_u2_any_grouped h
  obtain ⟨fs,hF,hFN,hFM⟩ := Outside.bb_u2_Fthree h
  have hs : (paschPartialSeed [] ++ l).Sublist (paschPartialSeed [] ++ l ++ k ++ c) := by
    simp only [List.append_assoc]
    exact (List.sublist_append_left l (k ++ c)).append_left (paschPartialSeed [])
  have hc := coherent_of_semantics h.triples h.linear h.noFour h.residue
  obtain ⟨f,r,hr,⟨hf,hSeed,hLeft,hRight,hCross⟩,hFs⟩ :=
    OML.PaschLeftTransport.roles_coverageF_verified hc hL hLn (hN.sublist hs)
      (fun t ht => hM t (hs.subset ht))
  let g := renameMask f
  obtain ⟨R,hR,hPR⟩ := transportSidePick hK g hRight
  obtain ⟨C,hC',hPC⟩ := transportSidePick hC g hCross
  obtain ⟨F,hF',hPF⟩ := transportFill hF g (show
    ((Outside.fSlots.map (List.map g)).map normSlot).Perm (Outside.fSlots.map normSlot) from hFs)
  have hLen : R.length = 4 := by simpa only [List.length_map,hKn] using hPR.length_eq
  have hCV : C.length = c.length := by simpa only [List.length_map] using hPC.length_eq
  have hb : ∀ t ∈ H, t < 2^14 := fun t ht => (h.triples t ht).1
  have ht : ∀ t ∈ H.map g, triple t := by
    intro t ht
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
    exact rename_triple hf (h.triples s hs)
  have hc' := coherent_of_semantics ht (rename_linear hf h.linear)
    (rename_noFour hf hb h.noFour) (rename_remainderBound hf hb h.residue)
  let base := fs ++ (paschPartialSeed [] ++ l ++ k ++ c)
  have hBM : ∀ t ∈ base, t ∈ H := by
    intro t ht
    rcases List.mem_append.mp ht with hh | hh
    · exact hFM t (List.mem_append_right _ hh)
    · exact hM t hh
  have hBN := Outside.nodup_with_fchoices hF.toSidePick hFN hL hK hC hN
  have hB : (base.map g).Nodup := rename_nodup hf (fun e he => hb e (hBM e he)) hBN
  have hp : (base.map g).Perm (F ++ (paschPartialSeed [] ++ r ++ R ++ C)) := by
    simpa only [base,List.map_append] using
      (hPF.symm.append ((hSeed.append hLeft |>.append hPR.symm) |>.append hPC.symm))
  refine ⟨H.map g,r,F,R,C,hc',hr,hF',hR,hLen,hC',by omega,hp.nodup hB,?_⟩
  intro t hh
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (hp.mem_iff.mpr hh)
  exact List.mem_map.mpr ⟨s,hBM s hs,rfl⟩

#print axioms bb_u2_w3_canonical
end ShanDenseSemantics.Pasch25U2W0Audit.Next.V15
