import Four4444CommonRealMoves
import Four4444LooseRealMoves
import Four4444ActualRoster
set_option autoImplicit false
namespace ShanRankNineArithmetic.B51Geometry.Four4444
open LoFaroGeometry B50Common RainbowB49 B51Zero LooseTransport20 OML.Four4444
theorem model_relabel
    {T : List Nat} {K : Hypergraph} (hK : K.Valid) (hKm : K.edges.length=10)
    {U : List (List Nat)} (hU : U.Perm K.edges)
    (hMask : ((triples7 K).map (fun w=>physicalTripleMask w U)).Perm T)
    {P : List Nat} (hP : permOK P=true)
    (hMove : ((T.map (commonMoveTripleMask P)).Perm T)) :
    (reordered U P).Perm K.edges ∧
      ((triples7 K).map (fun w=>physicalTripleMask w (reordered U P))).Perm T := by
  let V := reordered U P
  have hUN := hU.nodup_iff.mpr hK.2.1
  have hUL := hU.length_eq.trans hKm
  obtain ⟨hVN,_,hUV,_⟩ := reorder_ok hUN hUL hP
  have hVU : V⊆U := common_reordered_subset hUL hP
  have hV : V.Perm K.edges := ((List.perm_ext_iff_of_nodup hVN hUN).mpr
    (fun _=>⟨(fun h=>hVU h),(fun h=>hUV h)⟩)).trans hU
  refine ⟨hV,?_⟩
  have hLift : ((triples7 K).map (fun w=>physicalTripleMask w V)) =
      ((triples7 K).map (fun w=>physicalTripleMask w U)).map (commonMoveTripleMask P) := by
    rw [List.map_map]
    exact List.map_congr_left (fun w _=>commonMoveTripleMask_physical w hUN hUL hP)
  change ((triples7 K).map (fun w=>physicalTripleMask w V)).Perm T
  rw [hLift]
  exact (hMask.map (commonMoveTripleMask P)).trans hMove




theorem old_mask (U W : List (List Nat)) : looseAuditLabelSetMask U W = modelAuditLabelSetMask U W := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [looseAuditLabelSetMask_bit,modelAuditLabelSetMask_bit]

def reorderedCodes (H K : Hypergraph) (a : Nat) (V : List (List Nat)) :=
  (H.star a).map (fun l=>looseAuditLabelSetMask V (physicalHoleList K l))

theorem actual_permuted_row {T W : List Nat} {H K : Hypergraph} {a : Nat}
    (hK : K.Valid) (h10 : K.edges.length=10) {U : List (List Nat)} (hU : U.Perm K.edges)
    (hm : ((triples7 K).map (fun w=>physicalTripleMask w U)).Perm T)
    (hw : (sort (physicalCodes H K a U)).Perm W)
    {P row : List Nat} (hP : permOK P=true) (hpT : (T.map (commonMoveTripleMask P)).Perm T)
    (hrow : (W.map (commonMoveTripleMask P)).Perm row) :
    ∃ V, V.Perm K.edges ∧ ((triples7 K).map (fun w=>physicalTripleMask w V)).Perm T ∧
      (reorderedCodes H K a V).Perm row := by
  obtain ⟨hV,hmV⟩ := model_relabel hK h10 hU hm hP hpT
  refine ⟨reordered U P,hV,hmV,?_⟩
  have hUN := hU.nodup_iff.mpr hK.2.1
  have hUL := hU.length_eq.trans h10
  have hCodes : reorderedCodes H K a (reordered U P) =
      (physicalCodes H K a U).map (commonMoveTripleMask P) := by
    unfold reorderedCodes physicalCodes
    rw [List.map_map]
    apply List.map_congr_left
    intro l _
    simp only [Function.comp_apply,looseAuditLabelSetMask_move _ hUN hUL hP,old_mask]
  rw [hCodes]
  exact (((sort_perm _).symm.trans hw).map _).trans hrow

/-- The descriptor now belongs to the actual reordered physical label list:
 no formal gap from an abstract active-label action remains. -/
theorem actual_4444_relabelled {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) {a : Nat} (ha : a∈Q)
    (hFree : ∀ e∈H.star a,threeHits (clear H Q) e=0)
    (h4 : ∀ e∈H.star a,twoHits (clear H Q) e=4)
    (h3 : degreeCountOn (clear H Q) (clear H Q).vertices 3=3) :
    let K := clear H Q
    ∃ V, V.Perm K.edges ∧ (
      ((((triples7 K).map (fun w=>physicalTripleMask w V)).Perm Common.model) ∧
        ∃ row∈Common.reps,(reorderedCodes H K a V).Perm row) ∨
      ((((triples7 K).map (fun w=>physicalTripleMask w V)).Perm Loose.model) ∧
        ∃ row∈Loose.reps,(reorderedCodes H K a V).Perm row)) := by
  let K := clear H Q
  obtain ⟨hK,h10,_⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  obtain ⟨U,hU,hor⟩ := actual_4444_seven_or_nineteen hH ht hm hQ hQ4 ha hFree h4 h3
  rcases hor with ⟨hT,hR,_⟩|⟨hT,hR,_⟩
  · obtain ⟨P,hP,hpt,row,hr,hW⟩ := Common.real hR
    obtain ⟨V,hV,htV,hw⟩ := actual_permuted_row (H:=H) (a:=a) hK h10 hU
      (List.Perm.of_eq hT) (List.Perm.refl _) hP hpt hW
    exact ⟨V,hV,Or.inl ⟨htV,row,hr,hw⟩⟩
  · obtain ⟨P,hP,hpt,row,hr,hW⟩ := Loose.real hR
    obtain ⟨V,hV,htV,hw⟩ := actual_permuted_row (H:=H) (a:=a) hK h10 hU
      (List.Perm.of_eq hT) (List.Perm.refl _) hP hpt hW
    exact ⟨V,hV,Or.inr ⟨htV,row,hr,hw⟩⟩
#print axioms actual_4444_relabelled
end ShanRankNineArithmetic.B51Geometry.Four4444
