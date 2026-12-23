import PJ25U3W3_ShanDensePasch25U3W3Seed193Top
import PJ25U3W3_ShanDensePasch25U3W3Seed73Top

namespace ShanDenseSemantics.PJ25U3W3
open FanoMinus (rowPerm rowPerm_bijection zipAll_extract)

private def p25U3W3SeedOrbitRow (d : Mask) (w : Mask × List Label) : Bool :=
  let f := rowPerm w.2
  decide (w.1 = 73 ∨ w.1 = 193) &&
  decide (w.2.Nodup ∧ w.2.length = 14) &&
  (basePasch.map (renameMask f)).isPerm basePasch &&
  (renameMask f d == w.1) &&
  (List.finRange 14).all (fun i => decide ((f i).val < 8 ↔ i.val < 8))

private def p25U3W3SeedOrbitTable : List (Mask × List Label) := [
  (73,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (73,[1,0,2,3,4,5,6,7,8,9,10,11,12,13]),
  (73,[1,2,0,3,4,5,6,7,8,9,10,11,12,13]),
  (73,[0,1,2,4,3,5,6,7,8,9,10,11,12,13]),
  (73,[1,0,2,4,3,5,6,7,8,9,10,11,12,13]),
  (73,[1,2,0,4,3,5,6,7,8,9,10,11,12,13]),
  (73,[0,1,2,4,5,3,6,7,8,9,10,11,12,13]),
  (73,[1,0,2,4,5,3,6,7,8,9,10,11,12,13]),
  (73,[1,2,0,4,5,3,6,7,8,9,10,11,12,13]),
  (73,[0,1,2,3,4,5,7,6,8,9,10,11,12,13]),
  (73,[1,0,2,3,4,5,7,6,8,9,10,11,12,13]),
  (73,[1,2,0,3,4,5,7,6,8,9,10,11,12,13]),
  (73,[0,1,2,4,3,5,7,6,8,9,10,11,12,13]),
  (73,[1,0,2,4,3,5,7,6,8,9,10,11,12,13]),
  (73,[1,2,0,4,3,5,7,6,8,9,10,11,12,13]),
  (73,[0,1,2,4,5,3,7,6,8,9,10,11,12,13]),
  (73,[1,0,2,4,5,3,7,6,8,9,10,11,12,13]),
  (73,[1,2,0,4,5,3,7,6,8,9,10,11,12,13]),
  (193,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (193,[1,0,2,3,4,5,6,7,8,9,10,11,12,13]),
  (193,[1,2,0,3,4,5,6,7,8,9,10,11,12,13]),
  (193,[3,4,5,0,1,2,6,7,8,9,10,11,12,13]),
  (193,[3,4,5,1,0,2,6,7,8,9,10,11,12,13]),
  (193,[3,4,5,1,2,0,6,7,8,9,10,11,12,13])
]

private theorem p25U3W3SeedOrbitTableLength : paschPureADomain.length = p25U3W3SeedOrbitTable.length := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem p25U3W3SeedOrbitChecked :
    (paschPureADomain.zipWith p25U3W3SeedOrbitRow p25U3W3SeedOrbitTable).all id = true := by
  decide +kernel

theorem p25U3W3SeedOrbit {d : Mask} (hd : d ∈ paschPureADomain) :
    ∃ r, (r = 73 ∨ r = 193) ∧ ∃ f : Label → Label, Function.Injective f ∧ Function.Surjective f ∧
      (basePasch.map (renameMask f)).Perm basePasch ∧
      ([d].map (renameMask f)).Perm [r] ∧
      (∀ i : Label, (f i).val < 8 ↔ i.val < 8) := by
  obtain ⟨c,_,h⟩ := zipAll_extract _ _ _ p25U3W3SeedOrbitTableLength p25U3W3SeedOrbitChecked hd
  unfold p25U3W3SeedOrbitRow at h
  obtain ⟨h0,hSide⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h1,hImg⟩ := Bool.and_eq_true_iff.mp h0
  obtain ⟨h2,hBase⟩ := Bool.and_eq_true_iff.mp h1
  obtain ⟨hR,hG⟩ := Bool.and_eq_true_iff.mp h2
  have hLG : c.2.Nodup ∧ c.2.length = 14 := of_decide_eq_true hG
  obtain ⟨hi,hs⟩ := rowPerm_bijection hLG.2 hLG.1
  refine ⟨c.1,of_decide_eq_true hR,rowPerm c.2,hi,hs,List.isPerm_iff.mp hBase,?_,?_⟩
  · have he := eq_of_beq hImg
    simpa only [List.map_cons,List.map_nil,he] using (List.Perm.refl [c.1])
  · intro i
    exact of_decide_eq_true (List.all_eq_true.mp hSide i (List.mem_finRange i))

/-- Physical exclusion of the exact signed Pasch profile (m,u,w,v)=(25,3,3,15). -/
theorem PaschCompletion.profile25_u3_w3 {H D E : List Mask}
    (h : PaschCompletion H D E) (hSub : D.Sublist paschPureADomain) (hLen : D.length = 1)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15) : False := by
  obtain ⟨d,rfl⟩ : ∃ d, D = [d] := by
    cases D with
    | nil => simp at hLen
    | cons d tail =>
      cases tail with
      | nil => exact ⟨d,rfl⟩
      | cons e xs => simp at hLen
  have hd : d ∈ paschPureADomain := hSub.subset (by simp)
  obtain ⟨R,hR,f,hi,hs,hBase,hDmap,hSide⟩ := p25U3W3SeedOrbit hd
  have hActual := h.rename hi hs hBase hDmap hSide
  have hCounts (b : Bool) : (E.map (renameMask f)).countP (fun t => hasTwoOn paschF t == b) =
      E.countP (fun t => hasTwoOn paschF t == b) := by
    simp only [List.countP_map,Function.comp_def,paschRename_hasTwo hi hs hSide]
  have hw' := (hCounts true).trans hw
  have hv' := (hCounts false).trans hv
  rcases hR with rfl|rfl
  · exact hActual.no25U3W3Seed73 hw' hv'
  · exact hActual.no25U3W3Seed193 hw' hv'

#print axioms p25U3W3SeedOrbit
#print axioms PaschCompletion.profile25_u3_w3
end ShanDenseSemantics.PJ25U3W3
