import ShanDenseFanoMinusOrbitWitness21
import ShanDenseFanoMinusOrbitWitness22
import ShanDenseFanoMinusOrbitWitness23
import ShanDenseFanoMinusOrbitWitness33

namespace ShanDenseSemantics.FanoMinus
open ShanDenseSearch

theorem orbit_table_use (hc21 : ((prefixes 2 1).length=21 ∧ (cert6 2 1).length=21 ∧ ((prefixes 2 1).zipWith (orbitCheck 2 1) (cert6 2 1)).all id=true)) (hc22 : ((prefixes 2 2).length=126 ∧ (cert6 2 2).length=126 ∧ ((prefixes 2 2).zipWith (orbitCheck 2 2) (cert6 2 2)).all id=true)) (hc23 : ((prefixes 2 3).length=210 ∧ (cert6 2 3).length=210 ∧ ((prefixes 2 3).zipWith (orbitCheck 2 3) (cert6 2 3)).all id=true)) (hc33 : ((prefixes 3 3).length=210 ∧ (cert6 3 3).length=210 ∧ ((prefixes 3 3).zipWith (orbitCheck 3 3) (cert6 3 3)).all id=true)) {u w : Nat} {W : List Mask} (hW : W ∈ prefixes u w)
    (hProfile : (u=2∧w=1) ∨ (u=2∧w=2) ∨ (u=2∧w=3) ∨ (u=3∧w=3)) :
    ∃ B ∈ reps6 u w, ∃ f : Label → Label, Function.Injective f ∧ Function.Surjective f ∧
      ((sixSeed u).map (renameMask f)).Perm (sixSeed u) ∧
      (W.map (renameMask f)).Perm B ∧ (∀ p : Label, (f p).val < 7 ↔ p.val < 7) := by
  have hC : (prefixes u w).length=(cert6 u w).length ∧
      ((prefixes u w).zipWith (orbitCheck u w) (cert6 u w)).all id=true := by
    rcases hProfile with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨hc21.1.trans hc21.2.1.symm,hc21.2.2⟩
    · exact ⟨hc22.1.trans hc22.2.1.symm,hc22.2.2⟩
    · exact ⟨hc23.1.trans hc23.2.1.symm,hc23.2.2⟩
    · exact ⟨hc33.1.trans hc33.2.1.symm,hc33.2.2⟩
  obtain ⟨Q,_,ht⟩ := zipAll_extract _ _ _ hC.1 hC.2 hW
  cases h : (reps6 u w)[Q.2]? with
  | none => simp [orbitCheck,h] at ht
  | some B =>
      unfold orbitCheck at ht
      rw [h] at ht
      have h₀ := (Bool.and_eq_true_iff.mp ht).1
      have h₁ := (Bool.and_eq_true_iff.mp h₀).1
      have h₂ := (Bool.and_eq_true_iff.mp h₁).1
      have hSeed := (Bool.and_eq_true_iff.mp h₁).2
      have hResid := (Bool.and_eq_true_iff.mp h₀).2
      have hSide := (Bool.and_eq_true_iff.mp ht).2
      have hL : Q.1.Nodup ∧ Q.1.length=14 := of_decide_eq_true h₂
      obtain ⟨hi,hs⟩ := rowPerm_bijection hL.2 hL.1
      have hm := List.getElem?_eq_some_iff.mp h
      refine ⟨B,List.mem_iff_getElem.mpr ⟨Q.2,hm.1,hm.2⟩,rowPerm Q.1,hi,hs,List.isPerm_iff.mp hSeed,
        List.isPerm_iff.mp hResid,?_⟩
      intro p
      exact of_decide_eq_true (List.all_eq_true.mp hSide p (List.mem_finRange p))


theorem orbitCoverCertified : OrbitCover := fun hW hProfile => orbit_table_use orbit_21 orbit_22 orbit_23 orbit_33 hW hProfile
#print axioms orbitCoverCertified
end ShanDenseSemantics.FanoMinus
