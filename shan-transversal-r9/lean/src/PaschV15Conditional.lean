import PaschV15Sound
import PaschU2W3Canonical

namespace ShanDenseSemantics.Pasch25U2W0Audit.Next.V15
open ShanDenseSearch Patterns
open OpenMathLab.PaschV17RepAudit

def v15Certificate : Prop :=
  ∀ r ∈ checkedLeftReps, ∀ I ∈ keptIndices, v15Possible (slotsAt I) (seed ++ r) = false

private theorem fill_length {L : List (List Mask)} {xs : List Mask} (h : Fill L xs) :
    xs.length = L.length := by
  induction h <;> simp_all

theorem bb_u2_w3_v15_excluded_of_certificate (cert : v15Certificate)
    {m : Nat} {H D E : List Mask} (h : BBPhysical m 2 3 15 H D E) : False := by
  obtain ⟨H',r,F,R,C,hc,hr,hF,hR,hRl,hC,hCt,hN,hM⟩ := bb_u2_w3_canonical h
  obtain ⟨D,hD,hFill⟩ := sidePick_coverage hR
  rw [hRl, ← numericRight_eq, fourOfSix_list] at hD
  obtain ⟨I,hI,rfl⟩ := List.mem_map.mp hD
  have hCl : C.length = 7 := by omega
  have p₀ : (F ++ (paschPartialSeed [] ++ r)).Perm ((paschPartialSeed [] ++ r) ++ F) :=
    List.perm_append_comm
  have p : (F ++ (paschPartialSeed [] ++ r ++ R ++ C)).Perm
      ((seed ++ r) ++ F ++ R ++ C) := by
    rw [numericSeed_eq]
    simpa only [List.append_assoc] using (p₀.append_right R).append_right C
  have hFl : F.length = 3 := (fill_length hF).trans (by rfl)
  have hF' : SidePick numericFSlots F := hF.toSidePick
  have hC' : SidePick OpenMathLab.PaschV17RepAudit.cross C := by
    rwa [numericCross_eq]
  have hTrue := v15Possible_sound hc hF' hFl hFill.toSidePick hRl hC' hCl
    (fun x hx => hM x (p.mem_iff.mpr hx)) (p.nodup hN)
  rw [cert r hr I hI] at hTrue
  contradiction

#print axioms bb_u2_w3_v15_excluded_of_certificate
end ShanDenseSemantics.Pasch25U2W0Audit.Next.V15
