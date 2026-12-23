import PaschW1Normalize
namespace ShanDenseSemantics.PaschW1Normalize
open ShanDenseSearch PaschU3Norm

def survivors (d : Nat) : List Mask :=
  if d=73 then [3073,3074] else [3073,3080]

private theorem checked : ([73,193] : List Nat).all (fun d => (reps d).all (fun r =>
  let pre := r :: paschPartialSeed [d]
  decide pre.Nodup && ((survivors d).contains r || !seedOK 4 pre))) = true := by decide +kernel

theorem physical_w1_four {m v : Nat} {H D E : List Mask} (h : BBPhysical m 3 1 v H D E) :
    ∃ d ∈ ([73,193] : List Nat), ∃ r ∈ survivors d, ∃ K E',
      BBPhysical m 3 1 v K [d] E' ∧ E'.filter (hasTwoOn paschF) = [r] := by
  obtain ⟨d,hd,r,hr,K,E',hp,hF⟩ := physical_w1 h
  have ht : r ∈ E'.filter (hasTwoOn paschF) := by simp [hF]
  have hrK := hp.perm.mem_iff.mp (List.mem_append_right _ (List.mem_filter.mp ht).1)
  have hs : r :: paschPartialSeed [d] ⊆ K := List.cons_subset.mpr
    ⟨hrK,fun _ hx => hp.perm.mem_iff.mp (List.mem_append_left _ hx)⟩
  have chk := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp checked d hd) r hr)
  have seed := seedOK_of_coherent (coherent_of_semantics hp.triples hp.linear hp.noFour hp.residue)
    (fun _ hmem => hs hmem) (of_decide_eq_true chk.1)
  rcases Bool.or_eq_true_iff.mp chk.2 with a | a
  · exact ⟨d,hd,r,List.contains_iff_mem.mp a,K,E',hp,hF⟩
  · rw [seed] at a
    exact Bool.noConfusion a

#print axioms physical_w1_four
end ShanDenseSemantics.PaschW1Normalize
