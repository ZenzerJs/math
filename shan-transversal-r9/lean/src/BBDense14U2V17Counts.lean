import BBDense14U2Adapter

namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch

theorem restCap17 :
  sCount ((paschSlots []).map fun (k,o) =>
    (k,o.filter (admissible 4 (paschPartialSeed [])))) false inRest = 9 := by decide +kernel

theorem bb_u2_v17_exact_counts {m w : Nat} {H D E : List Mask}
    (h : BBPhysical m 2 w 17 H D E) :
    D = [] ∧ ∃ Z, Fits (paschSlots []) Z ∧ (Z.map Prod.snd).Perm E ∧
      pCount Z false inLeft = 4 ∧ pCount Z false inRight = 4 ∧
      pCount Z false inRest = 9 ∧
      (∀ e ∈ paschPartialSeed [] ++ Z.map Prod.snd, e ∈ H) ∧
      (paschPartialSeed [] ++ Z.map Prod.snd).Nodup := by
  have hLen := h.pureCount
  have h0 : D.length = 0 := by omega
  obtain rfl : D = [] := List.eq_nil_iff_length_eq_zero.mpr h0
  have hp : PaschCompletion H [] E :=
    ⟨h.nodup,h.triples,h.linear,h.noFour,h.residue,h.deg,h.perm,h.pureA,h.pureF⟩
  have hv := h.countA
  obtain ⟨Z,hFit,hPerm,hCount⟩ := hp.fits
  obtain ⟨hn,htr,hl,hno,hcap,_,hpm,_,_⟩ := hp
  have coh := coherent_of_semantics htr hl hno hcap
  have perm := (hPerm.append_left (paschPartialSeed [])).trans hpm
  have hm : ∀ e ∈ paschPartialSeed [] ++ Z.map Prod.snd, e ∈ H := fun _ he => perm.mem_iff.mp he
  have nod := perm.symm.nodup hn
  have hL := Nat.le_trans (maxBlock_sound coh inLeft hFit _ hm nod) groupLeft_bound
  have hR := Nat.le_trans (maxBlock_sound coh inRight hFit _ hm nod) groupRight_bound
  have filt := hFit.filters (admissible 4 (paschPartialSeed []))
    (fun z hz => extension_admissible_of_full coh hm nod (List.mem_map.mpr ⟨z,hz,rfl⟩))
  have hRest := fits_count filt false inRest
  rw [restCap17] at hRest
  have hc := pCount_three_cover Z
  have hT := hCount false
  rw [hv] at hT
  refine ⟨rfl, Z, hFit, hPerm, ?_, ?_, ?_, hm, nod⟩ <;> omega

#print axioms bb_u2_v17_exact_counts
end ShanDenseSemantics.Pasch25U2W0Audit
