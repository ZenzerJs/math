import BBDense14U2Adapter
namespace ShanDenseSemantics.PaschU3Norm
open ShanDenseSearch

def fPairs : List Nat := [8448,4608,3072]
def withOwners (p : Nat) : List Nat := (List.range 8).map (fun i => p + 2^i)

private theorem absent_cap :
    paschPureADomain.all (fun d => fPairs.all (fun p =>
      decide (sCount ((paschSlots [d]).map (fun (k,o) =>
        (k,o.filter (fun t => !(withOwners p).contains t)))) true (fun _ => true) ≤ 2))) = true := by
  decide +kernel

theorem physical_three_owners {m v : Nat} {H D E : List Mask} (h : BBPhysical m 3 3 v H D E) :
    ∃ d, D = [d] ∧ d ∈ paschPureADomain ∧
      ∀ p ∈ fPairs, ∃ i ∈ List.range 8, p + 2^i ∈ H := by
  have hlen := h.pureCount
  have hone : D.length = 1 := by omega
  obtain ⟨d,rfl⟩ := List.length_eq_one_iff.mp hone
  have hd : d ∈ paschPureADomain := h.dSub.subset (by simp)
  refine ⟨d,rfl,hd,?_⟩
  intro p hp
  classical
  apply Classical.byContradiction
  intro hx
  have pc : Pasch25U2W0Audit.PaschCompletion H [d] E :=
    ⟨h.nodup,h.triples,h.linear,h.noFour,h.residue,h.deg,h.perm,h.pureA,h.pureF⟩
  obtain ⟨Z,fit,hper,hcnt⟩ := pc.fits
  have hf := fit.filters (fun t => !(withOwners p).contains t) (by
    intro z hz
    have htE := hper.mem_iff.mp (List.mem_map.mpr ⟨z,hz,rfl⟩)
    have htH := h.perm.mem_iff.mp (List.mem_append_right _ htE)
    cases he : (withOwners p).contains z.2 with
    | false => rfl
    | true =>
      obtain ⟨i,hi,e⟩ := List.mem_map.mp (List.contains_iff_mem.mp he)
      exact False.elim (hx ⟨i,hi,e.symm ▸ htH⟩))
  have hb := fits_count hf true (fun _ => true)
  rw [hcnt true,h.countF] at hb
  have hc := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp absent_cap d hd) p hp)
  exact (by decide : ¬ 3 ≤ 2) (Nat.le_trans hb hc)

#print axioms physical_three_owners
end ShanDenseSemantics.PaschU3Norm

