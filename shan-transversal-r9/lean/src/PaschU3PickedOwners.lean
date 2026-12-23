import BBDense14U2Adapter
namespace ShanDenseSemantics.PaschU3Norm
open ShanDenseSearch
def threeMasks (i j k : Nat) : List Nat := [8448+2^i,4608+2^j,3072+2^k]

private theorem perm_of_nodup_subset_length {L R : List Nat}
    (h : L.Nodup) (sub : L ⊆ R) (he : L.length = R.length) : L.Perm R := by
  induction L generalizing R with
  | nil =>
    have e : R.length = 0 := he.symm
    obtain rfl := List.eq_nil_iff_length_eq_zero.mpr e
    exact .nil
  | cons a L ih =>
    have hm : a ∈ R := sub (by simp)
    have hp := List.perm_cons_erase hm
    apply (List.Perm.cons a ?_).trans hp.symm
    apply ih (List.nodup_cons.mp h).2
    · intro x hx
      have ne : x ≠ a := fun e => (List.nodup_cons.mp h).1 (e ▸ hx)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hx))
    · have ee := hp.length_eq
      simp only [List.length_cons] at ee he
      omega

private theorem db : paschPureADomain.all (fun d => [8448,4608,3072].all (fun p =>
    (List.range 8).all (fun i => decide (p+2^i ∉ paschPartialSeed [d]) && hasTwoOn paschF (p+2^i)))) = true := by decide +kernel

private theorem goodmask {d p i : Nat} (hd : d ∈ paschPureADomain) (hp : p ∈ [8448,4608,3072])
    (hi : i ∈ List.range 8) : p+2^i ∉ paschPartialSeed [d] ∧ hasTwoOn paschF (p+2^i) = true := by
  have hh := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp db d hd) p hp) i hi)
  exact ⟨of_decide_eq_true hh.1,hh.2⟩

/-- Any three specified physical F owners are the exact three true picks, in arbitrary order. -/
theorem picked_owners {m v d i j k : Nat} {H E : List Mask} {Z : List (Bool × Mask)}
    (h : BBPhysical m 3 3 v H [d] E) (hf : Fits (paschSlots [d]) Z)
    (hp : (Z.map Prod.snd).Perm E) (hc : pCount Z true (fun _ => true) = 3)
    (hi : i ∈ List.range 8) (hj : j ∈ List.range 8) (hk : k ∈ List.range 8)
    (hmem : threeMasks i j k ⊆ H) : (threeMasks i j k).Perm ((Z.filter Prod.fst).map Prod.snd) := by
  have sep : ∀ i ∈ paschA, i ∉ paschF := fun i ha hf => Nat.not_le_of_lt (mem_paschA.mp ha) (mem_paschF.mp hf).1
  have tags := hf.tag_property (P := fun b t => b = hasTwoOn paschF t) (slot_tag_hasTwoOn sep)
  have hd : d ∈ paschPureADomain := h.dSub.subset (by simp)
  have num : (List.range 8).all (fun i => (List.range 8).all (fun j => (List.range 8).all (fun k => decide ((threeMasks i j k).Nodup)))) = true := by decide +kernel
  have hn := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp num i hi) j hj) k hk)
  apply perm_of_nodup_subset_length hn
  · intro t ht
    have extra : t ∉ paschPartialSeed [d] ∧ hasTwoOn paschF t = true := by
      simp only [threeMasks,List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact goodmask hd (by decide : 8448 ∈ [8448,4608,3072]) hi
      · exact goodmask hd (by decide : 4608 ∈ [8448,4608,3072]) hj
      · exact goodmask hd (by decide : 3072 ∈ [8448,4608,3072]) hk
    have htE := (List.mem_append.mp (h.perm.mem_iff.mpr (hmem ht))).resolve_left extra.1
    obtain ⟨z,hz,ze⟩ := List.mem_map.mp (hp.mem_iff.mpr htE)
    have zt : z.1 = true := (tags z hz).trans (ze ▸ extra.2)
    exact List.mem_map.mpr ⟨z,List.mem_filter.mpr ⟨hz,zt⟩,ze⟩
  · change 3 = _
    rw [List.length_map,← List.countP_eq_length_filter]
    apply hc.symm.trans
    apply List.countP_congr
    intro x _
    cases x with | mk b t => cases b <;> simp

#print axioms picked_owners
end ShanDenseSemantics.PaschU3Norm
