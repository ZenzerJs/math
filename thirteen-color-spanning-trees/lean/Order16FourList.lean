import ActiveSignature
import GeneralConventionalTree
namespace Order16FourList
open ComponentEnvelope ActiveSignature GeneralForest GeneralForest.Tree

/-- A finite class-size aggregate can be counted either by vertices or by buckets. -/
theorem bucket_cost {n : Nat} (f : Fin n → Fin n) (g : Nat → Nat) :
    sn (vs n) (fun v => g (size f (f v))) = sn (vs n) (fun l => size f l * g (size f l)) := by
  have hone (v : Fin n) : sn (vs n) (fun l => if f v=l then g (size f l) else 0) = g (size f (f v)) := by
    rw [sn_congr _ _ (fun l => if l=f v then g (size f (f v)) else 0) (by intro l hl; by_cases h : l=f v <;> simp [h,eq_comm])]
    have hc : ∀ (xs : List (Fin n)), sn xs (fun l => if l=f v then g (size f (f v)) else 0) = xs.count (f v) * g (size f (f v)) := by
      intro xs
      induction xs with
      | nil => simp [sn]
      | cons a l ih => by_cases h : a=f v <;> simp [sn,h] at ih ⊢ <;> rw [ih] <;> simp [Nat.add_mul] <;> omega
    rw [hc]
    unfold vs
    rw [List.Nodup.count (List.nodup_finRange _)]
    simp
  rw [sn_congr _ _ _ (fun v _ => (hone v).symm),sn_swap]
  apply sn_congr
  intro l hl
  have hc : ∀ (xs : List (Fin n)), sn xs (fun v => if f v=l then g (size f l) else 0) = sn xs (fun v=>if f v=l then 1 else 0)*g (size f l) := by
    intro xs
    induction xs with
    | nil => simp [sn]
    | cons a xs ih =>
      by_cases h : f a=l
      · simp [sn,h] at ih ⊢
        rw [ih]
        simp [Nat.add_mul] <;> omega
      · simpa [sn,h] using ih
  rw [hc,←size_eq_sn]

def cost (s : Nat) : Nat := 2*(s-1)+if 1<s then 4 else 0

theorem cost_bound (s : Nat) (hs : s≤5) : s*cost s≤15*(s-1) := by
  have h : ∀ i : Fin 6, i.val*cost i.val≤15*(i.val-1) := by decide
  exact h ⟨s,by omega⟩

theorem layer_cost_bound {n : Nat} (f : Fin n → Fin n) (hr : n-componentCount f≤4) :
    sn (vs n) (fun v=>cost (size f (f v))) ≤ 60 := by
  rw [bucket_cost]
  have hh := sn_le (vs n) (fun l=>size f l*cost (size f l)) (fun l=>15*(size f l-1))
    (fun l _=>cost_bound _ (size_bound f 5 hr (by decide) l))
  have hmul : ∀ (xs : List (Fin n)), sn xs (fun l=>15*(size f l-1)) = 15*sn xs (fun l=>size f l-1) := by
    intro xs
    induction xs with
    | nil => simp [sn]
    | cons a xs ih => simp [sn] at ih ⊢; omega
  rw [hmul] at hh
  have hi := rankIdentity f
  omega

theorem sig_len_eq (f : LayerMap n) (v : Fin n) :
    (sig f v).length = sn cs (fun c=>if 1<size (f c) (f c v) then 1 else 0) := by
  unfold sig activeColours
  rw [List.length_map,←sn_indicator]
  simp

theorem local_cost (f : LayerMap n) (v : Fin n) :
    sn cs (fun c=>cost (size (f c) (f c v))) =
      2*((fullSizes f v).sum-13)+4*(sig f v).length := by
  have h : ∀ (xs : List (Fin 13)),
      sn xs (fun c=>cost (size (f c) (f c v))) =
      2*(sn xs (fun c=>size (f c) (f c v))-xs.length)+
      4*sn xs (fun c=>if 1<size (f c) (f c v) then 1 else 0) := by
    intro xs
    induction xs with
    | nil => simp [sn]
    | cons a xs ih =>
      have hp := size_pos (f a) v
      have htail : xs.length≤sn xs (fun c=>size (f c) (f c v)) := by
        have hh := sn_le xs (fun _=>1) (fun c=>size (f c) (f c v)) (fun c _=>size_pos (f c) v)
        rw [sn_const] at hh
        simpa using hh
      by_cases hl : 1<size (f a) (f a v) <;> simp [cost,sn,hl] at ih htail ⊢ <;> omega
  rw [h,sig_len_eq]
  rfl

theorem sig_len_ge4 (f : LayerMap 16) (hc : covers f) (hr : ∀ c, 16-componentCount (f c)≤4) (v : Fin 16) :
    4≤(sig f v).length := by
  have h : ∀ (xs : List (Fin 13)), sn xs (fun c=>size (f c) (f c v)) ≤ xs.length +4*sn xs (fun c=>if 1<size (f c) (f c v) then 1 else 0) := by
    intro xs
    induction xs with
    | nil => simp [sn]
    | cons a xs ih =>
      have hs := size_bound (f a) 5 (hr a) (by decide) (f a v)
      by_cases hl : 1<size (f a) (f a v) <;> simp [sn,hl] at ih ⊢ <;> omega
  have hh := h cs
  have he : sn cs (fun c=>size (f c) (f c v)) = (fullSizes f v).sum := rfl
  rw [he,←sig_len_eq] at hh
  have hp := sumSizes_ge f hc v
  have hlen : cs.length=13 := rfl
  omega

theorem four_list (f : LayerMap 16) (hc : covers f) (hr : ∀ c, 16-componentCount (f c)≤4) :
    ∃ v : Fin 16, (sig f v).length=4 := by
  classical
  apply Classical.byContradiction
  intro hn
  have h5 (v : Fin 16) : 5≤(sig f v).length := by
    have h4 := sig_len_ge4 f hc hr v
    have hne : (sig f v).length≠4 := fun h => hn ⟨v,h⟩
    omega
  have hcost (v : Fin 16) : 50≤sn cs (fun c=>cost (size (f c) (f c v))) := by
    rw [local_cost]
    have hsum := sumSizes_ge f hc v
    have hh := h5 v
    omega
  have hlo := sn_le (vs 16) (fun _=>50) (fun v=>sn cs (fun c=>cost (size (f c) (f c v)))) (fun v _=>hcost v)
  have hhi := sn_le cs (fun c=>sn (vs 16) (fun v=>cost (size (f c) (f c v)))) (fun _=>60) (fun c _=>layer_cost_bound (f c) (hr c))
  rw [sn_swap,sn_const] at hlo
  rw [sn_const] at hhi
  have hvc : (vs 16).length=16 := rfl
  have hcc : cs.length=13 := rfl
  omega

theorem actual_colouring_four_list (colour : Colouring 16 13) (hs : SymmetricColouring colour)
    (hcap : ∀ (c : Fin 13) (R : Fin 16 → Fin 16 → Prop), GraphTree R → graphColourEdges colour c R≤4) :
    ∃ v : Fin 16, (sig (actualLayers colour) v).length=4 := by
  have hcover : covers (actualLayers colour) := by
    intro v w
    exact ⟨colour v w,components_consistent colour hs v w⟩
  have hr (c : Fin 13) : 16-componentCount (components colour c) ≤4 := by
    obtain ⟨R,hR,he⟩ := (monochromatic_tree_exact_conventional colour hs c).2
    have hh := hcap c R hR
    rw [he,←SignatureBridge.componentCount_eq_signature colour hs c] at hh
    exact hh
  exact four_list (actualLayers colour) hcover hr

#print axioms bucket_cost
#print axioms layer_cost_bound
#print axioms four_list
#print axioms actual_colouring_four_list
end Order16FourList
