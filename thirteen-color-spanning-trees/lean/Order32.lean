import Reduction29
namespace Order32
open ComponentEnvelope ActiveSignature GeneralForest GeneralForest.Tree CrossCounts CrossSupply Order16FourList

def cost32 (s : Nat) : Nat := (s-1)+if 1<s then 9 else 0

theorem cost32_bound (s : Nat) (hs : s≤10) : s*cost32 s≤20*(s-1) := by
  exact (show ∀ i : Fin 11,i.val*cost32 i.val≤20*(i.val-1) from by decide) ⟨s,by omega⟩

theorem layer_cost32 {n : Nat} (f : Fin n→Fin n) (hr : n-componentCount f≤9) :
    sn (vs n) (fun v=>cost32 (size f (f v)))≤180 := by
  rw [bucket_cost]
  have hh := sn_le (vs n) _ _ (fun l _=>cost32_bound _ (size_bound f 10 hr (by decide) l))
  rw [sn_mul] at hh
  have hi := rankIdentity f
  omega

theorem local_cost32 (f : LayerMap n) (v : Fin n) :
    sn cs (fun c=>cost32 (size (f c) (f c v))) =
      ((fullSizes f v).sum-13)+9*(sig f v).length := by
  have h : ∀ (xs : List (Fin 13)), sn xs (fun c=>cost32 (size (f c) (f c v))) =
      (sn xs (fun c=>size (f c) (f c v))-xs.length)+
      9*sn xs (fun c=>if 1<size (f c) (f c v) then 1 else 0) := by
    intro xs
    induction xs with
    | nil => simp [sn]
    | cons a xs ih =>
      have hp := size_pos (f a) v
      have htail : xs.length≤sn xs (fun c=>size (f c) (f c v)) := by
        have hh := sn_le xs (fun _=>1) (fun c=>size (f c) (f c v)) (fun c _=>size_pos (f c) v)
        rw [sn_const] at hh; simpa using hh
      by_cases hl : 1<size (f a) (f a v) <;> simp [cost32,sn,hl] at ih htail ⊢ <;> omega
  rw [h,sig_len_eq]
  rfl

theorem sig_len_ge4_32 (f : LayerMap 32) (hc : covers f) (hr : ∀ c,32-componentCount (f c)≤9) (v : Fin 32) :
    4≤(sig f v).length := by
  have h : ∀ (xs : List (Fin 13)), sn xs (fun c=>size (f c) (f c v)) ≤ xs.length +9*sn xs (fun c=>if 1<size (f c) (f c v) then 1 else 0) := by
    intro xs
    induction xs with
    | nil => simp [sn]
    | cons a xs ih =>
      have hs := size_bound (f a) 10 (hr a) (by decide) (f a v)
      by_cases hl : 1<size (f a) (f a v) <;> simp [sn,hl] at ih ⊢ <;> omega
  have hh := h cs
  have he : sn cs (fun c=>size (f c) (f c v)) = (fullSizes f v).sum := rfl
  rw [he,←sig_len_eq] at hh
  have hp := sumSizes_ge f hc v
  have hlen : cs.length=13 := rfl
  omega

theorem four_list32 (f : LayerMap 32) (hc : covers f) (hr : ∀ c,32-componentCount (f c)≤9) :
    ∃ v : Fin 32, (sig f v).length=4 := by
  classical
  apply Classical.byContradiction
  intro hn
  have h5 (v : Fin 32) : 5≤(sig f v).length := by
    have h4 := sig_len_ge4_32 f hc hr v
    have hne : (sig f v).length≠4 := fun h => hn ⟨v,h⟩
    omega
  have hcost (v : Fin 32) : 76≤sn cs (fun c=>cost32 (size (f c) (f c v))) := by
    rw [local_cost32]
    have hsum := sumSizes_ge f hc v
    have hh := h5 v
    omega
  have hlo := sn_le (vs 32) (fun _=>76) (fun v=>sn cs (fun c=>cost32 (size (f c) (f c v)))) (fun v _=>hcost v)
  have hhi := sn_le cs (fun c=>sn (vs 32) (fun v=>cost32 (size (f c) (f c v)))) (fun _=>180) (fun c _=>layer_cost32 (f c) (hr c))
  rw [sn_swap,sn_const] at hlo
  rw [sn_const] at hhi
  have hvc : (vs 32).length=32 := rfl
  have hcc : cs.length=13 := rfl
  omega

theorem actual_assignment32 (f : LayerMap 32) (hc : covers f) (hr : ∀ c,32-GeneralForest.componentCount (f c)≤9)
    (v : Fin 32) (hfour : (ActiveSignature.sig f v).length=4) :
    ∃ (p : Fin 32→Fin 4) (t : Fin 4→Fin 13),
      let X := (vs 32).erase v
      (∀ i, t i ∈ ActiveSignature.activeColours f v) ∧
      (∀ c∈ActiveSignature.activeColours f v, ∃ i, t i=c) ∧
      (List.finRange 4).map t=ActiveSignature.activeColours f v ∧
      (∀ w, f (t (p w)) v=f (t (p w)) w) ∧
      (∀ i, counts (X.map p) i≤9) ∧
      orderedCross X p≤sn cs (fun c=>sn (vs 32) (fun l=>orderedCross (bucketsOn X (f c) l) p)) := by
  classical
  let A := ActiveSignature.activeColours f v
  have hA : A.length=4 := by
    simpa [ActiveSignature.sig,A] using hfour
  let t (i : Fin 4) := A.get ⟨i.val,by omega⟩
  have htm (i : Fin 4) : t i∈A := List.get_mem _ _
  have hts (c : Fin 13) (hm : c∈A) : ∃ i, t i=c := by
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hm
    exact ⟨⟨i.val,by omega⟩,hi⟩
  have henum : (List.finRange 4).map t=A := by
    apply List.ext_getElem
    · simp [hA]
    · intro i hi hj
      rw [List.getElem_map,List.getElem_finRange]
      rfl
  have hp (w : Fin 32) : ∃ i, f (t i) v=f (t i) w := by
    by_cases hw : w=v
    · subst w; exact ⟨0,rfl⟩
    · obtain ⟨l,hv,hw'⟩ := ActiveSignature.pair_sig f hc v w (Ne.symm hw)
      have h1 := (ActiveSignature.sig_mem f v l.1 l.2).mp hv
      have h2 := (ActiveSignature.sig_mem f w l.1 l.2).mp hw'
      have hm : l.1∈A := List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true h1.2⟩
      obtain ⟨i,hi⟩ := hts l.1 hm
      exact ⟨i,by rw [hi,←h1.1,←h2.1]⟩
  let p := fun w=>Classical.choose (hp w)
  have hps (w : Fin 32) := Classical.choose_spec (hp w)
  let X := (vs 32).erase v
  have hX : X.length=31 := by
    unfold X vs
    rw [List.length_erase_of_mem (List.mem_finRange v),List.length_finRange]
  have hnX : X.Nodup := (List.nodup_finRange 32).erase _
  have hvX : v∉X := by
    unfold X vs
    rw [List.Nodup.erase_eq_filter (List.nodup_finRange _)]
    simp
  have hpart (i : Fin 4) : counts (X.map p) i≤9 := by
    rw [count_eq_filter]
    let Y := X.filter (fun w=>decide (p w=i))
    let B := GeneralForest.bucket (f (t i)) (f (t i) v)
    have hnd : (v::Y).Nodup := List.nodup_cons.mpr ⟨fun hm=>hvX (List.mem_filter.mp hm).1,List.filter_sublist.nodup hnX⟩
    have hsub : v::Y ⊆ B := by
      intro w hw
      rcases List.mem_cons.mp hw with hw|hw
      · subst w; simp [B,GeneralForest.bucket]
      · have he : p w=i := of_decide_eq_true (List.mem_filter.mp hw).2
        have hh : f (t (p w)) v=f (t (p w)) w := hps w
        rw [he] at hh
        simp [B,GeneralForest.bucket,hh]
    have hsize := hnd.length_le_of_subset hsub
    have hc' := size_bound (f (t i)) 10 (hr (t i)) (by decide) (f (t i) v)
    change Y.length+1≤size (f (t i)) (f (t i) v) at hsize
    exact Nat.le_trans (show Y.length≤9 by omega) (Nat.le_refl _)
  exact ⟨p,t,htm,hts,henum,hps,hpart,demand_covered X p f hc⟩

#print axioms actual_assignment32
#print axioms four_list32
end Order32
