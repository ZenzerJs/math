import UniversalCap
namespace UniversalFourList
open ComponentEnvelope ActiveSignature GeneralForest CrossCounts CrossSupply Order16FourList

def costK (k s : Nat) : Nat := (s-1)+if 1<s then k-1 else 0

theorem costK_bound (k s : Nat) (hk : 1≤k) (hs : s≤k) : s*costK k s≤(2*k)*(s-1) := by
  unfold costK
  by_cases h:1<s
  · simp only [h,ite_true]
    let a:=s-2
    let b:=k-s
    have h1 : s=a+2 := by omega
    have h2 : k=a+b+2 := by omega
    have h3 : s-1=a+1 := by omega
    have h4 : k-1=a+b+1 := by omega
    rw [h3,h4,h1,h2]
    simp [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] <;> have he : b*(2*a)=2*(b*a) := by rw [←Nat.mul_assoc,Nat.mul_comm b 2,Nat.mul_assoc]
    omega
  · simp [h]
    have h0 : s-1=0 := by omega
    simp [h0]

theorem layer_costK {n : Nat} (k : Nat) (hk : 1≤k) (f : Fin n→Fin n) (hr : n-componentCount f≤k-1) :
    sn (vs n) (fun v=>costK k (size f (f v)))≤(2*k)*(k-1) := by
  rw [bucket_cost]
  have hh := sn_le (vs n) _ _ (fun l _=>costK_bound k _ hk (size_bound f k hr hk l))
  rw [sn_mul,Capacity19.rank_sum] at hh
  exact Nat.le_trans hh (Nat.mul_le_mul_left _ hr)

variable {n : Nat}
theorem local_costK (k : Nat) (f : LayerMap n) (v : Fin n) :
    sn cs (fun c=>costK k (size (f c) (f c v))) =
      ((fullSizes f v).sum-13)+(k-1)*(sig f v).length := by
  have h : ∀ (xs : List (Fin 13)), sn xs (fun c=>costK k (size (f c) (f c v))) =
      (sn xs (fun c=>size (f c) (f c v))-xs.length)+
      (k-1)*sn xs (fun c=>if 1<size (f c) (f c v) then 1 else 0) := by
    intro xs
    induction xs with
    | nil => simp [sn]
    | cons a xs ih =>
      have hp := size_pos (f a) v
      have htail : xs.length≤sn xs (fun c=>size (f c) (f c v)) := by
        have hh := sn_le xs (fun _=>1) (fun c=>size (f c) (f c v)) (fun c _=>size_pos (f c) v)
        rw [sn_const] at hh; simpa using hh
      by_cases hl : 1<size (f a) (f a v) <;> simp [costK,sn,hl,Nat.mul_add] at ih htail ⊢ <;> omega
  rw [h,sig_len_eq]
  rfl

theorem sig_len_ge4_K (k : Nat) (hk : 1≤k) (hn : 3*(k-1)<n-1) (f : LayerMap n) (hc : covers f)
    (hr : ∀ c,n-componentCount (f c)≤k-1) (v : Fin n) : 4≤(sig f v).length := by
  have h : ∀ (xs : List (Fin 13)), sn xs (fun c=>size (f c) (f c v)) ≤ xs.length +(k-1)*sn xs (fun c=>if 1<size (f c) (f c v) then 1 else 0) := by
    intro xs
    induction xs with
    | nil => simp [sn]
    | cons a xs ih =>
      have hs := size_bound (f a) k (hr a) hk (f a v)
      by_cases hl : 1<size (f a) (f a v) <;> simp [sn,hl,Nat.mul_add] at ih ⊢ <;> omega
  have hh := h cs
  have he : sn cs (fun c=>size (f c) (f c v)) = (fullSizes f v).sum := rfl
  rw [he,←sig_len_eq] at hh
  have hp := sumSizes_ge f hc v
  have hlen : cs.length=13 := rfl
  by_cases h4:4≤(sig f v).length
  · exact h4
  · have hm := Nat.mul_le_mul_left (k-1) (show (sig f v).length≤3 by omega)
    rw [Nat.mul_comm (k-1) 3] at hm
    omega

theorem four_list_K (k : Nat) (hk : 1≤k) (hn : 3*(k-1)<n-1)
    (hcost : 13*((2*k)*(k-1))<n*((n-1)+5*(k-1)))
    (f : LayerMap n) (hc : covers f) (hr : ∀ c,n-componentCount (f c)≤k-1) :
    ∃ v : Fin n,(sig f v).length=4 := by
  classical
  apply Classical.byContradiction
  intro hnot
  have h5 (v : Fin n) : 5≤(sig f v).length := by
    have h4 := sig_len_ge4_K k hk hn f hc hr v
    have hne : (sig f v).length≠4 := fun h=>hnot ⟨v,h⟩
    omega
  have hlo : ∀ v : Fin n,(n-1)+5*(k-1)≤sn cs (fun c=>costK k (size (f c) (f c v))) := by
    intro v
    rw [local_costK]
    have hh := sumSizes_ge f hc v
    have hmul := Nat.mul_le_mul_left (k-1) (h5 v)
    rw [Nat.mul_comm (k-1) 5] at hmul
    omega
  have h1 := sn_le (vs n) (fun _=>(n-1)+5*(k-1)) (fun v=>sn cs (fun c=>costK k (size (f c) (f c v)))) (fun v _=>hlo v)
  have h2 := sn_le cs (fun c=>sn (vs n) (fun v=>costK k (size (f c) (f c v)))) (fun _=>(2*k)*(k-1)) (fun c _=>layer_costK k hk (f c) (hr c))
  rw [sn_swap,sn_const] at h1
  rw [sn_const] at h2
  have hlen : (vs n).length=n := List.length_finRange
  have hcc : cs.length=13 := rfl
  rw [hlen] at h1
  rw [hcc] at h2
  omega

theorem actual_assignmentK (k : Nat) (hk : 1≤k) (f : LayerMap n) (hc : covers f) (hr : ∀ c,n-GeneralForest.componentCount (f c)≤k-1)
    (v : Fin n) (hfour : (ActiveSignature.sig f v).length=4) :
    ∃ (p : Fin n→Fin 4) (t : Fin 4→Fin 13),
      let X := (vs n).erase v
      (∀ i, t i ∈ ActiveSignature.activeColours f v) ∧
      (∀ c∈ActiveSignature.activeColours f v, ∃ i, t i=c) ∧
      (List.finRange 4).map t=ActiveSignature.activeColours f v ∧
      (∀ w, f (t (p w)) v=f (t (p w)) w) ∧
      (∀ i, counts (X.map p) i≤k-1) ∧
      orderedCross X p≤sn cs (fun c=>sn (vs n) (fun l=>orderedCross (bucketsOn X (f c) l) p)) := by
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
  have hp (w : Fin n) : ∃ i, f (t i) v=f (t i) w := by
    by_cases hw : w=v
    · subst w; exact ⟨0,rfl⟩
    · obtain ⟨l,hv,hw'⟩ := ActiveSignature.pair_sig f hc v w (Ne.symm hw)
      have h1 := (ActiveSignature.sig_mem f v l.1 l.2).mp hv
      have h2 := (ActiveSignature.sig_mem f w l.1 l.2).mp hw'
      have hm : l.1∈A := List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true h1.2⟩
      obtain ⟨i,hi⟩ := hts l.1 hm
      exact ⟨i,by rw [hi,←h1.1,←h2.1]⟩
  let p := fun w=>Classical.choose (hp w)
  have hps (w : Fin n) := Classical.choose_spec (hp w)
  let X := (vs n).erase v
  have hX : X.length=n-1 := by
    unfold X vs
    rw [List.length_erase_of_mem (List.mem_finRange v),List.length_finRange]
  have hnX : X.Nodup := (List.nodup_finRange n).erase _
  have hvX : v∉X := by
    unfold X vs
    rw [List.Nodup.erase_eq_filter (List.nodup_finRange _)]
    simp
  have hpart (i : Fin 4) : counts (X.map p) i≤k-1 := by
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
    have hc' := size_bound (f (t i)) k (hr (t i)) hk (f (t i) v)
    change Y.length+1≤size (f (t i)) (f (t i) v) at hsize
    exact Nat.le_trans (show Y.length≤k-1 by omega) (Nat.le_refl _)
  exact ⟨p,t,htm,hts,henum,hps,hpart,demand_covered X p f hc⟩


#print axioms actual_assignmentK
#print axioms costK_bound
#print axioms four_list_K
end UniversalFourList
