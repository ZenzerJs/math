import SecondJump
namespace SecondJump
open ComponentEnvelope CrossSupply CrossCounts Capacity19 Capacity32 UniversalFourList UniversalCross UniversalCap GeneralForest GeneralForest.Tree

theorem main_deficit_budget (h : Fin 28) (hh : 2≤h.val)
    (f : LayerMap (n h.val)) (hc : covers f) (hr : ∀ c,rank (f c)≤k h.val-1)
    (m : Fin 13→Fin (n h.val)) (hm : ∀ c l,size (f c) l≤size (f c) (m c)) :
    sn cs (fun c=>k h.val-size (f c) (m c))≤h.val+1 := by
  classical
  let N := n h.val
  let K := k h.val
  let L := coef h.val
  let q (c : Fin 13) := K-size (f c) (m c)
  have hN : 0<N := by unfold N n; omega
  letI : NeZero N := ⟨by omega⟩
  have hK : 1≤K := (scalar_h h hh).1
  have hK2 : K≤109 := by unfold K k; have := h.isLt; omega
  have hn : 3*(K-1)<N-1 := (scalar_h h hh).2.1
  have hcost := (scalar_h h hh).2.2.1
  obtain ⟨v,hv⟩ := four_list_K K hK hn hcost f hc hr
  obtain ⟨p,t,htm,hts,henum,hassign,hpart,hcover⟩ := actual_assignmentK K hK f hc hr v hv
  let X := (vs N).erase v
  let A := ActiveSignature.activeColours f v
  let B := cs.filter (fun c=> !(decide (1<size (f c) (f c v))))
  let a (i : Fin 4) := size (f (t i)) (f (t i) v)-1
  let b (i : Fin 4) := counts (X.map p) i
  let g (c : Fin 13) := layerCross X p (f c)
  have hX : X.Nodup := (List.nodup_finRange N).erase _
  have Xlen : X.length=N-1 := by unfold X vs; rw [List.length_erase_of_mem (List.mem_finRange v),List.length_finRange]
  have hA : A.length=4 := by simpa [ActiveSignature.sig,A] using hv
  have hB : B.length=9 := by
    have hh := sn_filter_split cs (fun c=>decide (1<size (f c) (f c v))) (fun _=>1)
    rw [sn_const,sn_const,sn_const] at hh
    change cs.length*1=A.length*1+B.length*1 at hh
    have hlen : cs.length=13 := rfl
    omega
  have hab (i : Fin 4) : b i≤a i := by
    unfold b a
    rw [count_eq_filter,←root_size v (f (t i))]
    have hnd : (X.filter (fun w=>decide (p w=i))).Nodup := List.filter_sublist.nodup hX
    apply hnd.length_le_of_subset
    intro w hw
    have he := of_decide_eq_true (List.mem_filter.mp hw).2
    have hh := hassign w
    rw [he] at hh
    exact List.mem_filter.mpr ⟨(List.mem_filter.mp hw).1,decide_eq_true hh.symm⟩
  have hak (i : Fin 4) : a i≤K-1 := by
    unfold a
    have hs := size_bound (f (t i)) K (hr (t i)) hK (f (t i) v)
    omega
  have hbs : b 0+b 1+b 2+b 3=N-1 := by
    have hh := countsum (X.map p)
    rw [sum_fin4,List.length_map,Xlen] at hh
    exact hh
  have ha (i : Fin 4) : h.val+2≤a i := by
    have h0 := hab 0; have h1 := hab 1; have h2 := hab 2; have h3 := hab 3
    have h4 := hak 0; have h5 := hak 1; have h6 := hak 2; have h7 := hak 3
    have he : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide +revert
    unfold N n at hbs
    unfold K k at h4 h5 h6 h7
    rcases he with he|he|he|he <;> subst i <;> omega
  have hsumA (r : Fin 13→Nat) : sn A r=sn (List.finRange 4) (fun i=>r (t i)) := by
    unfold A
    rw [←henum]
    simp [sn,List.map_map,Function.comp_def]
  have ht (i : Fin 4) : 4*(g (t i)+b i*(b i-1))+L*q (t i)≤4*((K-1)*(K-2)) := by
    have hh' := throughK K hK v p i (f (t i)) (hr (t i)) (by intro w hw; have he := hassign w; rw [hw] at he; exact he.symm)
    change g (t i)+b i*(b i-1)≤a i*(a i-1)+cap (K-a i) at hh'
    have htest := scalar_through h hh ⟨a i,by have :=hak i; omega⟩ (ha i) (hak i)
    change 4*(a i*(a i-1)+cap (K-a i))+L*(K-1-a i)≤4*((K-1)*(K-2)) at htest
    have hq : q (t i)≤K-1-a i := by
      unfold q a
      have hm' := hm (t i) (f (t i) v)
      have hv' := size_pos (f (t i)) v
      omega
    have hm' := Nat.mul_le_mul_left L hq
    omega
  have hta := sn_le (List.finRange 4) _ _ (fun i _=>ht i)
  rw [sn_add,sn_mul,sn_add,sn_mul,←hsumA,←hsumA,sn_const,List.length_finRange] at hta
  change 4*(sn A g+within (X.map p))+L*sn A q≤4*(4*((K-1)*(K-2))) at hta
  have hob := sn_le B (fun c=>4*g c+L*q c) (fun _=>4*cap K)
    (fun c _=>outside_deficit h hh (f c) (hr c) X hX p (m c) (hm c))
  rw [sn_add,sn_mul,sn_mul,sn_const,hB] at hob
  have hsumall : sn cs g=sn A g+sn B g := sn_filter_split cs _ g
  have hsumq : sn cs q=sn A q+sn B q := sn_filter_split cs _ q
  have hdem : orderedCross X p≤sn cs g := hcover
  rw [hsumall,ordered_eq_cross] at hdem
  have hw := cross_within (X.map p)
  rw [List.length_map,Xlen] at hw
  have he : (N-1-1)=N-2 := by omega
  rw [he] at hw
  have hslack := (scalar_h h hh).2.2.2.1
  change 4*(4*((K-1)*(K-2))+9*cap K)=4*((N-1)*(N-2))+4*slack h.val at hslack
  have hstrict := (scalar_h h hh).2.2.2.2
  change 4*slack h.val<L*(h.val+2) at hstrict
  change sn cs q≤h.val+1
  have hmul : L*sn cs q=L*sn A q+L*sn B q := by rw [hsumq,Nat.mul_add]
  apply Classical.byContradiction
  intro hn'
  have hh' : h.val+2≤sn cs q := by omega
  have hm' := Nat.mul_le_mul_left L hh'
  omega

#print axioms main_deficit_budget
end SecondJump
