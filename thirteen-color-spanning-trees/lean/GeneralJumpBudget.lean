import GeneralJumpScalar
namespace GeneralJumpScalar
open ComponentEnvelope CrossSupply CrossCounts Capacity19 Capacity32 UniversalFourList UniversalCross UniversalCap GeneralForest

variable {N : Nat}

theorem outside_charge_layer (h K : Nat) (hh : 5≤h) (hk : 4*h≤K) (hcase : 8≤h ∨ 4*h+3≤K)
    (f : Fin N→Fin N) [NeZero N] (hr : rank f≤K-1) (X : List (Fin N)) (hX : X.Nodup)
    (p : Fin N→Fin 4) (m : Fin N) (hm : ∀ l,size f l≤size f m) :
    4*layerCross X p f+charge h (K-size f m)≤4*cap K := by
  let S := size f m
  let q := K-S
  have hK : 1≤K := by omega
  have hS : S≤K := size_bound f K hr hK m
  have hSpos : 1≤S := SecondJump.main_positive f m hm
  have hq : q≤K-1 := by unfold q; omega
  have hKS : K-q=S := by unfold q; omega
  apply outside_charge h K q _ hh hk hcase hq (general_capK K hK X hX p f hr)
  · rw [hKS]
    have hrem := remainder_capK X hX p f m
    change sn (vs N) (fun l=>if l=m then 0 else orderedCross (bucketsOn X f l) p)≤cap (rank f-(S-1)+1) at hrem
    have hmono := cap_monotone (rank f-(S-1)+1) (q+1) (by unfold q; omega)
    have hbuck := bucket_capK X hX p f m
    change orderedCross (bucketsOn X f m) p≤cap (S-1+1) at hbuck
    rw [show S-1+1=S by omega] at hbuck
    have hs : layerCross X p f=orderedCross (bucketsOn X f m) p+sn (vs N) (fun l=>if l=m then 0 else orderedCross (bucketsOn X f l) p) := sn_split _ _
    omega
  · rw [hKS]
    have hl (l : Fin N) : 4*orderedCross (bucketsOn X f l) p≤(3*S+4)*(size f l-1) := by
      have h1 := bucket_capK X hX p f l
      have hsz := hm l
      have h2 := cap_linear (size f l)
      have h3 := Nat.mul_le_mul_right (size f l-1) (show 3*size f l+4≤3*S+4 by omega)
      omega
    have hs := sn_le (vs N) _ _ (fun l _=>hl l)
    rw [sn_mul,sn_mul,rank_sum] at hs
    change 4*layerCross X p f≤(3*S+4)*rank f at hs
    exact Nat.le_trans hs (Nat.mul_le_mul_left (3*S+4) hr)

theorem charge_to_deficit (h : Nat) (hh : 5≤h) (q : Fin 13→Nat)
    (hcharge : sn cs (fun c=>charge h (q c))≤4*slack h) :
    sn cs q<h := by
  have hbound (c : Fin 13) : charge h (q c)≤4*slack h := by
    have hs := member_le_sum (cs.map (fun c=>charge h (q c))) (charge h (q c))
      (List.mem_map.mpr ⟨c,List.mem_finRange _,rfl⟩)
    change charge h (q c)≤sn cs (fun c=>charge h (q c)) at hs
    omega
  have he (c : Fin 13) : charge h (q c)=16*h*q c := by
    have hb := hbound c
    unfold charge at hb ⊢
    by_cases he : 16*h*q c≤4*slack h+1
    · exact Nat.min_eq_left he
    · have hmin := Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge he))
      rw [hmin] at hb; omega
  rw [sn_congr _ _ _ (fun c _=>he c),sn_mul] at hcharge
  apply Classical.byContradiction
  intro hn
  have hm := Nat.mul_le_mul_left (16*h) (Nat.le_of_not_gt hn)
  have h1 : 4*slack h=12*h*h := by unfold slack; grind
  rw [h1] at hcharge
  have hp := Nat.mul_le_mul_right h (show 1≤h by omega)
  rw [Nat.one_mul] at hp
  have he : 16*h*h=12*h*h+4*(h*h) := by grind
  omega

theorem main_budget (h N K : Nat) [NeZero N] (hh : 5≤h) (hk : 4*h≤K) (hcase : 8≤h ∨ 4*h+3≤K)
    (hN : h+2+3*(K-1)≤N-1)
    (hku : K-1-(N-1-3*(K-1))≤3*h-1)
    (hcost : 13*((2*K)*(K-1))<N*((N-1)+5*(K-1)))
    (hslack : 4*(4*((K-1)*(K-2))+9*cap K)≤4*((N-1)*(N-2))+4*slack h)
    (f : LayerMap N) (hc : covers f) (hr : ∀ c,rank (f c)≤K-1)
    (m : Fin 13→Fin N) (hm : ∀ c l,size (f c) l≤size (f c) (m c)) :
    sn cs (fun c=>K-size (f c) (m c))<h := by
  classical
  let q (c : Fin 13) := K-size (f c) (m c)
  have hK : 1≤K := by omega
  have hn : 3*(K-1)<N-1 := by omega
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
  have haStrong (i : Fin 4) : N-1-3*(K-1)≤a i := by
    have h0 := hab 0; have h1 := hab 1; have h2 := hab 2; have h3 := hab 3
    have h4 := hak 0; have h5 := hak 1; have h6 := hak 2; have h7 := hak 3
    have he : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide +revert
    rcases he with he|he|he|he <;> subst i <;> omega
  have ha (i : Fin 4) : h+2≤a i := by have := haStrong i; omega
  have hsumA (r : Fin 13→Nat) : sn A r=sn (List.finRange 4) (fun i=>r (t i)) := by
    unfold A
    rw [←henum]
    simp [sn,List.map_map,Function.comp_def]
  have ht (i : Fin 4) : 4*(g (t i)+b i*(b i-1))+charge h (q (t i))≤4*((K-1)*(K-2)) := by
    have hh' := throughK K hK v p i (f (t i)) (hr (t i)) (by intro w hw; have he := hassign w; rw [hw] at he; exact he.symm)
    change g (t i)+b i*(b i-1)≤a i*(a i-1)+cap (K-a i) at hh'
    have hq : q (t i)≤K-1-a i := by
      unfold q a
      have hm' := hm (t i) (f (t i) v)
      have hv' := size_pos (f (t i)) v
      omega
    exact through_charge h K (a i) _ _ hh hk (ha i) (hak i) (by have := haStrong i; omega) hq hh'
  have hta := sn_le (List.finRange 4) _ _ (fun i _=>ht i)
  rw [sn_add,sn_mul,sn_add,←hsumA,←hsumA (fun c=>charge h (q c)),sn_const,List.length_finRange] at hta
  change 4*(sn A g+within (X.map p))+sn A (fun c=>charge h (q c))≤4*(4*((K-1)*(K-2))) at hta
  have hob := sn_le B (fun c=>4*g c+charge h (q c)) (fun _=>4*cap K)
    (fun c _=>outside_charge_layer h K hh hk hcase (f c) (hr c) X hX p (m c) (hm c))
  rw [sn_add,sn_mul,sn_const,hB] at hob
  have hsumall : sn cs g=sn A g+sn B g := sn_filter_split cs _ g
  have hsumq : sn cs (fun c=>charge h (q c))=sn A (fun c=>charge h (q c))+sn B (fun c=>charge h (q c)) := sn_filter_split cs _ _
  have hdem : orderedCross X p≤sn cs g := hcover
  rw [hsumall,ordered_eq_cross] at hdem
  have hw := cross_within (X.map p)
  rw [List.length_map,Xlen] at hw
  rw [show N-1-1=N-2 by omega] at hw
  change sn cs q<h
  apply charge_to_deficit h hh q
  omega

theorem all_main_degree (h N K : Nat) [NeZero N] (hh : 5≤h) (hk : 4*h≤K)
    (hN : h+2+3*(K-1)≤N-1)
    (f : LayerMap N) (hc : covers f) (hr : ∀ c,rank (f c)≤K-1)
    (m : Fin 13→Fin N) (hm : ∀ c l,size (f c) l≤size (f c) (m c))
    (hQ : sn cs (fun c=>K-size (f c) (m c))<h) :
    4*N+sn cs (fun c=>K-size (f c) (m c))≤13*K := by
  classical
  let q (c : Fin 13) := K-size (f c) (m c)
  have hK : 1≤K := by omega
  let deg (v : Fin N) := sn cs (fun c=>if f c v=m c then 1 else 0)
  change sn cs q<h at hQ
  have hsize (c : Fin 13) : size (f c) (m c)≤K := size_bound (f c) K (hr c) hK _
  have hpos (c : Fin 13) : 1≤size (f c) (m c) := SecondJump.main_positive (f c) (m c) (hm c)
  have hremainder (c : Fin 13) : rank (f c)-(size (f c) (m c)-1)≤q c := by
    unfold q
    have hh := hr c
    have hp := hpos c
    omega
  have hdeg (v : Fin N) : 4≤deg v := by
    have hlocal (c : Fin 13) : size (f c) (f c v)≤1+(K-1)*(if f c v=m c then 1 else 0)+q c := by
      by_cases he : f c v=m c
      · rw [he]; simp
        have := hsize c
        omega
      · have h := other_size_cap (f c) (m c) (f c v) he
        have ha := hremainder c
        simp [he]; omega
    have hs := sn_le cs _ _ (fun c _=>hlocal c)
    rw [sn_add,sn_add,sn_const,sn_mul] at hs
    change (fullSizes f v).sum≤13*1+(K-1)*deg v+sn cs q at hs
    have hcover := sumSizes_ge f hc v
    apply Classical.byContradiction
    intro hn
    have hd3 : deg v≤3 := by omega
    have hmul := Nat.mul_le_mul_left (K-1) hd3
    rw [Nat.mul_comm (K-1) 3] at hmul
    omega
  have htot := sn_le (vs N) (fun _=>4) deg (fun v _=>hdeg v)
  rw [sn_const] at htot
  unfold deg at htot
  rw [sn_swap] at htot
  have he : sn cs (fun c=>sn (vs N) (fun v=>if f c v=m c then 1 else 0))=sn cs (fun c=>size (f c) (m c)) := by
    apply sn_congr; intro c _; exact (size_eq_sn (f c) (m c)).symm
  rw [he] at htot
  have hsum : sn cs (fun c=>size (f c) (m c))+sn cs q=13*K := by
    rw [←sn_add,sn_congr _ _ (fun _=>K) (by intro c _; unfold q; have :=hsize c; omega),sn_const]
    rfl
  rw [show (vs N).length=N from List.length_finRange] at htot
  change 4*N+sn cs q≤13*K
  omega

#print axioms outside_charge_layer
#print axioms main_budget
#print axioms all_main_degree
end GeneralJumpScalar
