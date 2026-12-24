import GeneralJumpActual
namespace GeneralJumpScalar
open ComponentEnvelope CrossSupply CrossCounts Capacity19 Capacity32 UniversalFourList UniversalCross UniversalCap GeneralForest GeneralForest.Tree
open SecondJump

theorem deleted_cover_all (h : Nat) (hh : 2≤h)
    (f : LayerMap (n h)) (hc : covers f) (hr : ∀ c,rank (f c)≤k h-1)
    (m : Fin 13→Fin (n h)) (hm : ∀ c l,size (f c) l≤size (f c) (m c))
    (hQ : sn cs (fun c=>k h-size (f c) (m c))≤1) :
    DeletedCover (n h) (k h) := by
  classical
  let N := n h
  let K := k h
  let q (c : Fin 13) := K-size (f c) (m c)
  have hN : 0<N := by unfold N n; omega
  letI : NeZero N := ⟨by omega⟩
  have hK : 1≤K := by unfold K k; omega
  have hsize (c : Fin 13) : size (f c) (m c)≤K := size_bound (f c) K (hr c) hK _
  have hpos (c : Fin 13) : 1≤size (f c) (m c) := main_positive (f c) (m c) (hm c)
  change sn cs q≤1 at hQ
  have hremainder (c : Fin 13) : rank (f c)-(size (f c) (m c)-1)≤q c := by
    unfold q
    have hh := hr c
    change rank (f c)≤K-1 at hh
    have := hpos c; omega
  have residual (c : Fin 13) (l : Fin N) (hl : l≠m c) :
      size (f c) l-1≤q c := Nat.le_trans (other_size_cap (f c) (m c) l hl) (hremainder c)
  have qle (c : Fin 13) : q c≤1 := by
    have h := sn_split q c
    change sn cs q=q c+_ at h
    omega
  have exists_delete :
      ∃ d : Fin N,∀ c : Fin 13,∀ l : Fin N,l≠m c→1<size (f c) l→d ∈ bucket (f c) l := by
    by_cases he : ∃ c : Fin 13,∃ l : Fin N,l≠m c ∧ 1<size (f c) l
    · obtain ⟨c,l,hl,hsize'⟩ := he
      have hq1 := residual c l hl
      have hq := qle c
      have hn : bucket (f c) l≠[] := by
        intro hz; change 1<(bucket (f c) l).length at hsize'; rw [hz] at hsize'; simp at hsize'
      obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil _ hn
      refine ⟨d,?_⟩
      intro c' l' hl' hs'
      have hq' := residual c' l' hl'
      have hc' : c'=c := by
        apply Classical.byContradiction
        intro hne
        have hs := sum_two_le q c c' (Ne.symm hne)
        change q c+q c'≤sn cs q at hs
        omega
      subst c'
      have hlEQ : l'=l := by
        apply Classical.byContradiction
        intro hne
        let g (j : Fin N) := if j=m c then 0 else size (f c) j-1
        have hs := sum_two_le g l l' (Ne.symm hne)
        rw [show sn (vs N) g=rank (f c)-(size (f c) (m c)-1) from rank_other (f c) (m c)] at hs
        simp [g,hl,hl'] at hs
        have h := hremainder c
        omega
      subst l'
      exact hd
    · refine ⟨0,?_⟩
      intro c l hl hs
      exact False.elim (he ⟨c,l,hl,hs⟩)
  obtain ⟨d,hd⟩ := exists_delete
  let L := cs.map (fun c=> (bucket (f c) (m c)).erase d)
  refine ⟨d,L,by simp [L,cs],?_,?_⟩
  · intro B hB
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hB
    have hnd : (bucket (f c) (m c)).Nodup := List.filter_sublist.nodup (List.nodup_finRange _)
    exact ⟨hnd.erase _,Nat.le_trans (List.length_erase_le) (hsize c)⟩
  · intro v w hv hw hne
    obtain ⟨lab,hv',hw'⟩ := ActiveSignature.pair_sig f hc v w hne
    have h1 := (ActiveSignature.sig_mem f v lab.1 lab.2).mp hv'
    have h2 := (ActiveSignature.sig_mem f w lab.1 lab.2).mp hw'
    have hmain : lab.2=m lab.1 := by
      apply Classical.byContradiction
      intro hn
      have hsize' : 1<size (f lab.1) lab.2 := by simpa [h1.1] using h1.2
      have hD := hd lab.1 lab.2 hn hsize'
      have hvB : v∈bucket (f lab.1) lab.2 := by simp [bucket,h1.1.symm]
      have hwB : w∈bucket (f lab.1) lab.2 := by simp [bucket,h2.1.symm]
      have hsub : [v,w,d] ⊆ bucket (f lab.1) lab.2 := by
        intro a ha; simp only [List.mem_cons,List.mem_nil_iff,or_false] at ha
        rcases ha with rfl|rfl|rfl <;> assumption
      have hnd : ([v,w,d] : List (Fin N)).Nodup := by simp [hne,hv,hw]
      have hthree := hnd.length_le_of_subset hsub
      change 3≤size (f lab.1) lab.2 at hthree
      have htwo := residual lab.1 lab.2 hn
      have hQ1 := qle lab.1
      omega
    have hnd : (bucket (f lab.1) (m lab.1)).Nodup := List.filter_sublist.nodup (List.nodup_finRange _)
    refine ⟨(bucket (f lab.1) (m lab.1)).erase d,List.mem_map.mpr ⟨lab.1,List.mem_finRange _,rfl⟩,?_,?_⟩
    · exact (List.Nodup.mem_erase_iff hnd).mpr ⟨hv,by simp [bucket,h1.1.symm.trans hmain]⟩
    · exact (List.Nodup.mem_erase_iff hnd).mpr ⟨hw,by simp [bucket,h2.1.symm.trans hmain]⟩

theorem second_cost (h : Nat) : 13*((2*k h)*(k h-1))<n h*((n h-1)+5*(k h-1)) := by
  unfold n k
  rw [show 4*h+1-1=4*h by omega,show 13*h+3-1=13*h+2 by omega]
  grind

theorem second_slack (h : Nat) (hh : 8≤h) :
    4*(4*((k h-1)*(k h-2))+9*cap (k h))≤4*((n h-1)*(n h-2))+4*GeneralJumpScalar.slack h := by
  have hp := cap_upper (k h)
  have hpoly : 9*(3*k h*k h)=27*k h*k h := by grind
  have h9 := Nat.mul_le_mul_left 9 hp
  rw [hpoly] at h9
  have he : 4*(4*((k h-1)*(k h-2))+9*cap (k h))≤16*((k h-1)*(k h-2))+27*k h*k h := by omega
  apply Nat.le_trans he
  unfold n k GeneralJumpScalar.slack
  let t := h-1
  have heh : h=t+1 := by unfold t; omega
  rw [heh,show 4*(t+1)+1-1=4*t+4 by omega,show 4*(t+1)+1-2=4*t+3 by omega,
      show 13*(t+1)+3-1=13*t+15 by omega,show 13*(t+1)+3-2=13*t+14 by omega]
  have ht : 7≤t := by unfold t; omega
  grind

theorem second_reduction_all (h : Nat) (hh : 8≤h) (f : LayerMap (n h))
    (hc : covers f) (hr : ∀ c,rank (f c)≤k h-1) : DeletedCover (n h) (k h) := by
  classical
  let N := n h
  let K := k h
  letI : NeZero N := ⟨by unfold N n; omega⟩
  have he (c : Fin 13) := exists_max_size (f c)
  let m (c : Fin 13) := Classical.choose (he c)
  have hm (c : Fin 13) := Classical.choose_spec (he c)
  have hk : 4*h≤K := by unfold K k; omega
  have hn : h+2+3*(K-1)≤N-1 := by unfold K N k n; omega
  have hku : K-1-(N-1-3*(K-1))≤3*h-1 := by unfold K N k n; omega
  have hQ := main_budget h N K (by omega) hk (Or.inl hh) hn hku (second_cost h) (second_slack h hh) f hc hr m hm
  have hi := all_main_degree h N K (by omega) hk hn f hc hr m hm hQ
  have h1 : 4*N+1=13*K := by unfold N K n k; omega
  exact deleted_cover_all h (by omega) f hc hr m hm (by change sn cs (fun c=>K-size (f c) (m c))≤1; omega)

theorem F_second (h : Nat) : TreeUpperRestriction.F (n h)=k h := by
  unfold n k
  have hd : (13*h+3)/13=h := by omega
  have hm : (13*h+3)%13=3 := by omega
  simp [TreeUpperRestriction.F,hd,hm]

theorem second_exact_all (h : Nat) (hh : 2≤h) (published : PublishedCover h) :
    SmallExact.Exact (n h) (k h) := by
  by_cases hl : 8≤h
  · letI : NeZero (n h) := ⟨by unfold n; omega⟩
    have hcontra (f : LayerMap (n h)) (hc : covers f) (hr : ∀ c,rank (f c)≤k h-1) : False :=
      published (second_reduction_all h hl f hc hr)
    refine ⟨actual_lower_from_component hcontra,?_⟩
    rw [←F_second h]
    exact TreeUpperRestriction.upper_all _ (by unfold n; omega)
  · exact SecondJump.conditional_exact ⟨h,by omega⟩ hh published

#print axioms second_reduction_all
#print axioms second_exact_all
end GeneralJumpScalar
