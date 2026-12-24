import MainWeighted
set_option maxHeartbeats 1000000
namespace SecondJumpUnconditional
open ComponentEnvelope CrossSupply CrossCounts Capacity19 Capacity32 UniversalFourList UniversalCross UniversalCap GeneralForest GeneralForest.Tree
open SecondJump

private theorem weighted_n (h : Nat) (I : Fin 13→Fin (n h)→Bool)
    (c0 : Fin 13) (hc0 : MainWeighted.blockSize I c0=k h)
    (hinside : ∀ v,I c0 v=true→MainWeighted.degree I v=4)
    (hcover : ∀ x,I c0 x=false→∀ y∈MainWeighted.block I c0,∃ c,I c x=true ∧ I c y=true)
    (hprofile :
      (∀ v,MainWeighted.degree I v=4) ∧ (∀ c,MainWeighted.blockSize I c=k h-1 ∨ MainWeighted.blockSize I c=k h) ∨
      (∃ v0,I c0 v0=false ∧ (∀ v,v≠v0→MainWeighted.degree I v=4) ∧ (∀ c,MainWeighted.blockSize I c=k h))) :
    False := by
  exact MainWeighted.weighted_contradiction h I c0 hc0 hinside hcover hprofile

theorem main_Q_contradiction (h : Nat) (hh : 2≤h)
    (f : LayerMap (n h)) (hc : covers f) (hr : ∀ c,rank (f c)≤k h-1)
    (m : Fin 13→Fin (n h)) (hm : ∀ c l,size (f c) l≤size (f c) (m c))
    (hQ : sn cs (fun c=>k h-size (f c) (m c))≤1) : False := by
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
  let deg (v : Fin N) := sn cs (fun c=>if f c v=m c then 1 else 0)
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
  let I (c : Fin 13) (v : Fin N) : Bool := decide (f c v=m c)
  have hI (c : Fin 13) : MainWeighted.blockSize I c=size (f c) (m c) := by
    unfold MainWeighted.blockSize MainWeighted.block size bucket I
    rw [show (fun v : Fin N => decide (f c v=m c)) = fun v => f c v == m c from by funext v; by_cases he:f c v=m c <;> simp [he]]
    rfl
  have hdI (v : Fin N) : MainWeighted.degree I v=deg v := by
    unfold MainWeighted.degree deg I
    apply sn_congr; intro c _; simp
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
    have hKmul : 3*(K-1)=12*h := by unfold K k; omega
    rw [hKmul] at hmul
    have hnval : N+12=13*h+15 := by unfold N n; omega
    change (fullSizes f v).sum≥N+12 at hcover
    rw [hnval] at hcover
    omega
  let ex (v : Fin N) := deg v-4
  have hsum : sn cs (fun c=>size (f c) (m c))+sn cs q=13*K := by
    rw [←sn_add,sn_congr _ _ (fun _=>K) (by intro c _; unfold q; have :=hsize c; omega),sn_const]
    rfl
  have hsumdeg : sn (vs N) deg=sn cs (fun c=>size (f c) (m c)) := by
    unfold deg; rw [sn_swap]
    apply sn_congr; intro c _; exact (size_eq_sn (f c) (m c)).symm
  have hsumex : sn (vs N) ex+sn cs q=1 := by
    have he : sn (vs N) deg=4*N+sn (vs N) ex := by
      rw [sn_congr _ _ (fun v=>4+ex v) (by intro v _; unfold ex; have :=hdeg v; omega),sn_add,sn_const]
      rw [show (vs N).length=N from List.length_finRange]; omega
    have hid : 13*K=4*N+1 := by unfold K N k n; omega
    omega
  have hex (v : Fin N) : ex v≤1 := by
    have hs := sn_split ex v
    change sn (vs N) ex=ex v+_ at hs
    omega
  have hd5 (v : Fin N) : deg v≤5 := by have :=hex v; unfold ex at this; omega
  have existsP : ∃ P : List (Fin N), P.length≤2 ∧
       (∀ v,4<deg v→v∈P) ∧
       (∀ c l,l≠m c→1<size (f c) l→bucket (f c) l⊆P) := by
    by_cases hi : ∃ v,4<deg v
    · obtain ⟨v0,hv0⟩ := hi
      have hx : 1≤ex v0 := by unfold ex; omega
      have hQ0 : sn cs q=0 := by
        have hs := sn_split ex v0
        change sn (vs N) ex=ex v0+_ at hs
        omega
      refine ⟨[v0],by simp,?_,?_⟩
      · intro v hv
        have he : v=v0 := by
          apply Classical.byContradiction; intro hn
          have hs := sum_two_le ex v v0 hn
          have hxv : 1≤ex v := by unfold ex; omega
          omega
        simp [he]
      · intro c l hl hs
        have h1 := residual c l hl
        have h2 := sn_split q c
        change sn cs q=q c+_ at h2
        omega
    · by_cases he : ∃ c : Fin 13,∃ l : Fin N,l≠m c ∧ 1<size (f c) l
      · obtain ⟨c,l,hl,hsize'⟩ := he
        have hq1 := residual c l hl
        have hq := qle c
        refine ⟨bucket (f c) l,by change size (f c) l≤2; omega,?_,?_⟩
        · intro v hv; exact False.elim (hi ⟨v,hv⟩)
        · intro c' l' hl' hs'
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
          subst l'; exact List.Subset.refl _
      · refine ⟨[],by simp,?_,?_⟩
        · intro v hv; exact False.elim (hi ⟨v,hv⟩)
        · intro c l hl hs; exact False.elim (he ⟨c,l,hl,hs⟩)
  obtain ⟨P,hPlen,hPhigh,hPres⟩ := existsP
  have hchoice : ∃ c0,q c0=0 ∧ ∀ v∈P,I c0 v=false := by
    apply Classical.byContradiction; intro hn
    have hlower (c : Fin 13) : 1≤q c+sn P (fun v=>if I c v then 1 else 0) := by
      by_cases hq : q c=0
      · have hv : ∃ v∈P,I c v=true := by
          apply Classical.byContradiction; intro hv
          apply hn; refine ⟨c,hq,?_⟩
          intro v hmem
          cases he : I c v
          · rfl
          · exact False.elim (hv ⟨v,hmem,he⟩)
        obtain ⟨v,hmem,htrue⟩ := hv
        have hs := member_le_sum (P.map (fun v=>if I c v then 1 else 0))
          (if I c v then 1 else 0) (List.mem_map.mpr ⟨v,hmem,rfl⟩)
        change (if I c v then 1 else 0)≤sn P _ at hs
        simp [htrue] at hs; omega
      · omega
    have hs := sn_le cs (fun _=>1) _ (fun c _=>hlower c)
    rw [sn_const,sn_add,sn_swap] at hs
    have hhI : sn P (fun v=>sn cs (fun c=>if I c v then 1 else 0))=sn P deg := by
      apply sn_congr; intro v _; exact hdI v
    rw [hhI] at hs
    have hpd := sn_le P deg (fun _=>5) (fun v _=>hd5 v)
    rw [sn_const] at hpd
    change 13≤sn cs q+sn P deg at hs
    omega
  obtain ⟨c0,hc0,havoid⟩ := hchoice
  apply weighted_n h I c0
  · change MainWeighted.blockSize I c0=K
    rw [hI]; unfold q at hc0; have := hsize c0
    change size (f c0) (m c0)=K
    omega
  · intro v hv
    rw [hdI]
    have hlow := hdeg v
    apply Classical.byContradiction; intro hn
    have hp := hPhigh v (by omega)
    rw [havoid v hp] at hv
    exact Bool.noConfusion hv
  · intro x hx y hy
    have hy0 : I c0 y=true := by
      exact (List.mem_filter.mp hy).2
    have hne : x≠y := by intro he; have heq : false=true := hx.symm.trans ((congrArg (I c0) he).trans hy0); exact Bool.noConfusion heq
    obtain ⟨lab,hv',hw'⟩ := ActiveSignature.pair_sig f hc x y hne
    have h1 := (ActiveSignature.sig_mem f x lab.1 lab.2).mp hv'
    have h2 := (ActiveSignature.sig_mem f y lab.1 lab.2).mp hw'
    have hmain : lab.2=m lab.1 := by
      apply Classical.byContradiction; intro hn
      have hs : 1<size (f lab.1) lab.2 := by simpa [h1.1] using h1.2
      have hyB : y∈bucket (f lab.1) lab.2 := by simp [bucket,h2.1.symm]
      have hp := hPres lab.1 lab.2 hn hs hyB
      rw [havoid y hp] at hy0; exact Bool.noConfusion hy0
    refine ⟨lab.1,?_,?_⟩ <;> simp [I,h1.1.symm.trans hmain,h2.1.symm.trans hmain]
  · change ((∀ v : Fin N, MainWeighted.degree I v=4) ∧ (∀ c, MainWeighted.blockSize I c=K-1 ∨ MainWeighted.blockSize I c=K)) ∨ (∃ v0 : Fin N, I c0 v0=false ∧ (∀ v,v≠v0→MainWeighted.degree I v=4) ∧ (∀ c,MainWeighted.blockSize I c=K))
    by_cases hi : ∃ v,4<deg v
    · obtain ⟨v0,hv0⟩ := hi
      have hx : 1≤ex v0 := by unfold ex; omega
      have hQ0 : sn cs q=0 := by
        have hs := sn_split ex v0
        change sn (vs N) ex=ex v0+_ at hs
        omega
      right; refine ⟨v0,havoid v0 (hPhigh v0 hv0),?_,?_⟩
      · intro v hne
        rw [hdI]
        have hs := sum_two_le ex v v0 hne
        have hlow := hdeg v
        have hz : ex v=0 := by omega
        unfold ex at hz
        omega
      · intro c
        rw [hI]
        have hs := sn_split q c
        change sn cs q=q c+_ at hs
        have hz : q c=0 := by omega
        unfold q at hz
        have :=hsize c
        change size (f c) (m c)=K
        omega
    · left; constructor
      · intro v; rw [hdI]; have :=hdeg v; apply Classical.byContradiction; intro hn
        exact hi ⟨v,by omega⟩
      · intro c; rw [hI]
        have hs := qle c; unfold q at hs
        have :=hsize c
        change size (f c) (m c)=K-1 ∨ size (f c) (m c)=K
        omega

#print axioms main_Q_contradiction
end SecondJumpUnconditional

namespace SecondJumpUnconditional
open ComponentEnvelope CrossSupply CrossCounts Capacity19 Capacity32 UniversalFourList UniversalCross UniversalCap GeneralForest GeneralForest.Tree
open SecondJump GeneralJumpScalar

theorem no_cap_second (h : Nat) (hh : 2≤h) (f : LayerMap (n h))
    (hc : covers f) (hr : ∀ c,rank (f c)≤k h-1) : False := by
  classical
  let N := n h
  let K := k h
  letI : NeZero N := ⟨by unfold N n; omega⟩
  have he (c : Fin 13) := exists_max_size (f c)
  let m (c : Fin 13) := Classical.choose (he c)
  have hm (c : Fin 13) := Classical.choose_spec (he c)
  apply main_Q_contradiction h hh f hc hr m hm
  by_cases hl : 8≤h
  · have hk : 4*h≤K := by unfold K k; omega
    have hn : h+2+3*(K-1)≤N-1 := by unfold K N k n; omega
    have hku : K-1-(N-1-3*(K-1))≤3*h-1 := by unfold K N k n; omega
    have hQ := main_budget h N K (by omega) hk (Or.inl hl) hn hku (second_cost h) (second_slack h hl) f hc hr m hm
    have hi := all_main_degree h N K (by omega) hk hn f hc hr m hm hQ
    have h1 : 4*N+1=13*K := by unfold N K n k; omega
    change sn cs (fun c=>K-size (f c) (m c))≤1
    omega
  · exact SecondJump.main_degree ⟨h,by omega⟩ hh f hc hr m hm
      (SecondJump.main_deficit_budget ⟨h,by omega⟩ hh f hc hr m hm)

theorem second_exact (h : Nat) (hh : 2≤h) : SmallExact.Exact (n h) (k h) := by
  letI : NeZero (n h) := ⟨by unfold n; omega⟩
  refine ⟨actual_lower_from_component (no_cap_second h hh),?_⟩
  rw [←F_second h]
  exact TreeUpperRestriction.upper_all _ (by unfold n; omega)

#print axioms no_cap_second
#print axioms second_exact
end SecondJumpUnconditional
