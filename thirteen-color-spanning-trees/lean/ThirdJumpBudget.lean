import SecondJump
import ThirdJumpScalar
namespace ThirdJump
open ComponentEnvelope CrossSupply CrossCounts Capacity19 Capacity32 UniversalFourList UniversalCross UniversalCap GeneralForest GeneralForest.Tree

def n (h : Nat) := 13*h+6
def k (h : Nat) := 4*h+2
def coef (h : Nat) := 4*(3*h+1)
def slack (h : Nat) := 3*h*h+7*h-2
def outsideSupply (h q : Nat) := min (4*(cap (k h-q)+cap (q+1))) ((3*(k h-q)+4)*(k h-1))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scalar_h : ∀ h : Fin 14, 1≤h.val →
    1≤k h.val ∧ 3*(k h.val-1)<n h.val-1 ∧
    13*((2*k h.val)*(k h.val-1))<n h.val*((n h.val-1)+5*(k h.val-1)) ∧
    4*((k h.val-1)*(k h.val-2))+9*cap (k h.val)=
      (n h.val-1)*(n h.val-2)+slack h.val ∧
    4*slack h.val<coef h.val*(h.val+2) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scalar_through : ∀ h : Fin 14, 1≤h.val → ∀ a : Fin 55,
    h.val+2≤a.val → a.val≤k h.val-1 →
    (k h.val-1)*(k h.val-2)-(a.val*(a.val-1)+cap (k h.val-a.val))≤slack h.val →
    coef h.val*(k h.val-1-a.val)≤4*((k h.val-1)*(k h.val-2)-(a.val*(a.val-1)+cap (k h.val-a.val))) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scalar_outside : ∀ h : Fin 14, 1≤h.val → ∀ q : Fin 55,
    q.val<k h.val → 4*cap (k h.val)-outsideSupply h.val q.val≤4*slack h.val →
    coef h.val*q.val≤4*cap (k h.val)-outsideSupply h.val q.val := by decide

variable {N : Nat}
theorem outside_supply (h : Fin 14) (hh : 1≤h.val) (f : Fin N→Fin N) [NeZero N]
    (hr : rank f≤k h.val-1) (X : List (Fin N)) (hX : X.Nodup) (p : Fin N→Fin 4)
    (m : Fin N) (hm : ∀ l,size f l≤size f m) :
    4*layerCross X p f≤outsideSupply h.val (k h.val-size f m) := by
  let K := k h.val
  let S := size f m
  let q := K-S
  change rank f≤K-1 at hr
  change 4*layerCross X p f≤outsideSupply h.val q
  have hK : 1≤K := (scalar_h h hh).1
  have hK2 : K≤54 := by unfold K k; have := h.isLt; omega
  have hS : S≤K := size_bound f K hr hK m
  have hSpos : 1≤S := SecondJump.main_positive f m hm
  have hq : q≤K-1 := by unfold q; omega
  have hKS : K-q=S := by unfold q; omega
  have hone : 4*layerCross X p f≤4*(cap S+cap (q+1)) := by
    have hrem := remainder_capK X hX p f m
    change sn (vs N) (fun l=>if l=m then 0 else orderedCross (bucketsOn X f l) p)≤cap (rank f-(S-1)+1) at hrem
    have hmono := cap_monotone (rank f-(S-1)+1) (q+1) (by unfold q; omega)
    have hbuck := bucket_capK X hX p f m
    change orderedCross (bucketsOn X f m) p≤cap (S-1+1) at hbuck
    have he : S-1+1=S := by omega
    rw [he] at hbuck
    have hs : layerCross X p f=orderedCross (bucketsOn X f m) p+sn (vs N) (fun l=>if l=m then 0 else orderedCross (bucketsOn X f l) p) := sn_split _ _
    omega
  have htwo : 4*layerCross X p f≤(3*S+4)*(K-1) := by
    have hl (l : Fin N) : 4*orderedCross (bucketsOn X f l) p≤(3*S+4)*(size f l-1) := by
      have h1 := bucket_capK X hX p f l
      have hsz := hm l
      have h2 := SecondJump.scalar_cap (size f l) (by omega)
      have h3 := Nat.mul_le_mul_right (size f l-1) (show 3*size f l+4≤3*S+4 by omega)
      omega
    have hs := sn_le (vs N) _ _ (fun l _=>hl l)
    rw [sn_mul,sn_mul,rank_sum] at hs
    change 4*layerCross X p f≤(3*S+4)*rank f at hs
    have he := Nat.mul_le_mul_left (3*S+4) hr
    omega
  unfold outsideSupply
  change 4*layerCross X p f≤min (4*(cap (K-q)+cap (q+1))) ((3*(K-q)+4)*(K-1))
  rw [hKS]
  exact Nat.le_min.mpr ⟨hone,htwo⟩

theorem main_deficit_budget (h : Fin 14) (hh : 1≤h.val)
    (f : LayerMap (n h.val)) (hc : covers f) (hr : ∀ c,rank (f c)≤k h.val-1)
    (m : Fin 13→Fin (n h.val)) (hm : ∀ c l,size (f c) l≤size (f c) (m c)) :
    sn cs (fun c=>k h.val-size (f c) (m c))≤h.val+1 := by
  classical
  let N := n h.val
  let K := k h.val
  let L := coef h.val
  let q (c : Fin 13) := K-size (f c) (m c)
  let PA := (K-1)*(K-2)
  let PB := cap K
  have hN : 0<N := by unfold N n; omega
  letI : NeZero N := ⟨by omega⟩
  have hK : 1≤K := (scalar_h h hh).1
  have hK2 : K≤54 := by unfold K k; have := h.isLt; omega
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
  let gA (i : Fin 4) := g (t i)+b i*(b i-1)
  let eA (i : Fin 4) := PA-gA i
  let eB (c : Fin 13) := PB-g c
  have hX : X.Nodup := (List.nodup_finRange N).erase _
  have Xlen : X.length=N-1 := by unfold X vs; rw [List.length_erase_of_mem (List.mem_finRange v),List.length_finRange]
  have hA : A.length=4 := by simpa [ActiveSignature.sig,A] using hv
  have hB : B.length=9 := by
    have hx := sn_filter_split cs (fun c=>decide (1<size (f c) (f c v))) (fun _=>1)
    rw [sn_const,sn_const,sn_const] at hx
    change cs.length*1=A.length*1+B.length*1 at hx
    have hlen : cs.length=13 := rfl
    omega
  have hab (i : Fin 4) : b i≤a i := by
    unfold b a
    rw [count_eq_filter,←root_size v (f (t i))]
    have hnd : (X.filter (fun w=>decide (p w=i))).Nodup := List.filter_sublist.nodup hX
    apply hnd.length_le_of_subset
    intro w hw
    have he := of_decide_eq_true (List.mem_filter.mp hw).2
    have hx := hassign w
    rw [he] at hx
    exact List.mem_filter.mpr ⟨(List.mem_filter.mp hw).1,decide_eq_true hx.symm⟩
  have hak (i : Fin 4) : a i≤K-1 := by
    unfold a
    have hs := size_bound (f (t i)) K (hr (t i)) hK (f (t i) v)
    omega
  have hbs : b 0+b 1+b 2+b 3=N-1 := by
    have hx := countsum (X.map p)
    rw [sum_fin4,List.length_map,Xlen] at hx
    exact hx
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
  have huA (i : Fin 4) : gA i≤a i*(a i-1)+cap (K-a i) := by
    have hx := throughK K hK v p i (f (t i)) (hr (t i)) (by intro w hw; have he := hassign w; rw [hw] at he; exact he.symm)
    exact hx
  have hpeakA (i : Fin 4) : gA i≤PA := Nat.le_trans (huA i) (through_uniform_phi K (a i) (by have :=ha i; omega) (hak i))
  have hpeakB (c : Fin 13) : g c≤PB := general_capK K hK X hX p (f c) (hr c)
  have hsum_gA : sn (List.finRange 4) gA=sn A g+within (X.map p) := by
    unfold gA
    rw [sn_add,←hsumA]
    rfl
  have hAeq : sn (List.finRange 4) gA+sn (List.finRange 4) eA=4*PA := by
    rw [←sn_add,sn_congr _ _ (fun _=>PA) (by intro i _; unfold eA; have :=hpeakA i; omega),sn_const,List.length_finRange]
  have hBeq : sn B g+sn B eB=9*PB := by
    rw [←sn_add,sn_congr _ _ (fun _=>PB) (by intro c _; unfold eB; have :=hpeakB c; omega),sn_const,hB]
  have hsumall : sn cs g=sn A g+sn B g := sn_filter_split cs _ g
  have hdem : orderedCross X p≤sn cs g := hcover
  rw [hsumall,ordered_eq_cross] at hdem
  have hw := cross_within (X.map p)
  rw [List.length_map,Xlen,show N-1-1=N-2 from by omega] at hw
  have hslack := (scalar_h h hh).2.2.2.1
  change 4*PA+9*PB=(N-1)*(N-2)+slack h.val at hslack
  have hbudget : sn (List.finRange 4) eA+sn B eB≤slack h.val := by omega
  have hLA (i : Fin 4) : eA i≤slack h.val := by
    have hx := member_le_sum ((List.finRange 4).map eA) (eA i) (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
    change eA i≤sn (List.finRange 4) eA at hx
    omega
  have hLB (c : Fin 13) (hcB : c∈B) : eB c≤slack h.val := by
    have hx := member_le_sum (B.map eB) (eB c) (List.mem_map.mpr ⟨c,hcB,rfl⟩)
    change eB c≤sn B eB at hx
    omega
  have htestA (i : Fin 4) : L*q (t i)≤4*eA i := by
    have hu := huA i
    have hpeak := hpeakA i
    have hs := hLA i
    have hphipeak := through_uniform_phi K (a i) (by have :=ha i; omega) (hak i)
    have hlocal : PA-(a i*(a i-1)+cap (K-a i))≤eA i := by unfold eA; omega
    have hfeas : PA-(a i*(a i-1)+cap (K-a i))≤slack h.val := Nat.le_trans hlocal hs
    have ht := scalar_through h hh ⟨a i,by have :=hak i; omega⟩ (ha i) (hak i) hfeas
    change L*(K-1-a i)≤4*(PA-(a i*(a i-1)+cap (K-a i))) at ht
    have hq : q (t i)≤K-1-a i := by
      unfold q a
      have hm' := hm (t i) (f (t i) v)
      have hv' := size_pos (f (t i)) v
      omega
    have hm' := Nat.mul_le_mul_left L hq
    omega
  have htestB (c : Fin 13) (hcB : c∈B) : L*q c≤4*eB c := by
    have hu := outside_supply h hh (f c) (hr c) X hX p (m c) (hm c)
    change 4*g c≤outsideSupply h.val (q c) at hu
    have hpeak := hpeakB c
    have hs := hLB c hcB
    have hlocal : 4*PB-outsideSupply h.val (q c)≤4*eB c := by unfold eB; omega
    have hfeas : 4*PB-outsideSupply h.val (q c)≤4*slack h.val := by omega
    have hq : q c<K := by
      unfold q
      have hp := SecondJump.main_positive (f c) (m c) (hm c)
      omega
    have ht := scalar_outside h hh ⟨q c,by omega⟩ hq hfeas
    change L*q c≤4*PB-outsideSupply h.val (q c) at ht
    omega
  have hqa := sn_le (List.finRange 4) (fun i=>L*q (t i)) (fun i=>4*eA i) (fun i _=>htestA i)
  rw [sn_mul,sn_mul,←hsumA] at hqa
  have hqb := sn_le B (fun c=>L*q c) (fun c=>4*eB c) htestB
  rw [sn_mul,sn_mul] at hqb
  have hsumq : sn cs q=sn A q+sn B q := sn_filter_split cs _ q
  have hmul : L*sn cs q=L*sn A q+L*sn B q := by rw [hsumq,Nat.mul_add]
  have hstrict := (scalar_h h hh).2.2.2.2
  change 4*slack h.val<L*(h.val+2) at hstrict
  change sn cs q≤h.val+1
  apply Classical.byContradiction
  intro hbad
  have he : h.val+2≤sn cs q := by omega
  have hm' := Nat.mul_le_mul_left L he
  omega

/-- Main incidence conclusion after the crossing budget; every vertex has at least four main labels. -/
def mainDeg {N : Nat} (f : LayerMap N) (m : Fin 13→Fin N) (v : Fin N) := sn cs (fun c=>if f c v=m c then 1 else 0)
theorem main_degree (h : Fin 14) (hh : 1≤h.val) (f : LayerMap (n h.val))
    (hc : covers f) (hr : ∀ c,rank (f c)≤k h.val-1)
    (m : Fin 13→Fin (n h.val)) (hm : ∀ c l,size (f c) l≤size (f c) (m c))
    (hQ : sn cs (fun c=>k h.val-size (f c) (m c))≤h.val+1) :
    (∀ v : Fin (n h.val),4≤mainDeg f m v) ∧ sn cs (fun c=>k h.val-size (f c) (m c))≤2 := by
  classical
  let N := n h.val
  let K := k h.val
  let q (c : Fin 13) := K-size (f c) (m c)
  have hN : 0<N := by unfold N n; omega
  letI : NeZero N := ⟨by omega⟩
  have hK : 1≤K := (scalar_h h hh).1
  let deg (v : Fin N) := mainDeg f m v
  change sn cs q≤h.val+1 at hQ
  have hsize (c : Fin 13) : size (f c) (m c)≤K := size_bound (f c) K (hr c) hK _
  have hpos (c : Fin 13) : 1≤size (f c) (m c) := SecondJump.main_positive (f c) (m c) (hm c)
  have hremainder (c : Fin 13) : rank (f c)-(size (f c) (m c)-1)≤q c := by
    unfold q
    have hx := hr c
    change rank (f c)≤K-1 at hx
    have := hpos c; omega
  have hdeg (v : Fin N) : 4≤deg v := by
    have hlocal (c : Fin 13) : size (f c) (f c v)≤1+(K-1)*(if f c v=m c then 1 else 0)+q c := by
      by_cases he : f c v=m c
      · rw [he]; simp
        have := hsize c
        omega
      · have hx := other_size_cap (f c) (m c) (f c v) he
        have ha := hremainder c
        simp [he]; omega
    have hs := sn_le cs _ _ (fun c _=>hlocal c)
    rw [sn_add,sn_add,sn_const,sn_mul] at hs
    change (fullSizes f v).sum≤13*1+(K-1)*deg v+sn cs q at hs
    have hcover := sumSizes_ge f hc v
    apply Classical.byContradiction
    intro hneg
    have hd3 : deg v≤3 := by omega
    have hm' := Nat.mul_le_mul_left (K-1) hd3
    rw [Nat.mul_comm (K-1) 3] at hm'
    have hKmul : 3*(K-1)=12*h.val+3 := by unfold K k; omega
    rw [hKmul] at hm'
    have hnval : N+12=13*h.val+18 := by unfold N n; omega
    change (fullSizes f v).sum≥N+12 at hcover
    rw [hnval] at hcover
    omega
  have htot := sn_le (vs N) (fun _=>4) deg (fun v _=>hdeg v)
  rw [sn_const] at htot
  unfold deg mainDeg at htot
  rw [sn_swap] at htot
  have he : sn cs (fun c=>sn (vs N) (fun v=>if f c v=m c then 1 else 0))=sn cs (fun c=>size (f c) (m c)) := by
    apply sn_congr; intro c _; exact (size_eq_sn (f c) (m c)).symm
  rw [he] at htot
  have hsum : sn cs (fun c=>size (f c) (m c))+sn cs q=13*K := by
    rw [←sn_add,sn_congr _ _ (fun _=>K) (by intro c _; unfold q; have :=hsize c; omega),sn_const]
    rfl
  rw [show (vs N).length=N from List.length_finRange] at htot
  refine ⟨hdeg,?_⟩
  change sn cs q≤2
  have hn4 : N*4=52*h.val+24 := by unfold N n; omega
  have hk13 : 13*K=52*h.val+26 := by unfold K k; omega
  rw [hn4] at htot
  rw [hk13] at hsum
  omega
#print axioms scalar_h
#print axioms scalar_through
#print axioms scalar_outside
#print axioms outside_supply
#print axioms main_deficit_budget
#print axioms main_degree
end ThirdJump
