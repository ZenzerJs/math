import ThirdD0Moments
namespace ThirdD0Pair
open ComponentEnvelope FullBlocks CrossSupply CrossCounts GeneralForest ThirdCollisionBase ThirdD0Moments
variable {N : Nat}
local notation "ys" => vs 13
def outside (I : Incidence N) (c d : Fin 13) := (vs N).filter (fun v=> !(I v c || I v d))
def evenBoth (I : Incidence N) (x y : Fin N) (a : Fin 13) := I x a && I y a
def one (I : Incidence N) (x y : Fin N) (a : Fin 13) := I x a != I y a
def neither (I : Incidence N) (x y : Fin N) (a : Fin 13) := !(I x a || I y a)

theorem outside_size (I : Incidence N) (c d : Fin 13) :
  (outside I c d).length + bs I c + bs I d = N + it I c d := by
  unfold outside bs it
  rw [←sn_indicator,←sn_add,←sn_add]
  have he : N + sn (vs N) (fun v=>E I v c*E I v d)=sn (vs N) (fun v=>1+E I v c*E I v d) := by
    rw [sn_add,sn_const,Nat.mul_one,show (vs N).length=N from List.length_finRange]
  rw [he]
  apply sn_congr; intro v hv
  unfold E
  cases I v c <;> cases I v d <;> decide

theorem both_count (I : Incidence N) (x y : Fin N) :
  ((vs 13).filter (evenBoth I x y)).length=co I x y := by
  rw [←sn_indicator]
  apply sn_congr; intro c hc; unfold evenBoth E
  cases I x c <;> cases I y c <;> decide

theorem one_count (I : Incidence N) (x y : Fin N) :
  ((vs 13).filter (one I x y)).length+2*co I x y=deg I x+deg I y := by
  unfold co deg
  rw [←sn_indicator,←sn_mul,←sn_add,←sn_add]
  apply sn_congr; intro c hc; unfold one E
  cases I x c <;> cases I y c <;> decide

theorem neither_count (I : Incidence N) (x y : Fin N) :
  ((vs 13).filter (neither I x y)).length+((vs 13).filter (one I x y)).length+co I x y=13 := by
  unfold co
  rw [←sn_indicator,←sn_indicator,←sn_add,←sn_add]
  calc
    _ = sn ys (fun _=>1) := by
      apply sn_congr; intro c hc; unfold one neither E
      cases I x c <;> cases I y c <;> decide
    _ = 13 := by rw [sn_const,Nat.mul_one]; rfl

theorem both_two (I : Incidence N) (x y : Fin N) (c d : Fin 13) (hd:c≠d)
  (hxc:I x c=true) (hxd:I x d=true) (hyc:I y c=true) (hyd:I y d=true)
  (hco:co I x y=2) (a : Fin 13) (ha:evenBoth I x y a=true) : a=c∨a=d := by
  by_cases hac:a=c
  · exact Or.inl hac
  by_cases had:a=d
  · exact Or.inr had
  exfalso
  let L:=(vs 13).filter (evenBoth I x y)
  have hs : [a,c,d] ⊆ L := by
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact List.mem_filter.mpr ⟨by simp [vs],ha⟩
    · simp [L,vs,evenBoth,hxc,hyc]
    · simp [L,vs,evenBoth,hxd,hyd]
  have hn : ([a,c,d]:List (Fin 13)).Nodup := by simp [hac,had,hd]
  have hl:=hn.length_le_of_subset hs
  have he:=both_count I x y
  rw [hco] at he
  change L.length=2 at he
  simp at hl
  omega

theorem surplus_total (I : Incidence N) (hd : ∀ v,4≤deg I v)
    (ht : sn (vs N) (deg I)=4*N+2) :
    sn (vs N) (fun v=>deg I v-4)=2 := by
  have hs : sn (vs N) (deg I) = sn (vs N) (fun v=>deg I v-4)+N*4 := by
    rw [←show sn (vs N) (fun _=>4)=N*4 by rw [sn_const]; rw [show (vs N).length=N from List.length_finRange],←sn_add]
    apply sn_congr; intro v hv
    have :=hd v
    omega
  omega

theorem restricted_upper (h : Nat) (hh : 1≤h) (I : Incidence (13*h+6))
  (hb : ∀ c,bs I c=4*h+2) (hd : ∀ v,4≤deg I v)
  (hc : ∀ v w,v≠w→1≤co I v w)
  (p : Fin (13*h+6)→Bool) :
  let W := (vs (13*h+6)).filter p
  let w := W.length
  let e := sn W (fun v=>deg I v-4)
  sn ys (fun c=>sq (rs I W c)) ≤ w*(w-1)+w*(3*h-1)+(4*h+1)*e+4*w+e := by
  intro W w e
  have hn : W.Nodup := (List.nodup_finRange _).filter _
  have hsum : sn W (deg I)=4*w+e := by
    calc
      _ = sn W (fun v=>4+(deg I v-4)) := by apply sn_congr; intro v hv; have :=hd v; omega
      _ = _ := by rw [sn_add,sn_const]; change w*4+e=_; omega
  have hrow : ∀ v, rowOff W (fun q=>excess (co I v q)) v ≤ (3*h-1)+(4*h+1)*(deg I v-4) := by
    intro v
    have hr:=row_repeat I (4*h+2) hb hc v
    have hsub := filtered_upper (vs (13*h+6)) p (fun q=>if q=v then 0 else excess (co I v q))
    change rowOff W (fun q=>excess (co I v q)) v ≤ rowOff (vs (13*h+6)) (fun q=>excess (co I v q)) v at hsub
    have hv:=hd v
    have he : deg I v=4+(deg I v-4) := by omega
    have hp : (4*h+2)*deg I v = (4*h+2)*4+(4*h+2)*(deg I v-4) := by grind
    have h1 : (4*h+2)*(deg I v-4)=(4*h+1)*(deg I v-4)+(deg I v-4) := by grind
    omega
  have hexc : off W (fun v q=>excess (co I v q)) ≤ w*(3*h-1)+(4*h+1)*e := by
    unfold off ds
    calc
      _ ≤ sn W (fun v=>(3*h-1)+(4*h+1)*(deg I v-4)) := sn_le _ _ _ (fun v _=>hrow v)
      _ = _ := by rw [sn_add,sn_const,sn_mul]
  rw [rs_sq,ds_split_list W hn,show sn W (fun v=>co I v v)=sn W (deg I) by apply sn_congr; intro v hv; exact co_diag I v,hsum]
  have hoff : off W (co I)=w*(w-1)+off W (fun v q=>excess (co I v q)) := by
    rw [←off_const_list W hn,←off_add]
    apply Nat.le_antisymm <;> apply off_le <;> intro a ha b hbb hn'
    all_goals have hh':=hc a b (Ne.symm hn'); simp [excess] <;> omega
  rw [hoff]
  omega

set_option maxHeartbeats 0 in
theorem cauchy_partition (a b w e : Nat) (ha:2*w≤a) (ht:a+b=4*w+e) (hw:3≤w) (he:e≤2) :
  7*(2*w)*(2*w)+4*(2*w+e)*(2*w+e) ≤ 7*a*a+4*b*b := by
  let u := a-2*w
  have hau : a=2*w+u := by dsimp [u]; omega
  have hbu : b+u=2*w+e := by omega
  have h1 : 7*a*a=7*(2*w)*(2*w)+28*w*u+7*u*u := by rw [hau]; grind
  have h2 : 4*(2*w+e)*(2*w+e)=4*b*b+8*b*u+4*u*u := by rw [←hbu]; grind
  have h3 : 8*b*u+4*u*u≤28*w*u+7*u*u := by
    have hb : b≤2*w+e := by omega
    have h4 : 8*b≤28*w := by omega
    have := Nat.mul_le_mul_right u h4
    grind
  omega

theorem lambda2 (h : Fin 14) (hh : 1≤h.val) (I : Incidence (13*h.val+6))
    (hb : ∀ c,bs I c=4*h.val+2) (hd : ∀ v,4≤deg I v)
    (hc : ∀ v w,v≠w→1≤co I v w) (ht : sn (vs (13*h.val+6)) (deg I)=4*(13*h.val+6)+2)
    (c d : Fin 13) (hcd:c≠d) (hi : h.val+1≤it I c d)
    (x y : Fin (13*h.val+6)) (hxdg:deg I x=4) (hydg:deg I y=4)
    (hxc:I x c=true) (hxd:I x d=true) (hyc:I y c=true) (hyd:I y d=true)
    (hco:co I x y=2) : False := by
  let W:=outside I c d
  let w:=W.length
  let e:=sn W (fun v=>deg I v-4)
  have hw : 6*h.val+3≤w := by
    have hs:=outside_size I c d
    rw [hb,hb] at hs
    change w+(4*h.val+2)+(4*h.val+2)=13*h.val+6+it I c d at hs
    omega
  have hw2 : w≤13*h.val+6 := by
    exact Nat.le_trans (List.length_filter_le _ _) (by rw [show (vs (13*h.val+6)).length=13*h.val+6 from List.length_finRange]; omega)
  have he : e≤2 := by
    exact Nat.le_trans (filtered_upper _ _ _) (by rw [surplus_total I hd ht]; omega)
  have hU:=restricted_upper h.val hh I hb hd hc (fun v=> !(I v c || I v d))
  change sn ys (fun a=>sq (rs I W a)) ≤ w*(w-1)+w*(3*h.val-1)+(4*h.val+1)*e+4*w+e at hU
  let A:=(vs 13).filter (one I x y)
  let B:=(vs 13).filter (neither I x y)
  let α:=sn A (rs I W)
  let β:=sn B (rs I W)
  have hA:A.length=4 := by
    have H:=one_count I x y
    change A.length+_=_ at H
    rw [hco,hxdg,hydg] at H
    omega
  have hB:B.length=7 := by
    have H:=neither_count I x y
    change B.length+A.length+_=13 at H
    omega
  have hout : ∀ v∈W,I v c=false∧I v d=false := by
    intro v hv
    have H:=(List.mem_filter.mp hv).2
    cases h1:I v c <;> cases h2:I v d <;> simp_all
  have hboth : ∀ v∈W,∀ a,evenBoth I x y a=true→E I v a=0 := by
    intro v hv a ha
    rcases both_two I x y c d hcd hxc hxd hyc hyd hco a ha with rfl|rfl
    · simp [E,(hout v hv).1]
    · simp [E,(hout v hv).2]
  have hα : 2*w≤α := by
    unfold α A rs
    rw [sn_swap]
    rw [show 2*w=sn W (fun _=>2) by rw [sn_const]; change _=w*2; omega]
    apply sn_le; intro v hv
    have hx: v≠x := by intro heq; subst v; have :=(hout x hv).1; simp_all
    have hy: v≠y := by intro heq; subst v; have :=(hout y hv).1; simp_all
    have hsum : sn ((vs 13).filter (one I x y)) (fun a=>E I v a)=co I v x+co I v y := by
      rw [sn_filter]
      unfold co
      rw [←sn_add]
      apply sn_congr; intro a ha
      have hboth0 := hboth v hv a
      unfold one evenBoth E at *
      cases h1:I x a <;> cases h2:I y a <;> cases h3:I v a <;> simp_all
    rw [hsum]
    have :=hc v x hx
    have :=hc v y hy
    omega
  have hpart : ∀ f : Fin 13→Nat, (∀ a,evenBoth I x y a=true→f a=0) →
    sn A f+sn B f=sn ys f := by
    intro f hf
    unfold A B
    rw [sn_filter,sn_filter,←sn_add]
    apply sn_congr; intro a ha
    specialize hf a
    unfold one neither evenBoth at *
    cases h1:I x a <;> cases h2:I y a <;> simp_all
  have hzero : ∀ a,evenBoth I x y a=true→rs I W a=0 := by
    intro a ha
    unfold rs
    rw [sn_congr _ _ (fun _=>0) (fun v hv=>hboth v hv a ha),sn_const,Nat.mul_zero]
  have htot : α+β=4*w+e := by
    unfold α β
    rw [hpart _ hzero,rs_sum]
    calc
      _ = sn W (fun v=>4+(deg I v-4)) := by apply sn_congr; intro v hv; have :=hd v; omega
      _ = _ := by rw [sn_add,sn_const]; change w*4+e=_; omega
  have hcA:=cauchy_list A (rs I W)
  have hcB:=cauchy_list B (rs I W)
  rw [hA] at hcA
  rw [hB] at hcB
  change α*α≤_ at hcA
  change β*β≤_ at hcB
  have hsq:=hpart (fun a=>sq (rs I W a)) (fun a ha=>by simp [sq,hzero a ha])
  unfold sq at hsq hU
  have hL : 7*α*α+4*β*β ≤ 28*sn ys (fun a=>rs I W a*rs I W a) := by rw [show 7*α*α=7*(α*α) by ac_rfl,show 4*β*β=4*(β*β) by ac_rfl]; omega
  have hLL := cauchy_partition α β w e hα htot (by omega) he
  have hgap:=scalar_gap h (⟨w,by omega⟩ : Fin 176) (⟨e,by omega⟩ : Fin 3) hh hw hw2
  change 28*(w*(w-1)+w*(3*h.val-1)+(4*h.val+1)*e+4*w+e) < 7*(2*w)*(2*w)+4*(2*w+e)*(2*w+e) at hgap
  omega

theorem choose_member {A : Type} (L : List A) (h:0<L.length) : ∃ a,a∈L := by
  cases L with
  | nil => simp at h
  | cons a l => exact ⟨a,List.mem_cons_self⟩

theorem singleton_member {A : Type} (L : List A) (h:L.length=1) (a b : A) (ha:a∈L) (hb:b∈L) : a=b := by
  cases L with
  | nil => simp at h
  | cons c l =>
    have hl:l=[] := List.length_eq_zero_iff.mp (by simpa using h)
    subst l
    simp_all

def xOnly (I : Incidence N) (x y : Fin N) (a : Fin 13) := I x a && !I y a

theorem xOnly_count (I : Incidence N) (x y : Fin N) :
  ((vs 13).filter (xOnly I x y)).length+co I x y=deg I x := by
  rw [←sn_indicator]; unfold co deg
  rw [←sn_add]
  apply sn_congr; intro a ha
  unfold xOnly E
  cases I x a <;> cases I y a <;> decide

theorem exists_common_third (I : Incidence N) (x y : Fin N) (c d : Fin 13) (hco:3≤co I x y) :
  ∃ a,a≠c∧a≠d∧evenBoth I x y a=true := by
  let L:=(vs 13).filter (evenBoth I x y)
  by_cases he:∃ a,a≠c∧a≠d∧evenBoth I x y a=true
  · exact he
  · exfalso
    have hs:L ⊆ [c,d] := by
      intro a ha
      have hboth:evenBoth I x y a=true := (List.mem_filter.mp ha).2
      by_cases hc:a=c
      · simp [hc]
      by_cases hd:a=d
      · simp [hd]
      exact False.elim (he ⟨a,hc,hd,hboth⟩)
    have hn:L.Nodup := (List.nodup_finRange _).filter _
    have hh:=hn.length_le_of_subset hs
    have hlen:L.length=co I x y := both_count I x y
    simp at hh
    omega

theorem both_three (I : Incidence N) (x y : Fin N) (c d a : Fin 13)
    (hcd:c≠d) (hac:a≠c) (had:a≠d)
    (hc:evenBoth I x y c=true) (hd:evenBoth I x y d=true) (ha:evenBoth I x y a=true)
    (hco:co I x y=3) (b : Fin 13) (hb:evenBoth I x y b=true) :
    b=c∨b=d∨b=a := by
  by_cases hbc:b=c
  · exact Or.inl hbc
  by_cases hbd:b=d
  · exact Or.inr (Or.inl hbd)
  by_cases hba:b=a
  · exact Or.inr (Or.inr hba)
  exfalso
  let L:=(vs 13).filter (evenBoth I x y)
  have hs:([b,a,c,d]:List (Fin 13)) ⊆ L := by
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    all_goals exact List.mem_filter.mpr ⟨by simp [vs], by assumption⟩
  have hn:([b,a,c,d]:List (Fin 13)).Nodup := by simp [hbc,hbd,hba,hac,had,hcd]
  have hlen:=hn.length_le_of_subset hs
  have hL:L.length=3 := by rw [show L.length=co I x y from both_count I x y,hco]
  simp at hlen
  omega

theorem co_hit (I : Incidence N) (v w : Fin N) (hc:1≤co I v w) :
  ∃ a, I v a=true∧I w a=true := by
  have hl:0<((vs 13).filter (evenBoth I v w)).length := by rw [both_count]; omega
  obtain ⟨a,ha⟩:=choose_member _ hl
  exact ⟨a,by simpa [evenBoth] using (List.mem_filter.mp ha).2⟩

theorem lambda3 (h : Nat) (I : Incidence (13*h+6))
    (hb:∀ c,bs I c=4*h+2)
    (hc:∀ v w,v≠w→1≤co I v w)
    (c d : Fin 13) (hcd:c≠d)
    (hmax:∀ a b,a≠b→it I a b≤it I c d+h)
    (x y : Fin (13*h+6)) (hxy:x≠y) (hxdg:deg I x=4) (hydg:deg I y=4)
    (hxc:I x c=true) (hxd:I x d=true) (hyc:I y c=true) (hyd:I y d=true)
    (hco:co I x y=3) : False := by
  have hcb:evenBoth I x y c=true := by simp [evenBoth,hxc,hyc]
  have hdb:evenBoth I x y d=true := by simp [evenBoth,hxd,hyd]
  obtain ⟨a,hac,had,hab⟩:=exists_common_third I x y c d (by omega)
  have hxa : I x a=true := (by simpa [evenBoth] using hab : I x a=true∧I y a=true).1
  have hya : I y a=true := (by simpa [evenBoth] using hab : I x a=true∧I y a=true).2
  let L:=(vs 13).filter (xOnly I x y)
  let M:=(vs 13).filter (xOnly I y x)
  have hL:L.length=1 := by
    have H:=xOnly_count I x y
    change L.length+co I x y=deg I x at H
    omega
  have hM:M.length=1 := by
    have H:=xOnly_count I y x
    rw [co_symm I y x] at H
    change M.length+co I x y=deg I y at H
    omega
  obtain ⟨b,hbL⟩:=choose_member L (by omega)
  obtain ⟨f,hfM⟩:=choose_member M (by omega)
  have hbxy:I x b=true∧I y b=false := by simpa [xOnly] using (List.mem_filter.mp hbL).2
  have hfxy:I y f=true∧I x f=false := by simpa [xOnly] using (List.mem_filter.mp hfM).2
  have hbf:b≠f := by intro H; subst f; simp_all
  let W:=outside I c d
  let w:=W.length
  have hw : w=5*h+2+it I c d := by
    have H:=outside_size I c d
    rw [hb,hb] at H
    change w+(4*h+2)+(4*h+2)=13*h+6+it I c d at H
    omega
  have hout : ∀ v∈W,I v c=false∧I v d=false := by
    intro v hv
    have H:=(List.mem_filter.mp hv).2
    cases h1:I v c <;> cases h2:I v d <;> simp_all
  have hxyW : x∉W∧y∉W := by
    constructor
    · intro H; have :=(hout x H).1; simp_all
    · intro H; have :=(hout y H).1; simp_all
  have hhit : ∀ v∈W, I v a=false → I v b=true∧I v f=true := by
    intro v hv hva
    have hx:v≠x := fun he=>hxyW.1 (he ▸ hv)
    have hy:v≠y := fun he=>hxyW.2 (he ▸ hv)
    obtain ⟨p,hvp,hxp⟩:=co_hit I v x (hc v x hx)
    obtain ⟨q,hvq,hyq⟩:=co_hit I v y (hc v y hy)
    have hpY:I y p=false := by
      cases hp:I y p
      · rfl
      · have H:=both_three I x y c d a hcd hac had hcb hdb hab hco p (by simp [evenBoth,hxp,hp])
        rcases H with rfl|rfl|rfl <;> simp_all [hout v hv]
    have hqX:I x q=false := by
      cases hq:I x q
      · rfl
      · have H:=both_three I x y c d a hcd hac had hcb hdb hab hco q (by simp [evenBoth,hyq,hq])
        rcases H with rfl|rfl|rfl <;> simp_all [hout v hv]
    have hpL:p∈L := List.mem_filter.mpr ⟨by simp [vs],by simp [xOnly,hxp,hpY]⟩
    have hqM:q∈M := List.mem_filter.mpr ⟨by simp [vs],by simp [xOnly,hyq,hqX]⟩
    rw [singleton_member L hL p b hpL hbL] at hvp
    rw [singleton_member M hM q f hqM hfM] at hvq
    exact ⟨hvp,hvq⟩
  have hWbound : rs I W a+2≤bs I a := by
    unfold rs bs
    change sn ((vs (13*h+6)).filter (fun v=> !(I v c || I v d))) (fun v=>E I v a)+2≤_

    rw [sn_filter]
    have H : sn (vs (13*h+6)) (fun v=>(if !(I v c || I v d) then E I v a else 0)+(if v=x then 1 else 0)+(if v=y then 1 else 0)) ≤ sn (vs (13*h+6)) (fun v=>E I v a) := by
      apply sn_le; intro v hv
      by_cases hx:v=x
      · subst v; simp [hxc,E,hxa,hxy]
      by_cases hy:v=y
      · subst v; simp [hyc,E,hya,hx]
      simp [hx,hy]
      split <;> omega
    rw [sn_add,sn_add,sn_single,sn_single] at H
    omega
  have hit : w≤rs I W a+it I b f := by
    have H : sn W (fun _=>1) ≤ sn W (fun v=>E I v a+E I v b*E I v f) := by
      apply sn_le; intro v hv
      cases ha':I v a
      · have hh:=hhit v hv ha'
        simp [E,ha',hh.1,hh.2]
      · simp [E,ha']
    rw [sn_const,Nat.mul_one,sn_add] at H
    have HU := filtered_upper (vs (13*h+6)) (fun v=> !(I v c || I v d)) (fun v=>E I v b*E I v f)
    change sn W _≤it I b f at HU
    change w≤rs I W a+_ at H
    omega
  have hup:=hmax b f hbf
  rw [hb a] at hWbound
  omega

theorem pair_rigid (h : Fin 14) (hh : 1≤h.val) (I : Incidence (13*h.val+6))
    (hb : ∀ c,bs I c=4*h.val+2) (hd : ∀ v,4≤deg I v)
    (hc : ∀ v w,v≠w→1≤co I v w)
    (ht : sn (vs (13*h.val+6)) (deg I)=4*(13*h.val+6)+2)
    (c d : Fin 13) (hcd:c≠d) (hi : h.val+1≤it I c d)
    (hmax:∀ a b,a≠b→it I a b≤it I c d+h.val)
    (x y : Fin (13*h.val+6)) (hxy:x≠y) (hxdg:deg I x=4) (hydg:deg I y=4)
    (hxc:I x c=true) (hxd:I x d=true) (hyc:I y c=true) (hyd:I y d=true) :
    co I x y=4 := by
  have hmin : 2≤co I x y := by
    let L:=(vs 13).filter (evenBoth I x y)
    have hs:([c,d]:List (Fin 13)) ⊆ L := by
      intro a ha
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl
      · simp [L,vs,evenBoth,hxc,hyc]
      · simp [L,vs,evenBoth,hxd,hyd]
    have hn:([c,d]:List (Fin 13)).Nodup := by simp [hcd]
    have hlen:=hn.length_le_of_subset hs
    have hL:L.length=co I x y := both_count I x y
    simp at hlen
    omega
  have hmaxco:=co_le_deg I x y
  have hcases : co I x y=2∨co I x y=3∨co I x y=4 := by omega
  rcases hcases with h2|h3|h4
  · exact False.elim (lambda2 h hh I hb hd hc ht c d hcd hi x y hxdg hydg hxc hxd hyc hyd h2)
  · exact False.elim (lambda3 h.val I hb hc c d hcd hmax x y hxy hxdg hydg hxc hxd hyc hyd h3)
  · exact h4

#print axioms lambda2
#print axioms lambda3
#print axioms pair_rigid
theorem lambda2_all (h : Nat) (hh : 1≤h) (I : Incidence (13*h+6))
    (hb : ∀ c,bs I c=4*h+2) (hd : ∀ v,4≤deg I v)
    (hc : ∀ v w,v≠w→1≤co I v w) (ht : sn (vs (13*h+6)) (deg I)=4*(13*h+6)+2)
    (c d : Fin 13) (hcd:c≠d) (hi : h+1≤it I c d)
    (x y : Fin (13*h+6)) (hxdg:deg I x=4) (hydg:deg I y=4)
    (hxc:I x c=true) (hxd:I x d=true) (hyc:I y c=true) (hyd:I y d=true)
    (hco:co I x y=2) : False := by
  let W:=outside I c d
  let w:=W.length
  let e:=sn W (fun v=>deg I v-4)
  have hw : 6*h+3≤w := by
    have hs:=outside_size I c d
    rw [hb,hb] at hs
    change w+(4*h+2)+(4*h+2)=13*h+6+it I c d at hs
    omega
  have he : e≤2 := by
    exact Nat.le_trans (filtered_upper _ _ _) (by rw [surplus_total I hd ht]; omega)
  have hU:=restricted_upper h hh I hb hd hc (fun v=> !(I v c || I v d))
  change sn ys (fun a=>sq (rs I W a)) ≤ w*(w-1)+w*(3*h-1)+(4*h+1)*e+4*w+e at hU
  let A:=(vs 13).filter (one I x y)
  let B:=(vs 13).filter (neither I x y)
  let α:=sn A (rs I W)
  let β:=sn B (rs I W)
  have hA:A.length=4 := by
    have H:=one_count I x y
    change A.length+_=_ at H
    rw [hco,hxdg,hydg] at H
    omega
  have hB:B.length=7 := by
    have H:=neither_count I x y
    change B.length+A.length+_=13 at H
    omega
  have hout : ∀ v∈W,I v c=false∧I v d=false := by
    intro v hv
    have H:=(List.mem_filter.mp hv).2
    cases h1:I v c <;> cases h2:I v d <;> simp_all
  have hboth : ∀ v∈W,∀ a,evenBoth I x y a=true→E I v a=0 := by
    intro v hv a ha
    rcases both_two I x y c d hcd hxc hxd hyc hyd hco a ha with rfl|rfl
    · simp [E,(hout v hv).1]
    · simp [E,(hout v hv).2]
  have hα : 2*w≤α := by
    unfold α A rs
    rw [sn_swap]
    rw [show 2*w=sn W (fun _=>2) by rw [sn_const]; change _=w*2; omega]
    apply sn_le; intro v hv
    have hx: v≠x := by intro heq; subst v; have :=(hout x hv).1; simp_all
    have hy: v≠y := by intro heq; subst v; have :=(hout y hv).1; simp_all
    have hsum : sn ((vs 13).filter (one I x y)) (fun a=>E I v a)=co I v x+co I v y := by
      rw [sn_filter]
      unfold co
      rw [←sn_add]
      apply sn_congr; intro a ha
      have hboth0 := hboth v hv a
      unfold one evenBoth E at *
      cases h1:I x a <;> cases h2:I y a <;> cases h3:I v a <;> simp_all
    rw [hsum]
    have :=hc v x hx
    have :=hc v y hy
    omega
  have hpart : ∀ f : Fin 13→Nat, (∀ a,evenBoth I x y a=true→f a=0) →
    sn A f+sn B f=sn ys f := by
    intro f hf
    unfold A B
    rw [sn_filter,sn_filter,←sn_add]
    apply sn_congr; intro a ha
    specialize hf a
    unfold one neither evenBoth at *
    cases h1:I x a <;> cases h2:I y a <;> simp_all
  have hzero : ∀ a,evenBoth I x y a=true→rs I W a=0 := by
    intro a ha
    unfold rs
    rw [sn_congr _ _ (fun _=>0) (fun v hv=>hboth v hv a ha),sn_const,Nat.mul_zero]
  have htot : α+β=4*w+e := by
    unfold α β
    rw [hpart _ hzero,rs_sum]
    calc
      _ = sn W (fun v=>4+(deg I v-4)) := by apply sn_congr; intro v hv; have :=hd v; omega
      _ = _ := by rw [sn_add,sn_const]; change w*4+e=_; omega
  have hcA:=cauchy_list A (rs I W)
  have hcB:=cauchy_list B (rs I W)
  rw [hA] at hcA
  rw [hB] at hcB
  change α*α≤_ at hcA
  change β*β≤_ at hcB
  have hsq:=hpart (fun a=>sq (rs I W a)) (fun a ha=>by simp [sq,hzero a ha])
  unfold sq at hsq hU
  have hL : 7*α*α+4*β*β ≤ 28*sn ys (fun a=>rs I W a*rs I W a) := by rw [show 7*α*α=7*(α*α) by ac_rfl,show 4*β*β=4*(β*β) by ac_rfl]; omega
  have hLL := cauchy_partition α β w e hα htot (by omega) he
  have hgap:=scalar_gap_all h w e hh hw he
  omega


theorem pair_rigid_all (h : Nat) (hh : 1≤h) (I : Incidence (13*h+6))
    (hb : ∀ c,bs I c=4*h+2) (hd : ∀ v,4≤deg I v)
    (hc : ∀ v w,v≠w→1≤co I v w)
    (ht : sn (vs (13*h+6)) (deg I)=4*(13*h+6)+2)
    (c d : Fin 13) (hcd:c≠d) (hi : h+1≤it I c d)
    (hmax:∀ a b,a≠b→it I a b≤it I c d+h)
    (x y : Fin (13*h+6)) (hxy:x≠y) (hxdg:deg I x=4) (hydg:deg I y=4)
    (hxc:I x c=true) (hxd:I x d=true) (hyc:I y c=true) (hyd:I y d=true) :
    co I x y=4 := by
  have hmin : 2≤co I x y := by
    let L:=(vs 13).filter (evenBoth I x y)
    have hs:([c,d]:List (Fin 13)) ⊆ L := by
      intro a ha
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl
      · simp [L,vs,evenBoth,hxc,hyc]
      · simp [L,vs,evenBoth,hxd,hyd]
    have hn:([c,d]:List (Fin 13)).Nodup := by simp [hcd]
    have hlen:=hn.length_le_of_subset hs
    have hL:L.length=co I x y := both_count I x y
    simp at hlen
    omega
  have hmaxco:=co_le_deg I x y
  have hcases : co I x y=2∨co I x y=3∨co I x y=4 := by omega
  rcases hcases with h2|h3|h4
  · exact False.elim (lambda2_all h hh I hb hd hc ht c d hcd hi x y hxdg hydg hxc hxd hyc hyd h2)
  · exact False.elim (lambda3 h I hb hc c d hcd hmax x y hxy hxdg hydg hxc hxd hyc hyd h3)
  · exact h4


#print axioms lambda2_all
#print axioms pair_rigid_all
end ThirdD0Pair
