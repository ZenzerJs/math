import SecondJumpGeneral
namespace MainWeighted
open ComponentEnvelope GeneralForest CrossSupply

private theorem si_add {A : Type} (l : List A) (f g : A→Int) :
    si l (fun a=>f a+g a)=si l f+si l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [si] at ih ⊢; omega

private theorem si_neg {A : Type} (l : List A) (f : A→Int) :
    si l (fun a=>-f a)= -(si l f) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [si] at ih ⊢; omega

private theorem si_sub {A : Type} (l : List A) (f g : A→Int) :
    si l (fun a=>f a-g a)=si l f-si l g := by
  have he := si_add l f (fun a=>-g a)
  rw [si_neg] at he
  simpa [Int.sub_eq_add_neg] using he

private theorem si_swap {A B : Type} (l : List A) (r : List B) (f : A→B→Int) :
    si l (fun a=>si r (f a))=si r (fun b=>si l (fun a=>f a b)) := by
  induction l with
  | nil => induction r with
    | nil => rfl
    | cons b bs ih => simp [si] at ih ⊢; exact ih
  | cons a as ih =>
    change si r (f a)+si as (fun x=>si r (f x))=si r (fun b=>f a b+si as (fun a=>f a b))
    rw [ih,si_add]

private theorem si_le {A : Type} (l : List A) (f g : A→Int)
    (h : ∀ a∈l,f a≤g a) : si l f≤si l g := by
  induction l with
  | nil => simp [si]
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih (fun b hb=>h b (by simp [hb]))
    simp [si] at h2 ⊢; omega

private theorem si_congr {A : Type} (l : List A) (f g : A→Int)
    (h : ∀ a∈l,f a=g a) : si l f=si l g := by
  unfold si; congr 1; exact List.map_congr_left h

private theorem si_mul {A : Type} (l : List A) (k : Int) (g : A→Int) :
    si l (fun a=>k*g a)=k*si l g := by
  induction l with
  | nil => simp [si]
  | cons a l ih => simp [si] at ih ⊢; rw [ih,Int.mul_add]

private theorem si_const {A : Type} (l : List A) (k : Int) :
    si l (fun _=>k)=(l.length:Int)*k := by
  induction l with
  | nil => simp [si]
  | cons a l ih => simp [si] at ih ⊢; rw [ih]; grind

private theorem si_ofNat {A : Type} (l : List A) (f : A→Nat) :
    si l (fun a=>(f a:Int))=(sn l f:Int) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [si,sn] at ih ⊢; exact ih

private theorem si_indicator {A : Type} (l : List A) (P : A→Bool) :
    si l (fun a=>if P a then 1 else 0)=((l.filter P).length:Int) := by
  rw [si_congr _ _ (fun a=>((if P a then 1 else 0 : Nat):Int))
    (by intro a _; by_cases he:P a <;> simp [he]),si_ofNat,sn_indicator]

private theorem si_weight {A : Type} (l : List A) (P : A→Bool) (k : Int) :
    si l (fun a=>if P a then k else 0)=((l.filter P).length:Int)*k := by
  rw [si_congr _ _ (fun a=>k*(if P a then 1 else 0)) (by intro a _; by_cases he:P a <;> simp [he]),si_mul,si_indicator,Int.mul_comm]

private theorem si_split {A : Type} (l : List A) (P : A→Bool) (g : A→Int) :
    si l g=si (l.filter P) g+si (l.filter (fun a=> !P a)) g := by
  induction l with
  | nil => rfl
  | cons a as ih => cases he:P a <;> simp [si,he] at ih ⊢ <;> omega

private theorem si_erase {A : Type} [DecidableEq A] (l : List A) (a : A) (ha : a∈l) (g : A→Int) :
    si l g=g a+si (l.erase a) g := by
  have h := List.perm_cons_erase ha
  have hs : ∀ {u v : List Int}, u.Perm v→u.sum=v.sum := by
    intro u v hp
    induction hp with
    | nil => rfl
    | cons a h ih => simp [ih]
    | swap a b l => simp; omega
    | trans h1 h2 ih1 ih2 => exact ih1.trans ih2
  have he := hs (h.map g)
  simpa [si] using he

private theorem int_nonneg_sq (x : Int) : 0≤x*x := by
  by_cases hx : 0≤x
  · exact Int.mul_nonneg hx hx
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem weight_block (h z S : Int) (hs : S=4*h ∨ S=4*h+1) :
    (z-h)*(S-z)≤3*h*(z-h) := by
  let d:=z-h
  have hz : z=h+d := by unfold d; omega
  have hp : 0≤d*d := int_nonneg_sq d
  rcases hs with hs|hs
  · rw [hs,hz]
    grind
  · have hp' : 0≤d*(d-1) := by
      by_cases hd : 0≤d
      · by_cases hzero : d=0
        · simp [hzero]
        · exact Int.mul_nonneg hd (by omega)
      · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    rw [hs,hz]
    grind

theorem weight_full_block (h z : Int) :
    (z-h)*(4*h+1-z)≤3*h*(z-h)+min (z-h) 0 := by
  let d:=z-h
  have hz : z=h+d := by unfold d; omega
  have hp : 0≤d*d := int_nonneg_sq d
  by_cases hd : d≤0
  · rw [show min (z-h) 0=d from Int.min_eq_left hd,hz]
    grind
  · have hp' : 0≤d*(d-1) := Int.mul_nonneg (by omega) (by omega)
    rw [show min (z-h) 0=0 from Int.min_eq_right (by unfold d at hd; omega),hz]
    grind

variable {N : Nat}

def degree (I : Fin 13→Fin N→Bool) (v : Fin N) := sn cs (fun c=>if I c v then 1 else 0)
def block (I : Fin 13→Fin N→Bool) (c : Fin 13) := (vs N).filter (I c)
def blockSize (I : Fin 13→Fin N→Bool) (c : Fin 13) := (block I c).length

theorem degree_sum (I : Fin 13→Fin N→Bool) :
    sn (vs N) (degree I)=sn cs (blockSize I) := by
  unfold degree blockSize block
  rw [sn_swap]
  apply sn_congr; intro c _
  exact sn_indicator _ _

theorem degree_local (I : Fin 13→Fin N→Bool) (c : Fin 13) (x : Fin N) :
    sn (cs.erase c) (fun j=>if I j x then 1 else 0)=degree I x-(if I c x then 1 else 0) := by
  unfold degree
  have h := List.perm_cons_erase (List.mem_finRange c)
  have he := (h.map (fun j=>if I j x then (1:Nat) else 0)).sum_nat
  change sn cs _=(if I c x then 1 else 0)+sn (cs.erase c) _ at he
  omega

theorem block_pair_cover_weight (I : Fin 13→Fin N→Bool) (c0 : Fin 13) (x : Fin N)
    (hx : I c0 x=false)
    (hcover : ∀ y∈block I c0, ∃ c, I c x=true ∧ I c y=true) :
    (block I c0).length≤sn (cs.erase c0) (fun c=>if I c x then ((block I c0).filter (I c)).length else 0) := by
  let M := block I c0
  let C := cs.erase c0
  let g (c : Fin 13) (y : Fin N) : Nat := if I c x && I c y then 1 else 0
  have hpoint (y : Fin N) (hy : y∈M) : 1≤sn C (fun c=>g c y) := by
    obtain ⟨c,hcx,hcy⟩ := hcover y hy
    have hne : c≠c0 := by intro he; subst c; rw [hx] at hcx; contradiction
    have hm : c∈C := (List.nodup_finRange 13).mem_erase_iff.mpr ⟨hne,List.mem_finRange _⟩
    have hs := member_le_sum (C.map (fun c=>g c y)) (g c y) (List.mem_map.mpr ⟨c,hm,rfl⟩)
    change g c y≤sn C _ at hs
    simp [g,hcx,hcy] at hs
    simpa [g] using hs
  have hs := sn_le M (fun _=>1) (fun y=>sn C (fun c=>g c y)) hpoint
  rw [sn_const,sn_swap] at hs
  have he (c : Fin 13) : sn M (g c)=if I c x then (M.filter (I c)).length else 0 := by
    by_cases hx': I c x
    · simp [g,hx',sn_indicator]
    · simp [g,hx',sn_const]
  rw [sn_congr _ _ _ (fun c _=>he c)] at hs
  simpa [M,C] using hs

/-- Weighted intersection contradiction; no external mathematical premise.
    The full block c0 has only degree-four vertices, and every outside vertex
    is covered against it by the main blocks. Two near-full size profiles:
    all degree4 and sizes k−1/k, or all sizes k and one outside high vertex. -/
theorem weighted_contradiction (h : Nat) (I : Fin 13→Fin (13*h+3)→Bool)
    (c0 : Fin 13) (hc0 : blockSize I c0=4*h+1)
    (hinside : ∀ v,I c0 v=true→degree I v=4)
    (hcover : ∀ x,I c0 x=false→∀ y∈block I c0,∃ c,I c x=true ∧ I c y=true)
    (hprofile :
      (∀ v,degree I v=4) ∧ (∀ c,blockSize I c=4*h ∨ blockSize I c=4*h+1) ∨
      (∃ v0,I c0 v0=false ∧ (∀ v,v≠v0→degree I v=4) ∧ (∀ c,blockSize I c=4*h+1))) :
    False := by
  classical
  let N := 13*h+3
  let C := cs.erase c0
  let M := block I c0
  let O := (vs N).filter (fun x=> !I c0 x)
  let t (c : Fin 13) := (M.filter (I c)).length
  let w (c : Fin 13) : Int := (t c:Int)-h
  let val (x : Fin N) : Int := si C (fun c=>if I c x then w c else 0)
  have hClen : C.length=12 := by unfold C cs; rw [List.length_erase_of_mem (List.mem_finRange c0),List.length_finRange]
  have hMlen : M.length=4*h+1 := hc0
  have hOlen : O.length=9*h+2 := by
    have hh := sn_filter_split (vs N) (I c0) (fun _=>1)
    rw [sn_const,sn_const,sn_const] at hh
    change (vs N).length*1=M.length*1+O.length*1 at hh
    rw [show (vs N).length=N from List.length_finRange,hMlen] at hh
    unfold N at hh; omega
  have hsumt : sn C t=12*h+3 := by
    have hi (c : Fin 13) : t c=sn M (fun x=>if I c x then 1 else 0) :=
      (sn_indicator M (I c)).symm
    rw [sn_congr _ _ _ (fun c _=>hi c),sn_swap]
    have he (x : Fin N) (hx : x∈M) : sn C (fun c=>if I c x then 1 else 0)=3 := by
      -- membership filter already has Bool predicate
      have hxE : I c0 x=true := (List.mem_filter.mp hx).2
      have hd := hinside x hxE
      have hj := degree_local I c0 x
      rw [hd,hxE] at hj
      simpa [C] using hj
    rw [sn_congr _ _ _ he,sn_const,hMlen]
    omega
  have hsumw : si C w=3 := by
    unfold w
    rw [si_sub,si_ofNat,hsumt,si_const,hClen]
    omega
  have hval (x : Fin N) (hx : x∈O) (hdeg : degree I x=4) : 1≤val x := by
    have hx' : I c0 x=false := by have he := (List.mem_filter.mp hx).2; simpa using he
    have hsum := block_pair_cover_weight I c0 x hx' (hcover x hx')
    change M.length≤sn C (fun c=>if I c x then t c else 0) at hsum
    rw [hMlen] at hsum
    have hdeg' := degree_local I c0 x
    rw [hdeg,hx'] at hdeg'
    have hsumdeg : sn C (fun c=>if I c x then 1 else 0)=4 := by simpa [C] using hdeg'
    unfold val w
    rw [si_congr _ _ (fun c=>(if I c x then (t c:Int) else 0)-(h:Int)*(if I c x then 1 else 0))
      (by intro c _; by_cases he:I c x <;> simp [he]),si_sub,si_mul]
    have hcast (g : Fin 13→Nat) (P : Fin 13→Bool) : si C (fun c=>if P c then (g c:Int) else 0)=(sn C (fun c=>if P c then g c else 0):Int) := by
      rw [si_congr _ _ (fun c=>((if P c then g c else 0 : Nat):Int)) (by intro c _; by_cases he:P c <;> simp [he]),si_ofNat]
    rw [hcast t (fun c=>I c x),show si C (fun c=>if I c x then 1 else 0)=(4:Int) by
      rw [←show (sn C (fun c=>if I c x then 1 else 0):Int)=4 by simp [hsumdeg]]
      exact hcast (fun _=>1) (fun c=>I c x)]
    omega
  have hsize (c : Fin 13) : ((O.filter (I c)).length:Int)=(blockSize I c:Int)-(t c:Int) := by
    have hh := sn_filter_split (vs N) (I c0) (fun x=>if I c x then 1 else 0)
    rw [sn_indicator,sn_indicator,sn_indicator] at hh
    change blockSize I c=t c+(O.filter (I c)).length at hh
    omega
  have htotal : si O val=si C (fun c=>w c*((blockSize I c:Int)-(t c:Int))) := by
    unfold val
    rw [si_swap]
    apply si_congr
    intro c _
    rw [si_weight,hsize c,Int.mul_comm]
  rcases hprofile with hlo|hhi
  · obtain ⟨hlow,hfull⟩ := hlo
    have hl := si_le O (fun _=>1) val (fun x hx=>hval x hx (hlow x))
    rw [si_const,hOlen,htotal] at hl
    have hu := si_le C (fun c=>w c*((blockSize I c:Int)-(t c:Int))) (fun c=>3*(h:Int)*w c) (by
      intro c _
      unfold w
      exact weight_block h (t c) (blockSize I c) (by rcases hfull c with he|he <;> rw [he] <;> omega))
    rw [si_mul,hsumw] at hu
    omega
  · obtain ⟨v0,hv0,hother,hfull⟩ := hhi
    let neg := si C (fun c=>min (w c) 0)
    have hv0O : v0∈O := List.mem_filter.mpr ⟨List.mem_finRange _,by simp [hv0]⟩
    have hv0low : neg≤val v0 := by
      apply si_le; intro c _
      by_cases hc : I c v0
      · simp [hc,Int.min_le_left]
      · simp [hc,Int.min_le_right]
    have hl := si_le (O.erase v0) (fun _=>1) val (by
      intro x hx
      have hnd : O.Nodup := (List.nodup_finRange _).filter _
      obtain ⟨hne,hxO⟩ := hnd.mem_erase_iff.mp hx
      exact hval x hxO (hother x hne))
    rw [si_const,List.length_erase_of_mem hv0O,hOlen] at hl
    have hsplit := si_erase O v0 hv0O val
    rw [htotal] at hsplit
    have hu := si_le C (fun c=>w c*((blockSize I c:Int)-(t c:Int))) (fun c=>3*(h:Int)*w c+min (w c) 0) (by
      intro c _
      unfold w
      rw [hfull c]
      push_cast
      exact weight_full_block h (t c))
    rw [si_add,si_mul,hsumw] at hu
    change _≤3*(h:Int)*3+neg at hu
    omega

#print axioms weighted_contradiction
end MainWeighted
