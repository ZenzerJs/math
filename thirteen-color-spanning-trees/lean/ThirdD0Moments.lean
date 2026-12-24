import ThirdCollisionBase
namespace ThirdD0Moments
open ComponentEnvelope FullBlocks CrossSupply GeneralForest ThirdCollisionBase

theorem two_mul_le_squares (a b : Nat) : 2*(a*b)≤a*a+b*b := by
  by_cases h:a≤b
  · have he : b=a+(b-a) := by omega
    rw [he]
    grind
  · have he : a=b+(a-b) := by omega
    rw [he]
    grind

theorem cauchy_list {A : Type} (L : List A) (f : A→Nat) :
    (sn L f)*(sn L f)≤L.length*sn L (fun a=>f a*f a) := by
  have he := ds_le L (fun a b=>2*(f a*f b)) (fun a b=>f a*f a+f b*f b)
    (fun a _ b _=>two_mul_le_squares (f a) (f b))
  rw [ds_mul,ds_add] at he
  have hp : ds L (fun a b=>f a*f b)=sn L f*sn L f := (sn_product L L f f).symm
  rw [hp] at he
  have ha : ds L (fun a b=>f a*f a)=L.length*sn L (fun a=>f a*f a) := by
    unfold ds
    rw [sn_congr _ _ _ (fun a _=>sn_const _ _),sn_mul]
  have hb : ds L (fun a b=>f b*f b)=L.length*sn L (fun a=>f a*f a) := by
    unfold ds
    rw [sn_const]
  rw [ha,hb] at he
  omega

#print axioms cauchy_list

open CrossCounts
variable {N : Nat}
def rs (I : Incidence N) (W : List (Fin N)) (c : Fin 13) := sn W (fun v=>E I v c)

theorem rs_sum (I : Incidence N) (W : List (Fin N)) :
    sn (vs 13) (rs I W) = sn W (deg I) := sn_swap _ _ _

theorem rs_sq (I : Incidence N) (W : List (Fin N)) :
    sn (vs 13) (fun c=>sq (rs I W c)) = ds W (co I) := by
  unfold sq rs ds co
  symm
  rw [sn_congr W _ (fun v=>sn (vs 13) (fun c=>sn W (fun w=>E I v c*E I w c))) (fun v _=>sn_swap _ _ _),sn_swap]
  apply sn_congr; intro c hc
  exact (sn_product W W (fun v=>E I v c) (fun w=>E I w c)).symm

theorem sn_single_list {A : Type} [DecidableEq A] (L : List A) (hn : L.Nodup) (a : A) (ha : a∈L) (k : Nat) :
  sn L (fun b=>if b=a then k else 0)=k := by
  induction L with
  | nil => simp at ha
  | cons b L ih =>
    have h := List.nodup_cons.mp hn
    simp only [List.mem_cons] at ha
    change (if b=a then k else 0)+sn L (fun b=>if b=a then k else 0)=k
    rcases ha with rfl | ha
    · have hz : sn L (fun t=>if t=a then k else 0)=0 := by
        rw [sn_congr _ _ (fun _=>0) (fun t ht=>ite_eq_right (fun he : t=a=>h.1 (he ▸ ht))),sn_const,Nat.mul_zero]
      simp [hz]
    · rw [ite_eq_right (fun he : b=a=>h.1 (he.symm ▸ ha)),ih h.2 ha]
      omega

theorem ds_split_list {A : Type} [DecidableEq A] (L : List A) (hn : L.Nodup) (f : A→A→Nat) :
  ds L f=off L f+sn L (fun a=>f a a) := by
  unfold off ds
  rw [←sn_add]
  apply sn_congr; intro a ha
  rw [←sn_single_list L hn a ha (f a a),←sn_add]
  apply sn_congr; intro b hb
  by_cases h:b=a <;> simp [h]

theorem off_const_list {A : Type} [DecidableEq A] (L : List A) (hn : L.Nodup) :
  off L (fun _ _=>1)=L.length*(L.length-1) := by
  have h := ds_split_list L hn (fun _ _=>1)
  rw [ds_const,sn_const,Nat.mul_one] at h
  have he : L.length*L.length=L.length*(L.length-1)+L.length := by
    cases hL:L.length with
    | zero => simp
    | succ n => simp [Nat.mul_add]
  omega

theorem row_repeat (I : Incidence N) (K : Nat) (hb : ∀ c,bs I c=K) (hc : ∀ v w,v≠w→1≤co I v w)
    (v : Fin N) :
    rowOff (vs N) (fun w=>excess (co I v w)) v + (N-1) + deg I v=K*deg I v := by
  have h := co_row I v
  rw [sn_congr _ _ (fun c=>E I v c*K) (fun c _=>by rw [hb c]),sn_mul_right] at h
  have hs:=sn_split (co I v) v
  rw [co_diag] at hs
  have hr : rowOff (vs N) (co I v) v =
      rowOff (vs N) (fun w=>excess (co I v w)) v+(N-1) := by
    unfold rowOff
    have hh : sn (vs N) (fun b=>if b=v then 0 else 1)=N-1 := by
      have hz:=sn_split (fun (_:Fin N)=>1) v
      rw [sn_const,Nat.mul_one,show (vs N).length=N from List.length_finRange] at hz
      omega
    rw [←hh,←sn_add]
    apply sn_congr; intro w hw
    by_cases he:w=v
    · simp [he]
    · simp [he,excess]
      have :=hc v w (Ne.symm he)
      omega
  unfold rowOff at hr ⊢
  change _=deg I v*K at h
  rw [Nat.mul_comm (deg I v) K] at h
  omega

theorem filtered_upper {A : Type} (L : List A) (p : A→Bool) (f : A→Nat) :
  sn (L.filter p) f ≤ sn L f := by
  rw [sn_filter]
  apply sn_le
  intro a ha
  split <;> omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scalar_gap (h : Fin 14) (w : Fin 176) (e : Fin 3) (hh : 1≤h.val)
    (hw : 6*h.val+3≤w.val) (hw2 : w.val≤13*h.val+6) :
    28*(w.val*(w.val-1)+w.val*(3*h.val-1)+(4*h.val+1)*e.val+4*w.val+e.val)
      < 7*(2*w.val)*(2*w.val)+4*(2*w.val+e.val)*(2*w.val+e.val) := by
  revert h w e hh hw hw2
  exact (by decide : ∀ h : Fin 14, ∀ w : Fin 176, ∀ e : Fin 3,
    1≤h.val → 6*h.val+3≤w.val → w.val≤13*h.val+6 →
    28*(w.val*(w.val-1)+w.val*(3*h.val-1)+(4*h.val+1)*e.val+4*w.val+e.val)
      < 7*(2*w.val)*(2*w.val)+4*(2*w.val+e.val)*(2*w.val+e.val))

set_option maxHeartbeats 0 in
theorem scalar_gap_all (h w e : Nat) (hh : 1≤h) (hw : 6*h+3≤w) (he : e≤2) :
    28*(w*(w-1)+w*(3*h-1)+(4*h+1)*e+4*w+e) <
    7*(2*w)*(2*w)+4*(2*w+e)*(2*w+e) := by
  let t:=h-1
  let m:=w-(6*h+3)
  have ht:h=t+1 := by dsimp [t]; omega
  have hm:w=6*(t+1)+3+m := by dsimp [m]; omega
  rw [ht,hm,show 6*(t+1)+3+m-1=6*t+8+m by omega,show 3*(t+1)-1=3*t+2 by omega]
  have hcases:e=0∨e=1∨e=2 := by omega
  rcases hcases with rfl|rfl|rfl
  all_goals grind

#print axioms scalar_gap_all
end ThirdD0Moments
