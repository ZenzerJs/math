import FullBlocks
namespace ThirdCollisionBase
open ComponentEnvelope CrossSupply CrossCounts GeneralForest FullBlocks
variable {N : Nat}
local notation "C" => Fin 13
local notation "ys" => vs 13
abbrev Incidence (N : Nat) := Fin N→C→Bool
def E (I : Incidence N) (v : Fin N) (c : C) : Nat := if I v c then 1 else 0
def deg (I : Incidence N) (v : Fin N) := sn ys (E I v)
def bs (I : Incidence N) (c : C) := sn (vs N) (fun v=>E I v c)
def co (I : Incidence N) (v w : Fin N) := sn ys (fun c=>E I v c*E I w c)
def it (I : Incidence N) (c d : C) := sn (vs N) (fun v=>E I v c*E I v d)
def sq (k : Nat) := k*k
def coll (k : Nat) := k*(k-1)
def excess (k : Nat) := k-1

def off {A : Type} [DecidableEq A] (L : List A) (f : A→A→Nat) : Nat := ds L (fun a b=>if b=a then 0 else f a b)
def rowOff {A : Type} [DecidableEq A] (L : List A) (f : A→Nat) (a : A) : Nat := sn L (fun b=>if b=a then 0 else f b)

theorem off_add {A : Type} [DecidableEq A] (L : List A) (f g : A→A→Nat) : off L (fun a b=>f a b+g a b)=off L f+off L g := by
  unfold off
  rw [show ds L (fun a b=>if b=a then 0 else f a b+g a b)=ds L (fun a b=>(if b=a then 0 else f a b)+(if b=a then 0 else g a b)) by
    apply Nat.le_antisymm <;> apply ds_le <;> intro a ha b hb <;> by_cases h:b=a <;> simp [h],ds_add]

theorem off_mul {A : Type} [DecidableEq A] (L : List A) (k : Nat) (f : A→A→Nat) : off L (fun a b=>k*f a b)=k*off L f := by
  unfold off
  rw [show ds L (fun a b=>if b=a then 0 else k*f a b)=ds L (fun a b=>k*(if b=a then 0 else f a b)) by
    apply Nat.le_antisymm <;> apply ds_le <;> intro a ha b hb <;> by_cases h:b=a <;> simp [h],ds_mul]

theorem off_le {A : Type} [DecidableEq A] (L : List A) (f g : A→A→Nat) (h : ∀ a∈L,∀ b∈L,b≠a→f a b≤g a b) : off L f≤off L g := by
  unfold off; apply ds_le
  intro a ha b hb
  by_cases he:b=a
  · simp [he]
  · simpa [he] using h a ha b hb he

theorem ds_split {n : Nat} (f : Fin n→Fin n→Nat) : ds (vs n) f=off (vs n) f+sn (vs n) (fun a=>f a a) := by
  unfold off ds
  have h : ∀ a, sn (vs n) (f a)=sn (vs n) (fun b=>if b=a then 0 else f a b)+f a a := by
    intro a
    rw [sn_split (f a) a,Nat.add_comm]
  rw [sn_congr _ _ _ (fun a _=>h a),sn_add]

theorem off_const {n : Nat} (k : Nat) : off (vs n) (fun _ _=>k)=n*(n-1)*k := by
  have h := ds_split (fun (_ _ : Fin n)=>k)
  rw [ds_const,sn_const] at h
  have hl : (vs n).length=n := List.length_finRange
  rw [hl] at h
  cases n with
  | zero => simp [off,ds,vs,sn]
  | succ n =>
    have he : (n+1)*((n+1)*k)=(n+1)*n*k+(n+1)*k := by
      simp [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] <;> omega
    simp only [Nat.add_sub_cancel] at h ⊢
    omega

theorem co_diag (I : Incidence N) (v : Fin N) : co I v v=deg I v := by
  unfold co deg; apply sn_congr; intro c hc; unfold E; cases I v c <;> simp

theorem it_diag (I : Incidence N) (c : C) : it I c c=bs I c := by
  unfold it bs; apply sn_congr; intro v hv; unfold E; cases I v c <;> simp

theorem co_symm (I : Incidence N) (v w : Fin N) : co I v w=co I w v := by
  unfold co; apply sn_congr; intro c hc; exact Nat.mul_comm _ _

theorem co_le_deg (I : Incidence N) (v w : Fin N) : co I v w≤deg I v := by
  unfold co deg; apply sn_le; intro c hc; unfold E; cases I v c <;> cases I w c <;> simp

theorem incidence_sum (I : Incidence N) : sn (vs N) (deg I)=sn ys (bs I) := sn_swap _ _ _

theorem co_row (I : Incidence N) (v : Fin N) : sn (vs N) (co I v)=sn ys (fun c=>E I v c*bs I c) := by
  unfold co; rw [sn_swap]; apply sn_congr; intro c hc; exact sn_mul (vs N) (E I v c) _

theorem it_row (I : Incidence N) (c : C) : sn ys (it I c)=sn (vs N) (fun v=>E I v c*deg I v) := by
  unfold it; rw [sn_swap]; apply sn_congr; intro v hv; exact sn_mul ys (E I v c) _

theorem co_sum (I : Incidence N) : ds (vs N) (co I)=sn ys (fun c=>sq (bs I c)) := by
  unfold ds
  rw [sn_congr _ _ _ (fun v _=>co_row I v),sn_swap]
  apply sn_congr; intro c hc; exact sn_mul_right (vs N) _ _

theorem it_sum (I : Incidence N) : ds ys (it I)=sn (vs N) (fun v=>sq (deg I v)) := by
  unfold ds
  rw [sn_congr _ _ _ (fun c _=>it_row I c),sn_swap]
  apply sn_congr; intro v hv; exact sn_mul_right ys _ _

theorem sq_count (I : Incidence N) : ds (vs N) (fun v w=>sq (co I v w))=ds ys (fun c d=>sq (it I c d)) := by
  unfold ds sq co it
  have h1 : sn (vs N) (fun v=>sn (vs N) (fun w=>sn ys (fun c=>E I v c*E I w c)*sn ys (fun c=>E I v c*E I w c))) =
    sn (vs N) (fun v=>sn (vs N) (fun w=>sn ys (fun c=>sn ys (fun d=>E I v c*E I w c*(E I v d*E I w d))))) := by
    apply sn_congr; intro v hv; apply sn_congr; intro w hw; exact sn_product _ _ _ _
  rw [h1,sn_transpose]
  apply sn_congr; intro c hc; apply sn_congr; intro d hd
  change _=sn (vs N) (fun v=>E I v c*E I v d)*sn (vs N) (fun v=>E I v c*E I v d)
  rw [sn_product]
  apply sn_congr; intro v hv; apply sn_congr; intro w hw
  ac_rfl

theorem sq_identity (k : Nat) : sq k=coll k+k := by
  cases k with
  | zero => decide
  | succ k => simp [sq,coll,Nat.mul_add,Nat.add_mul] <;> omega

theorem collision_identity (I : Incidence N) : off (vs N) (fun v w=>coll (co I v w))=off ys (fun c d=>coll (it I c d)) := by
  have hsq := sq_count I
  change ds (vs N) (fun v w=>sq (co I v w))=ds (vs 13) (fun c d=>sq (it I c d)) at hsq
  rw [ds_split (fun v w=>sq (co I v w)),ds_split (fun c d=>sq (it I c d))] at hsq
  have hvs : sn (vs N) (fun v=>sq (co I v v))=sn (vs N) (fun v=>sq (deg I v)) := sn_congr _ _ _ (fun v _=>by rw [co_diag])
  have hcs : sn ys (fun c=>sq (it I c c))=sn ys (fun c=>sq (bs I c)) := sn_congr _ _ _ (fun c _=>by rw [it_diag])
  rw [hvs,hcs] at hsq
  have hco := co_sum I
  rw [ds_split (co I),sn_congr _ _ _ (fun v _=>co_diag I v)] at hco
  have hit := it_sum I
  change ds (vs 13) (it I)=_ at hit
  rw [ds_split (it I),sn_congr _ _ _ (fun c _=>it_diag I c)] at hit
  have he1 : off (vs N) (fun v w=>sq (co I v w))=off (vs N) (fun v w=>coll (co I v w))+off (vs N) (co I) := by simp only [sq_identity,off_add]
  have he2 : off ys (fun c d=>sq (it I c d))=off ys (fun c d=>coll (it I c d))+off ys (it I) := by simp only [sq_identity,off_add]
  rw [he1,he2] at hsq
  have hi := incidence_sum I
  omega

def positive (k : Nat) := if 0<k then 1 else 0
def heavy (k : Nat) := if 4≤k then 1 else 0
def five (k : Nat) := if k=5 then 1 else 0
def high (k : Nat) := if 5≤k then 1 else 0

theorem excess_identity (k : Nat) : excess k+positive k=k := by
  unfold excess positive; by_cases h:0<k <;> simp [h] <;> omega

theorem three_heavy (k : Nat) : 3*heavy k≤excess k := by
  unfold heavy excess; split <;> omega

theorem collision_upper (k : Nat) (hk : k≤5) : coll k≤3*excess k+3*heavy k+5*five k := by
  exact (show ∀ k : Fin 6,coll k.val≤3*excess k.val+3*heavy k.val+5*five k.val from by decide) ⟨k,by omega⟩

theorem collision_lower (k : Nat) : 4*k≤coll k+6 := by
  by_cases h:k≤4
  · exact (show ∀ k : Fin 5,4*k.val≤coll k.val+6 from by decide) ⟨k,by omega⟩
  · unfold coll; have hh := Nat.mul_le_mul_left k (show 4≤k-1 by omega); omega

theorem deg_collision_lower (k : Nat) (h : 4≤k) (h6 : k≤6) : 8*k≤coll k+20 := by
  exact (show ∀ k : Fin 7,4≤k.val → 8*k.val≤coll k.val+20 from by decide) ⟨k,by omega⟩ h

theorem two_distinct_sum {n : Nat} (g : Fin n→Nat) (v w : Fin n) (hne : v≠w) : g v+g w≤sn (vs n) g := by
  rw [sn_split g v]
  have hh : (if w=v then 0 else g w)≤sn (vs n) (fun w=>if w=v then 0 else g w) := member_le_sum _ _ (List.mem_map.mpr ⟨w,List.mem_finRange _,rfl⟩)
  simp [Ne.symm hne] at hh
  omega



theorem off_row_occ (I : Incidence N) (K : Nat) (hb : ∀ c,bs I c≤K) (v : Fin N) :
    rowOff (vs N) (co I v) v≤(K-1)*deg I v := by
  have hh := sn_le ys (fun c=>E I v c*bs I c) (fun c=>K*E I v c) (by
    intro c hc
    rw [Nat.mul_comm K]
    exact Nat.mul_le_mul_left _ (hb c))
  rw [←co_row,sn_mul] at hh
  change sn (vs N) (co I v)≤K*deg I v at hh
  rw [sn_split (co I v) v,co_diag] at hh
  unfold rowOff
  rw [Nat.sub_mul,Nat.one_mul]
  omega

theorem point_heavy_bound (h : Nat) (hh : 1≤h) (I : Incidence (13*h+6))
    (hb : ∀ c,bs I c≤4*h+2) (hdeg : ∀ v,4≤deg I v ∧ deg I v≤5)
    (eps : Fin (13*h+6)→Nat)
    (hcover : ∀ v,13*h+5≤rowOff (vs (13*h+6)) (fun w=>positive (co I v w)) v+eps v)
    (v : Fin (13*h+6)) :
    rowOff (vs (13*h+6)) (fun w=>heavy (co I v w)) v≤h-1+eps v+2*h*(deg I v-4) := by
  have hs := sn_le (vs (13*h+6)) (fun w=>3*(if w=v then 0 else heavy (co I v w)))
    (fun w=>if w=v then 0 else excess (co I v w)) (by
      intro w hw
      by_cases he:w=v
      · simp [he]
      · simpa [he] using three_heavy (co I v w))
  rw [sn_mul] at hs
  have he := sn_congr (vs (13*h+6)) (fun w=>(if w=v then 0 else excess (co I v w))+
      (if w=v then 0 else positive (co I v w))) (fun w=>if w=v then 0 else co I v w) (by
        intro w hw
        by_cases he:w=v <;> simp [he,excess_identity])
  rw [sn_add] at he
  have ho := off_row_occ I (4*h+2) hb v
  change sn (vs (13*h+6)) (fun w=>if w=v then 0 else co I v w)≤(4*h+2-1)*deg I v at ho
  have hp := hcover v
  change 13*h+5≤sn (vs (13*h+6)) (fun w=>if w=v then 0 else positive (co I v w))+eps v at hp
  change sn (vs (13*h+6)) (fun w=>if w=v then 0 else heavy (co I v w))≤_
  have hd := hdeg v
  have hc : deg I v=4 ∨ deg I v=5 := by omega
  rcases hc with hc|hc
  · rw [hc] at ho ⊢
    simp at ho ⊢
    omega
  · rw [hc] at ho ⊢
    simp at ho ⊢
    omega

theorem collision_upper4 (k : Nat) (hk : k≤4) :
    coll k≤3*excess k+3*heavy k := by
  exact (show ∀ k : Fin 5,coll k.val≤3*excess k.val+3*heavy k.val from by decide) ⟨k,by omega⟩

theorem it_le_bs (I : Incidence N) (c d : C) : it I c d≤bs I c := by
  unfold it bs; apply sn_le; intro v hv; unfold E; cases I v c <;> cases I v d <;> simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lower_scalar : ∀ h : Fin 14, ∀ j : Fin 55,
    2*h.val*j.val≤coll j.val+h.val*(h.val+1) := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scalar_collision_gap : ∀ h : Fin 14, 1≤h.val → ∀ D : Fin 3, 1≤D.val →
  let N:=13*h.val+6
  let K:=4*h.val+2
  39*K*K+6*D.val*(D.val+1)+3*N*(h.val-1)+6*h.val*(2-D.val)+156*h.val*(h.val+1) <
    3*(4*N+2-D.val+N*(N-1)+(2*K-D.val)*D.val)+2*h.val*(12*N+8*(2-D.val)) := by decide

theorem collision_obstruction (h : Fin 14) (hh : 1≤h.val) (I : Incidence (13*h.val+6))
    (D : Nat) (hD : 1≤D ∧ D≤2) (hb : ∀ c,bs I c≤4*h.val+2)
    (hdeg : ∀ v,4≤deg I v) (eps : Fin (13*h.val+6)→Nat)
    (hcover : ∀ v,13*h.val+5≤rowOff (vs (13*h.val+6)) (fun w=>positive (co I v w)) v+eps v)
    (heps : sn (vs (13*h.val+6)) eps≤D*(D+1))
    (hT : sn (vs (13*h.val+6)) (deg I)=4*(13*h.val+6)+2-D)
    (hB : sn ys (fun c=>sq (bs I c))+(2*(4*h.val+2)-D)*D≤13*(4*h.val+2)*(4*h.val+2)) : False := by
  let N := 13*h.val+6
  let K := 4*h.val+2
  let T := sn (vs N) (deg I)
  let X := sn (vs N) (fun v=>deg I v-4)
  let B := sn ys (fun c=>sq (bs I c))
  let S := sn (vs N) eps
  let P := off (vs N) (fun v w=>positive (co I v w))
  let Z := off (vs N) (fun v w=>excess (co I v w))
  let H := off (vs N) (fun v w=>heavy (co I v w))
  let Q := off (vs N) (fun v w=>coll (co I v w))
  let M := off ys (it I)
  change T=4*N+2-D at hT
  change B+(2*K-D)*D≤13*K*K at hB
  change S≤D*(D+1) at heps
  have hX : X+4*N=T := by
    unfold X T
    have he := sn_congr (vs N) (fun v=>(deg I v-4)+4) (deg I)
      (fun v _=>by have :=hdeg v; omega)
    rw [sn_add,sn_const] at he
    simpa [vs,Nat.mul_comm] using he
  have hXsmall : X=2-D := by omega
  have hd5 (v : Fin N) : deg I v≤5 := by
    have hs : deg I v-4≤X := member_le_sum _ _ (List.mem_map.mpr ⟨v,List.mem_finRange _,rfl⟩)
    omega
  have hc4 (v w : Fin N) (hne : v≠w) : co I v w≤4 := by
    have h1 := co_le_deg I v w
    have h2 : co I v w≤deg I w := by rw [co_symm]; exact co_le_deg I w v
    have hs := two_distinct_sum (fun v=>deg I v-4) v w hne
    change _≤X at hs
    omega
  have hheavy : H≤N*(h.val-1)+S+2*h.val*X := by
    have hd := sn_le (vs N) (fun v=>rowOff (vs N) (fun w=>heavy (co I v w)) v)
      (fun v=>h.val-1+eps v+2*h.val*(deg I v-4))
      (fun v _=>point_heavy_bound h.val hh I hb (fun v=>⟨hdeg v,hd5 v⟩) eps hcover v)
    rw [sn_add,sn_add,sn_const,sn_mul] at hd
    simpa [H,off,ds,rowOff,vs,Nat.mul_comm,S,X,Nat.mul_left_comm] using hd
  have hco := co_sum I
  rw [ds_split,sn_congr _ _ _ (fun v _=>co_diag I v)] at hco
  change off (vs N) (co I)+T=B at hco
  have hsum : Z+P=off (vs N) (co I) := by
    have heq : off (vs N) (fun v w=>excess (co I v w)+positive (co I v w))=off (vs N) (co I) :=
      Nat.le_antisymm (off_le _ _ _ (by intro v hv w hw hn; rw [excess_identity]; exact Nat.le_refl _))
        (off_le _ _ _ (by intro v hv w hw hn; rw [excess_identity]; exact Nat.le_refl _))
    rw [off_add] at heq
    exact heq
  have hcover_sum : N*(N-1)≤P+S := by
    have hh' := sn_le (vs N) (fun _=>N-1)
      (fun v=>rowOff (vs N) (fun w=>positive (co I v w)) v+eps v)
      (fun v _=>by have he := hcover v; change N-1≤_ at he; exact he)
    rw [sn_const,sn_add] at hh'
    simpa [P,S,off,ds,rowOff,vs,Nat.mul_comm] using hh'
  have hup : Q≤3*Z+3*H := by
    have he := off_le (vs N) (fun v w=>coll (co I v w))
      (fun v w=>3*excess (co I v w)+3*heavy (co I v w)) (fun v _ w _ hn=>collision_upper4 _ (hc4 v w (Ne.symm hn)))
    rw [off_add,off_mul,off_mul] at he
    exact he
  have him := it_sum I
  rw [ds_split,sn_congr _ _ _ (fun c _=>it_diag I c)] at him
  have hI := incidence_sum I
  change T=sn ys (bs I) at hI
  have hdsq : sn (vs N) (fun v=>sq (deg I v))=sn (vs N) (fun v=>coll (deg I v))+T := by
    simp only [sq_identity,sn_add,T]
  rw [hdsq,←hI] at him
  change M+T=sn (vs N) (fun v=>coll (deg I v))+T at him
  have hM : M=12*N+8*X := by
    have he := sn_congr (vs N) (fun v=>coll (deg I v)) (fun v=>12+8*(deg I v-4)) (fun v _=>by
        have h4 := hdeg v; have h5 := hd5 v
        have he : deg I v=4 ∨ deg I v=5 := by omega
        rcases he with h|h <;> rw [h] <;> decide)
    rw [sn_add,sn_const,sn_mul] at he
    -- The preceding rewrites already evaluated the constant sum.
    simpa [X,vs,Nat.mul_comm] using (show M=sn (vs N) (fun v=>coll (deg I v)) from by omega).trans he
  have hlo : 2*h.val*M≤Q+156*h.val*(h.val+1) := by
    have he := off_le ys (fun c d=>2*h.val*it I c d)
      (fun c d=>coll (it I c d)+h.val*(h.val+1)) (fun c _ d _ _=>by
        have hle := it_le_bs I c d
        have hK := hb c
        have hj : it I c d<55 := by have hh := h.isLt; omega
        exact lower_scalar h ⟨it I c d,hj⟩)
    rw [off_mul,off_add,off_const,←collision_identity] at he
    change 2*h.val*M≤Q+13*(13-1)*(h.val*(h.val+1)) at he
    simpa [Nat.mul_assoc] using he
  have hb3 := Nat.mul_le_mul_left 3 hB
  rw [Nat.mul_add] at hb3
  have hb3' : 3*B+3*((2*K-D)*D)≤39*K*K := by simpa only [←Nat.mul_assoc] using hb3
  have heps6 := Nat.mul_le_mul_left 6 heps
  have hs := scalar_collision_gap h hh ⟨D,by omega⟩ hD.1
  change 39*K*K+6*D*(D+1)+3*N*(h.val-1)+6*h.val*(2-D)+156*h.val*(h.val+1) <
    3*(4*N+2-D+N*(N-1)+(2*K-D)*D)+2*h.val*(12*N+8*(2-D)) at hs
  rw [←hT,←hXsmall,←hM] at hs
  have hH := Nat.mul_le_mul_left 3 hheavy
  simp only [Nat.mul_add] at hH
  have hH' : 3*H≤3*N*(h.val-1)+3*S+6*h.val*X := by simpa only [←Nat.mul_assoc] using hH
  have hS' : 6*S≤6*D*(D+1) := by simpa [Nat.mul_assoc] using heps6
  -- Compare aggregated upper and lower collision counts.
  omega
#print axioms collision_identity
#print axioms scalar_collision_gap
#print axioms collision_obstruction
end ThirdCollisionBase
