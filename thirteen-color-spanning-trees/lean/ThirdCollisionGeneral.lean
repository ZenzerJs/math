import ThirdCollisionBase
namespace ThirdCollisionBase
open ComponentEnvelope CrossSupply CrossCounts GeneralForest FullBlocks
local notation "ys" => vs 13

theorem lower_scalar_all (h j : Nat) : 2*h*j≤coll j+h*(h+1) := by
  unfold coll
  by_cases hj : j=0
  · simp [hj]
  by_cases hjh : j≤h
  · let a := j-1
    let b := h-j
    have he : j=a+1 := by unfold a; omega
    have hf : h=a+1+b := by unfold b; omega
    rw [show j-1=a from rfl,he,hf]
    grind
  · let a := j-h-1
    have he : j=h+a+1 := by unfold a; omega
    have hf : j-1=h+a := by omega
    rw [hf,he]
    grind

theorem scalar_collision_gap_all (h : Nat) (hh : 1≤h) (D : Nat) (hD : 1≤D ∧ D≤2) :
  let N:=13*h+6
  let K:=4*h+2
  39*K*K+6*D*(D+1)+3*N*(h-1)+6*h*(2-D)+156*h*(h+1) <
    3*(4*N+2-D+N*(N-1)+(2*K-D)*D)+2*h*(12*N+8*(2-D)) := by
  dsimp only
  let a := h-1
  have he : h=a+1 := by unfold a; omega
  rw [he,show a+1-1=a by omega]
  have hd : D=1 ∨ D=2 := by omega
  rcases hd with rfl|rfl <;> simp only [show 2-1=1 by decide,show 2-2=0 by decide] <;>
    (repeat first | rw [show 13*(a+1)+6-1=13*(a+1)+5 by omega] | rw [show 4*(13*(a+1)+6)+2-1=4*(13*(a+1)+6)+1 by omega] | rw [show 4*(13*(a+1)+6)+2-2=4*(13*(a+1)+6) by omega] | rw [show 2*(4*(a+1)+2)-1=8*(a+1)+3 by omega] | rw [show 2*(4*(a+1)+2)-2=8*(a+1)+2 by omega])
  all_goals simp [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] <;> grind
theorem collision_obstruction_all (h : Nat) (hh : 1≤h) (I : Incidence (13*h+6))
    (D : Nat) (hD : 1≤D ∧ D≤2) (hb : ∀ c,bs I c≤4*h+2)
    (hdeg : ∀ v,4≤deg I v) (eps : Fin (13*h+6)→Nat)
    (hcover : ∀ v,13*h+5≤rowOff (vs (13*h+6)) (fun w=>positive (co I v w)) v+eps v)
    (heps : sn (vs (13*h+6)) eps≤D*(D+1))
    (hT : sn (vs (13*h+6)) (deg I)=4*(13*h+6)+2-D)
    (hB : sn ys (fun c=>sq (bs I c))+(2*(4*h+2)-D)*D≤13*(4*h+2)*(4*h+2)) : False := by
  let N := 13*h+6
  let K := 4*h+2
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
  have hheavy : H≤N*(h-1)+S+2*h*X := by
    have hd := sn_le (vs N) (fun v=>rowOff (vs N) (fun w=>heavy (co I v w)) v)
      (fun v=>h-1+eps v+2*h*(deg I v-4))
      (fun v _=>point_heavy_bound h hh I hb (fun v=>⟨hdeg v,hd5 v⟩) eps hcover v)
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
  have hlo : 2*h*M≤Q+156*h*(h+1) := by
    have he := off_le ys (fun c d=>2*h*it I c d)
      (fun c d=>coll (it I c d)+h*(h+1)) (fun c _ d _ _=>by
        exact lower_scalar_all h (it I c d))
    rw [off_mul,off_add,off_const,←collision_identity] at he
    change 2*h*M≤Q+13*(13-1)*(h*(h+1)) at he
    simpa [Nat.mul_assoc] using he
  have hb3 := Nat.mul_le_mul_left 3 hB
  rw [Nat.mul_add] at hb3
  have hb3' : 3*B+3*((2*K-D)*D)≤39*K*K := by simpa only [←Nat.mul_assoc] using hb3
  have heps6 := Nat.mul_le_mul_left 6 heps
  have hs := scalar_collision_gap_all h hh D hD
  change 39*K*K+6*D*(D+1)+3*N*(h-1)+6*h*(2-D)+156*h*(h+1) <
    3*(4*N+2-D+N*(N-1)+(2*K-D)*D)+2*h*(12*N+8*(2-D)) at hs
  rw [←hT,←hXsmall,←hM] at hs
  have hH := Nat.mul_le_mul_left 3 hheavy
  simp only [Nat.mul_add] at hH
  have hH' : 3*H≤3*N*(h-1)+3*S+6*h*X := by simpa only [←Nat.mul_assoc] using hH
  have hS' : 6*S≤6*D*(D+1) := by simpa [Nat.mul_assoc] using heps6
  -- Compare aggregated upper and lower collision counts.
  omega

#print axioms lower_scalar_all
#print axioms scalar_collision_gap_all
#print axioms collision_obstruction_all
end ThirdCollisionBase
