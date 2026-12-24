import ThirdD0Moments
namespace ThirdD0Final
open ComponentEnvelope CrossSupply CrossCounts GeneralForest ThirdCollisionBase
local notation "ys" => vs 13
variable {N : Nat}

def lowIn (I : Incidence N) (c d : Fin 13) (v : Fin N) : Nat := if deg I v=4 ∧ I v c=true ∧ I v d=true then 1 else 0

theorem low_le_inter (I : Incidence N) (c d : Fin 13) (hd : ∀v,4≤deg I v) :
    it I c d≤sn (vs N) (lowIn I c d)+sn (vs N) (fun v=>deg I v-4) := by
  unfold it
  have hs := sn_le (vs N) (fun v=>E I v c*E I v d) (fun v=>lowIn I c d v+(deg I v-4)) (by
    intro v hv
    have hh:=hd v
    unfold lowIn E
    by_cases he : deg I v=4 <;> cases hc:I v c <;> cases ht:I v d <;> simp [he] <;> omega)
  rw [sn_add] at hs
  exact hs

theorem max_value (g : Fin 13→Nat) : ∃ a,∀ b,g b≤g a := by
  classical
  have aux : ∀ L : List (Fin 13), L≠[]→∃ m∈L,∀ l∈L,g l≤g m := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih =>
      intro _
      by_cases hL:L=[]
      · subst L; exact ⟨a,by simp,by simp⟩
      · obtain ⟨m,hm,hmmax⟩ := ih hL
        by_cases ha:g a≤g m
        · refine ⟨m,by simp [hm],?_⟩
          intro l hl; rcases List.mem_cons.mp hl with rfl|hl
          · exact ha
          · exact hmmax l hl
        · refine ⟨a,by simp,?_⟩
          intro l hl; rcases List.mem_cons.mp hl with rfl|hl
          · omega
          · exact Nat.le_trans (hmmax l hl) (by omega)
  obtain ⟨m,_,hm⟩ := aux ys (by decide)
  exact ⟨m,fun l=>hm l (List.mem_finRange _)⟩

theorem low_heavy_cap (h : Nat) (hh : 1≤h) (I : Incidence (13*h+6))
    (hb : ∀c,bs I c=4*h+2) (hc : ∀v w,v≠w→1≤co I v w) (v : Fin (13*h+6)) (hv : deg I v=4) :
    rowOff (vs (13*h+6)) (fun w=>heavy (co I v w)) v≤h-1 := by
  have hs := sn_le (vs (13*h+6)) (fun w=>3*(if w=v then 0 else heavy (co I v w)))
    (fun w=>if w=v then 0 else excess (co I v w)) (by intro w _; by_cases he:w=v <;> simp [he,three_heavy])
  rw [sn_mul] at hs
  have hp := ThirdD0Moments.row_repeat I (4*h+2) hb hc v
  change 3*rowOff (vs (13*h+6)) (fun w=>heavy (co I v w)) v≤rowOff (vs (13*h+6)) (fun w=>excess (co I v w)) v at hs
  rw [hv] at hp
  omega

theorem rigid_low_small (h : Nat) (hh : 1≤h) (I : Incidence (13*h+6))
    (hb : ∀c,bs I c=4*h+2) (hc : ∀v w,v≠w→1≤co I v w) (c d : Fin 13)
    (hr : ∀x y,x≠y→deg I x=4→deg I y=4→I x c=true→I x d=true→I y c=true→I y d=true→co I x y=4) :
    sn (vs (13*h+6)) (lowIn I c d)≤h := by
  classical
  apply Classical.byContradiction
  intro hn
  have hex : ∃x,deg I x=4 ∧ I x c=true ∧ I x d=true := by
    apply Classical.byContradiction
    intro he
    have hz : ∀x,lowIn I c d x=0 := by
      intro x
      have hnot : ¬(deg I x=4 ∧ I x c=true ∧ I x d=true) := fun hp=>he ⟨x,hp⟩
      simp [lowIn,hnot]
    have hs := sn_congr (vs (13*h+6)) (lowIn I c d) (fun _=>0) (fun x _=>hz x)
    rw [sn_const,Nat.mul_zero] at hs
    omega
  obtain ⟨x,hx,xc,xd⟩ := hex
  have hcap := low_heavy_cap h hh I hb hc x hx
  have hp := sn_le (vs (13*h+6)) (fun y=>if y=x then 0 else lowIn I c d y)
      (fun y=>if y=x then 0 else heavy (co I x y)) (by
        intro y _
        by_cases he:y=x
        · simp [he]
        · by_cases hy : deg I y=4 ∧ I y c=true ∧ I y d=true
          · have hco := hr x y (Ne.symm he) hx hy.1 xc xd hy.2.1 hy.2.2
            simp [he,lowIn,hy,hco,heavy]
          · simp [he,lowIn,hy])
  have hs := sn_split (lowIn I c d) x
  have hl : lowIn I c d x=1 := by simp [lowIn,hx,xc,xd]
  rw [hl] at hs
  change _≤rowOff (vs (13*h+6)) (fun y=>heavy (co I x y)) x at hp
  omega

theorem final_obstruction (h : Nat) (hh : 1≤h) (I : Incidence (13*h+6))
    (hb : ∀c,bs I c=4*h+2) (hd : ∀v,4≤deg I v) (hc : ∀v w,v≠w→1≤co I v w)
    (ht : sn (vs (13*h+6)) (deg I)=4*(13*h+6)+2)
    (rigid : ∀ c d,c≠d→h+1≤it I c d→(∀a b,a≠b→it I a b≤it I c d+h)→
      ∀x y,x≠y→deg I x=4→deg I y=4→I x c=true→I x d=true→I y c=true→I y d=true→co I x y=4) : False := by
  classical
  let N:=13*h+6
  let X:=sn (vs N) (fun v=>deg I v-4)
  have hx : X=2 := by
    have hs := sn_congr (vs N) (fun v=>deg I v-4+4) (deg I) (fun v _=>by have :=hd v; omega)
    rw [sn_add,sn_const,show (vs N).length=N from List.length_finRange,ht] at hs
    change X+N*4=4*N+2 at hs
    omega
  let g (c d : Fin 13) := if d=c then 0 else it I c d
  have he (c : Fin 13) := max_value (g c)
  let md (c : Fin 13) := Classical.choose (he c)
  have hmd (c : Fin 13) := Classical.choose_spec (he c)
  obtain ⟨a,ha⟩ := max_value (fun c=>g c (md c))
  let b:=md a
  let T:=g a b
  have hmax (c d : Fin 13) (hne:c≠d) : it I c d≤T := by
    have h1:=hmd c d
    have h2:=ha c
    change g c d≤g c (md c) at h1
    change g c (md c)≤T at h2
    have hg : g c d=it I c d := by simp [g,Ne.symm hne]
    omega
  have hT : T≤h+2 := by
    apply Classical.byContradiction
    intro hn
    have hab : a≠b := by
      intro heq
      have hg : T=0 := by simp [T,g,heq]
      omega
    have hg : T=it I a b := by simp [T,g,Ne.symm hab]
    have hr := rigid a b hab (by omega) (fun c d hne=>by have :=hmax c d hne; omega)
    have hsmall := rigid_low_small h hh I hb hc a b hr
    change sn (vs N) (lowIn I a b)≤h at hsmall
    have hlarge := low_le_inter I a b hd
    change it I a b≤sn (vs N) (lowIn I a b)+X at hlarge
    omega
  let H (c : Fin 13) := sn (vs N) (fun v=>E I v c*(if deg I v=4 then 0 else 1))
  have hH : sn ys H≤10 := by
    unfold H
    rw [sn_swap]
    have he : sn (vs N) (fun v=>sn ys (fun c=>E I v c*(if deg I v=4 then 0 else 1)))=
        sn (vs N) (fun v=>deg I v*(if deg I v=4 then 0 else 1)) := by
      apply sn_congr; intro v _; exact FullBlocks.sn_mul_right ys (E I v) _
    rw [he]
    have hpoint (v : Fin N) : deg I v*(if deg I v=4 then 0 else 1)≤5*(deg I v-4) := by
      have hv:=hd v
      by_cases hv4:deg I v=4 <;> simp [hv4] <;> omega
    have hs:=sn_le (vs N) _ _ (fun v _=>hpoint v)
    rw [sn_mul] at hs
    change _≤5*X at hs
    omega
  have hz : ∃ c,H c=0 := by
    apply Classical.byContradiction
    intro hn
    have hpoint (c : Fin 13) : 1≤H c := by apply Classical.byContradiction; intro hN; exact hn ⟨c,by omega⟩
    have hs := sn_le ys (fun _=>1) H (fun c _=>hpoint c)
    rw [sn_const,show (ys).length=13 from List.length_finRange] at hs
    omega
  obtain ⟨c,hc0⟩ := hz
  have hlow (v : Fin N) (hv:I v c=true) : deg I v=4 := by
    apply Classical.byContradiction
    intro hn
    have h1 : E I v c*(if deg I v=4 then 0 else 1)=1 := by simp [E,hv,hn]
    have h2 : 1≤H c := member_le_sum _ _ (List.mem_map.mpr ⟨v,List.mem_finRange _,h1⟩)
    omega
  have hrow : sn ys (it I c)=4*(4*h+2) := by
    rw [it_row]
    have he : sn (vs N) (fun v=>E I v c*deg I v)=sn (vs N) (fun v=>4*E I v c) := by
      apply sn_congr; intro v _
      cases hv:I v c
      · simp [E,hv]
      · simp [E,hv,hlow v hv]
    rw [he,sn_mul]
    change 4*bs I c=4*(4*h+2)
    rw [hb c]
  have hex : ∃d,d≠c ∧ h+1≤it I c d := by
    apply Classical.byContradiction
    intro hn
    have hpoint (d : Fin 13) : (if d=c then 0 else it I c d)≤(if d=c then 0 else h) := by
      by_cases he:d=c
      · simp [he]
      · have hl : it I c d≤h := by apply Classical.byContradiction; intro hp; exact hn ⟨d,he,by omega⟩
        simpa [he] using hl
    have hs := sn_le ys _ _ (fun d _=>hpoint d)
    have hs1 := sn_split (it I c) c
    rw [it_diag,hb c] at hs1
    have hs2 := sn_split (fun _ : Fin 13=>h) c
    rw [sn_const,show (ys).length=13 from List.length_finRange] at hs2
    omega
  obtain ⟨d,hdc,htcd⟩ := hex
  have hr := rigid c d (Ne.symm hdc) htcd (fun a b hne=>by have :=hmax a b hne; omega)
  have hsmall := rigid_low_small h hh I hb hc c d hr
  change sn (vs N) (lowIn I c d)≤h at hsmall
  have heq : sn (vs N) (lowIn I c d)=it I c d := by
    unfold it
    apply sn_congr; intro v _
    cases hv:I v c
    · simp [lowIn,E,hv]
    · have hd4:=hlow v hv
      cases hw:I v d <;> simp [lowIn,E,hv,hw,hd4]
  omega
#print axioms final_obstruction
end ThirdD0Final
