import SecondJumpBudget
namespace SecondJump
open ComponentEnvelope CrossSupply CrossCounts Capacity19 Capacity32 UniversalFourList UniversalCross UniversalCap GeneralForest GeneralForest.Tree

theorem main_degree (h : Fin 28) (hh : 2≤h.val) (f : LayerMap (n h.val))
    (hc : covers f) (hr : ∀ c,rank (f c)≤k h.val-1)
    (m : Fin 13→Fin (n h.val)) (hm : ∀ c l,size (f c) l≤size (f c) (m c))
    (hQ : sn cs (fun c=>k h.val-size (f c) (m c))≤h.val+1) :
    sn cs (fun c=>k h.val-size (f c) (m c))≤1 := by
  classical
  let N := n h.val
  let K := k h.val
  let q (c : Fin 13) := K-size (f c) (m c)
  have hN : 0<N := by unfold N n; omega
  letI : NeZero N := ⟨by omega⟩
  have hK : 1≤K := (scalar_h h hh).1
  let deg (v : Fin N) := sn cs (fun c=>if f c v=m c then 1 else 0)
  change sn cs q≤h.val+1 at hQ
  have hsize (c : Fin 13) : size (f c) (m c)≤K := size_bound (f c) K (hr c) hK _
  have hpos (c : Fin 13) : 1≤size (f c) (m c) := main_positive (f c) (m c) (hm c)
  have hremainder (c : Fin 13) : rank (f c)-(size (f c) (m c)-1)≤q c := by
    unfold q
    have hh := hr c
    change rank (f c)≤K-1 at hh
    have := hpos c; omega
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
    have hKmul : 3*(K-1)=12*h.val := by unfold K k; omega
    rw [hKmul] at hmul
    have hnval : N+12=13*h.val+15 := by unfold N n; omega
    change (fullSizes f v).sum≥N+12 at hcover
    rw [hnval] at hcover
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
  change sn cs q≤1
  have hn4 : N*4=52*h.val+12 := by unfold N n; omega
  have hk13 : 13*K=52*h.val+13 := by unfold K k; omega
  rw [hn4] at htot
  rw [hk13] at hsum
  omega

def DeletedCover (N K : Nat) : Prop :=
  ∃ (d : Fin N) (L : List (List (Fin N))), L.length=13 ∧
    (∀ B∈L,B.Nodup∧B.length≤K) ∧
    ∀ v w : Fin N,v≠d→w≠d→v≠w→∃ B∈L,v∈B∧w∈B

/-- External ordinary covering theorem: deleting any distinguished point and padding
    shorter blocks gives thirteen K-subsets covering N−1 points. -/
def PublishedCover (h : Nat) := ¬DeletedCover (n h) (k h)

theorem sum_two_le {N : Nat} (g : Fin N→Nat) (a b : Fin N) (hab : a≠b) :
    g a+g b≤sn (vs N) g := by
  have hr := sn_split g a
  have hs := member_le_sum ((vs N).map (fun l=>if l=a then 0 else g l))
    (if b=a then 0 else g b) (List.mem_map.mpr ⟨b,List.mem_finRange _,rfl⟩)
  change (if b=a then 0 else g b)≤sn (vs N) (fun l=>if l=a then 0 else g l) at hs
  simp [Ne.symm hab] at hs
  omega

theorem deleted_cover (h : Fin 28) (hh : 2≤h.val)
    (f : LayerMap (n h.val)) (hc : covers f) (hr : ∀ c,rank (f c)≤k h.val-1)
    (m : Fin 13→Fin (n h.val)) (hm : ∀ c l,size (f c) l≤size (f c) (m c))
    (hQ : sn cs (fun c=>k h.val-size (f c) (m c))≤1) :
    DeletedCover (n h.val) (k h.val) := by
  classical
  let N := n h.val
  let K := k h.val
  let q (c : Fin 13) := K-size (f c) (m c)
  have hN : 0<N := by unfold N n; omega
  letI : NeZero N := ⟨by omega⟩
  have hK : 1≤K := (scalar_h h hh).1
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

theorem actual_reduction (h : Fin 28) (hh : 2≤h.val) (colour : Colouring (n h.val) 13)
    (hs : SymmetricColouring colour)
    (hcap : ∀ (c : Fin 13) (R : Fin (n h.val)→Fin (n h.val)→Prop), GraphTree R → graphColourEdges colour c R≤k h.val-1) :
    DeletedCover (n h.val) (k h.val) := by
  letI : NeZero (n h.val) := ⟨by unfold n; omega⟩
  have hr (c : Fin 13) : rank (components colour c)≤k h.val-1 := by
    obtain ⟨R,hR,he⟩ := (monochromatic_tree_exact_conventional colour hs c).2
    have hh := hcap c R hR
    rw [he,←SignatureBridge.componentCount_eq_signature colour hs c] at hh
    exact hh
  have hc : covers (actualLayers colour) := by
    intro v w
    exact ⟨colour v w,components_consistent colour hs v w⟩
  let f := actualLayers colour
  have he (c : Fin 13) := exists_max_size (f c)
  let m (c : Fin 13) := Classical.choose (he c)
  have hm (c : Fin 13) := Classical.choose_spec (he c)
  exact deleted_cover h hh f hc hr m hm (main_degree h hh f hc hr m hm (main_deficit_budget h hh f hc hr m hm))

theorem conditional_lower (h : Fin 28) (hh : 2≤h.val) (published : PublishedCover h.val)
    (colour : Colouring (n h.val) 13) (hs : SymmetricColouring colour) :
    ∃ c : Fin 13,∃ R : Fin (n h.val)→Fin (n h.val)→Prop,GraphTree R ∧ k h.val≤graphColourEdges colour c R := by
  classical
  apply Classical.byContradiction
  intro hn
  apply published
  apply actual_reduction h hh colour hs
  intro c R hR
  apply Classical.byContradiction
  intro hbad
  exact hn ⟨c,R,hR,by omega⟩

theorem conditional_exact (h : Fin 28) (hh : 2≤h.val) (published : PublishedCover h.val) :
    SmallExact.Exact (n h.val) (k h.val) := by
  have hf : TreeUpperRestriction.F (n h.val)=k h.val := by
    exact (show ∀ h : Fin 28, TreeUpperRestriction.F (n h.val)=k h.val from by decide) h
  constructor
  · exact conditional_lower h hh published
  · rw [←hf]
    exact TreeUpperRestriction.upper_all (n h.val) (by unfold n; omega)

#print axioms main_degree
#print axioms deleted_cover
#print axioms actual_reduction
#print axioms conditional_exact
end SecondJump
