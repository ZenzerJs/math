import CrossCounts
namespace CrossSupply
open ComponentEnvelope CrossCounts GeneralForest

theorem sn_mul {A : Type} (xs : List A) (k : Nat) (g : A→Nat) :
    sn xs (fun a=>k*g a)=k*sn xs g := by
  induction xs with
  | nil => simp [sn]
  | cons a xs ih => simp [sn] at ih ⊢; rw [ih,Nat.mul_add]

theorem sn_split {n : Nat} (g : Fin n→Nat) (r : Fin n) :
    sn (vs n) g=g r+sn (vs n) (fun l=>if l=r then 0 else g l) := by
  have h : sn (vs n) (fun l=>if l=r then g r else 0)=g r := by
    have hh := sn_weight (vs n) (fun l=>decide (r=l)) (g r)
    rw [one_label] at hh
    rw [sn_congr _ _ (fun l=>if r=l then g r else 0) (by
      intro l hl
      by_cases h : l=r
      · subst l; rfl
      · simp [h,Ne.symm h])]
    simpa only [decide_eq_true_eq,Nat.one_mul] using hh
  rw [←h,←sn_add]
  apply sn_congr; intro l hl; by_cases he : l=r <;> simp [he]

variable {n : Nat}
theorem bucketOn_le (X : List (Fin n)) (hX : X.Nodup) (f : Fin n→Fin n) (l : Fin n) :
    (bucketsOn X f l).length≤size f l := by
  have hnd : (bucketsOn X f l).Nodup := List.filter_sublist.nodup hX
  have hsub : bucketsOn X f l ⊆ bucket f l := by
    intro v hv
    have he := (List.mem_filter.mp hv).2
    simp [bucket,of_decide_eq_true he]
  exact hnd.length_le_of_subset hsub

theorem bucketOn_erase (v : Fin n) (f : Fin n→Fin n) (l : Fin n) :
    bucketsOn ((vs n).erase v) f l=(bucket f l).erase v := by
  unfold bucketsOn bucket vs
  exact List.erase_filter.symm

theorem root_size (v : Fin n) (f : Fin n→Fin n) :
    (bucketsOn ((vs n).erase v) f (f v)).length=size f (f v)-1 := by
  rw [bucketOn_erase,List.length_erase_of_mem (by simp [bucket])]
  rfl

theorem other_size (v : Fin n) (f : Fin n→Fin n) (l : Fin n) (hl : l≠f v) :
    (bucketsOn ((vs n).erase v) f l).length=size f l := by
  rw [bucketOn_erase,List.erase_of_not_mem (by simp [bucket,Ne.symm hl])]
  rfl

def layerCross (X : List (Fin n)) (p : Fin n→Fin 4) (f : Fin n→Fin n) :=
  sn (vs n) (fun l=>orderedCross (bucketsOn X f l) p)

theorem general_layer_cap (X : List (Fin n)) (hx : X.Nodup) (p : Fin n→Fin 4)
    (f : Fin n→Fin n) (hr : n-componentCount f≤4) : layerCross X p f≤18 := by
  have hc (l : Fin n) : 2*orderedCross (bucketsOn X f l) p≤9*(size f l-1) := by
    have hlen := bucketOn_le X hx f l
    have hs := size_bound f 5 hr (by decide) l
    rw [ordered_eq_cross]
    have hh := (bucket_capacity ((bucketsOn X f l).map p) (by simp; omega)).1
    simp only [List.length_map] at hh
    omega
  have hh := sn_le (vs n) _ _ (fun l _=>hc l)
  rw [sn_mul,sn_mul] at hh
  have hi := rankIdentity f
  unfold layerCross
  omega

theorem small_bucket (X : List (Fin n)) (hx : X.Nodup) (p : Fin n→Fin 4)
    (f : Fin n→Fin n) (l : Fin n) (hs : size f l≤2) : orderedCross (bucketsOn X f l) p≤2*(size f l-1) := by
  have hlen := bucketOn_le X hx f l
  rw [ordered_eq_cross]
  have h : ∀ a b c d q : Fin 3, a.val+b.val+c.val+d.val=q.val →
      a.val*(q.val-a.val)+b.val*(q.val-b.val)+c.val*(q.val-c.val)+d.val*(q.val-d.val)≤2*(q.val-1) := by decide
  let Y := (bucketsOn X f l).map p
  have hY : Y.length≤2 := by simp [Y]; omega
  have he := countsum Y
  rw [sum_fin4] at he
  have hh := h ⟨counts Y 0,by have :=count_le_length Y 0; omega⟩ ⟨counts Y 1,by have:=count_le_length Y 1; omega⟩
    ⟨counts Y 2,by have:=count_le_length Y 2; omega⟩ ⟨counts Y 3,by have:=count_le_length Y 3; omega⟩ ⟨Y.length,by omega⟩ he
  change cross Y≤_
  unfold cross
  rw [sum_fin4]
  simp only at hh
  have hp : Y.length≤size f l := by simpa [Y] using hlen
  omega

theorem through_layer_cap (v : Fin n) (p : Fin n→Fin 4) (d : Fin 4) (f : Fin n→Fin n)
    (hr : n-componentCount f≤4) (ha : 3≤size f (f v)-1)
    (hassign : ∀ w, p w=d → f w=f v) :
    layerCross ((vs n).erase v) p f ≤
    6*((size f (f v)-1)-counts (((vs n).erase v).map p) d)+2*(4-(size f (f v)-1)) := by
  let X := (vs n).erase v
  let a := size f (f v)-1
  let b := counts (X.map p) d
  have hX : X.Nodup := (List.nodup_finRange n).erase _
  have ha4 : a≤4 := by have :=size_bound f 5 hr (by decide) (f v); omega
  have hroot (l : Fin n) (hl : l≠f v) : size f l≤2 := by
    have hi := rankIdentity f
    rw [sn_split (fun l=>size f l-1) (f v)] at hi
    have hm : (if l=f v then 0 else size f l-1)≤sn (vs n) (fun l=>if l=f v then 0 else size f l-1) :=
      member_le_sum _ _ (List.mem_map.mpr ⟨l,List.mem_finRange _,rfl⟩)
    simp [hl] at hm
    omega
  have hcroot : orderedCross (bucketsOn X f (f v)) p≤6*(a-b) := by
    rw [ordered_eq_cross]
    let Y := bucketsOn X f (f v)
    have hY : Y.length=a := root_size v f
    have hcount : counts (Y.map p) d=b := by
      unfold b Y bucketsOn
      rw [count_eq_filter,count_eq_filter,List.filter_filter]
      congr 1
      apply List.filter_congr
      intro w hw
      by_cases h : p w=d
      · simp [h,hassign w h]
      · simp [h]
    have hh := through_capacity (Y.map p) (by simp [hY,ha4]) d
    rw [List.length_map,hY,hcount] at hh
    exact hh
  have hrest := sn_le (vs n)
    (fun l=>if l=f v then 0 else orderedCross (bucketsOn X f l) p)
    (fun l=>2*(if l=f v then 0 else size f l-1))
    (by
      intro l hl
      by_cases he : l=f v
      · simp [he]
      · simpa [he] using small_bucket X hX p f l (hroot l he))
  rw [sn_mul] at hrest
  have hi := rankIdentity f
  rw [sn_split (fun l=>size f l-1) (f v)] at hi
  unfold layerCross
  rw [sn_split (fun l=>orderedCross (bucketsOn X f l) p) (f v)]
  change orderedCross (bucketsOn X f (f v)) p + _ ≤ 6*(a-b)+2*(4-a)
  omega

theorem four_bucket_cap (l : List (Fin 4)) (hl : l.length≤4) : cross l≤4*(l.length-1) := by
  have h : ∀ a b c d q : Fin 5, a.val+b.val+c.val+d.val=q.val →
      a.val*(q.val-a.val)+b.val*(q.val-b.val)+c.val*(q.val-c.val)+d.val*(q.val-d.val)≤4*(q.val-1) := by decide
  have hs := countsum l
  rw [sum_fin4] at hs
  unfold cross
  rw [sum_fin4]
  exact h ⟨counts l 0,by have:=count_le_length l 0; omega⟩ ⟨counts l 1,by have:=count_le_length l 1; omega⟩
    ⟨counts l 2,by have:=count_le_length l 2; omega⟩ ⟨counts l 3,by have:=count_le_length l 3; omega⟩ ⟨l.length,by omega⟩ hs

theorem unfull_layer_cap (X : List (Fin n)) (hx : X.Nodup) (p : Fin n→Fin 4) (f : Fin n→Fin n)
    (hr : n-componentCount f≤4) (hsize : ∀ l,size f l≤4) : layerCross X p f≤16 := by
  have h (l : Fin n) : orderedCross (bucketsOn X f l) p≤4*(size f l-1) := by
    have hs := bucketOn_le X hx f l
    have hh := hsize l
    rw [ordered_eq_cross]
    have hcap := four_bucket_cap ((bucketsOn X f l).map p) (by simp; omega)
    simp only [List.length_map] at hcap
    omega
  have hh := sn_le (vs n) _ _ (fun l _=>h l)
  rw [sn_mul] at hh
  have hi := rankIdentity f
  unfold layerCross
  omega

theorem sn_filter_split {A : Type} (l : List A) (P : A→Bool) (g : A→Nat) :
    sn l g=sn (l.filter P) g+sn (l.filter (fun a=> !(P a))) g := by
  rw [sn_filter,sn_filter,←sn_add]
  apply sn_congr; intro a ha; cases h:P a <;> simp

theorem forced_full_layers (f : LayerMap 16) (hc : covers f) (hr : ∀ c,16-componentCount (f c)≤4)
    (v : Fin 16) (hv : (ActiveSignature.sig f v).length=4) :
    ∀ c, ∃ l : Fin 16, size (f c) l=5 := by
  classical
  obtain ⟨p,t,htm,hts,henum,hassign,hpart,hdem,hcover⟩ := CrossCounts.actual_assignment f hc hr v hv
  let X := (vs 16).erase v
  let A := ActiveSignature.activeColours f v
  let B := cs.filter (fun c=> !(decide (1<size (f c) (f c v))))
  let a (i : Fin 4) := size (f (t i)) (f (t i) v)-1
  let b (i : Fin 4) := counts (X.map p) i
  let g (c : Fin 13) := layerCross X p (f c)
  have hX : X.Nodup := (List.nodup_finRange 16).erase _
  have Xlen : X.length=15 := by unfold X vs; rw [List.length_erase_of_mem (List.mem_finRange v),List.length_finRange]
  have hA : A.length=4 := by simpa [ActiveSignature.sig,A] using hv
  have hB : B.length=9 := by
    have hh := sn_filter_split cs (fun c=>decide (1<size (f c) (f c v))) (fun _=>1)
    rw [sn_const,sn_const,sn_const] at hh
    change cs.length*1=A.length*1+B.length*1 at hh
    have hlen : cs.length=13 := rfl
    omega
  have hab (i : Fin 4) : b i≤a i := by
    unfold b a
    rw [count_eq_filter,←root_size v (f (t i))]
    have hnd : (X.filter (fun w=>decide (p w=i))).Nodup := List.filter_sublist.nodup hX
    apply hnd.length_le_of_subset
    intro w hw
    have he := of_decide_eq_true (List.mem_filter.mp hw).2
    have hh := hassign w
    rw [he] at hh
    exact List.mem_filter.mpr ⟨(List.mem_filter.mp hw).1,decide_eq_true hh.symm⟩
  have ha4 (i : Fin 4) : a i≤4 := by
    unfold a
    have hs := size_bound (f (t i)) 5 (hr (t i)) (by decide) (f (t i) v)
    omega
  have hbs : b 0+b 1+b 2+b 3=15 := by
    have hh := countsum (X.map p)
    rw [sum_fin4,List.length_map,Xlen] at hh
    exact hh
  have ha3 (i : Fin 4) : 3≤a i := by
    have h0 := hab 0; have h1 := hab 1; have h2 := hab 2; have h3 := hab 3
    have h4 := ha4 0; have h5 := ha4 1; have h6 := ha4 2; have h7 := ha4 3
    have he : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide +revert
    rcases he with he|he|he|he <;> subst i <;> omega
  have ht (i : Fin 4) : g (t i)≤6*(a i-b i)+2*(4-a i) := by
    apply through_layer_cap v p i (f (t i)) (hr (t i)) (ha3 i)
    intro w hw
    have hh := hassign w
    rw [hw] at hh
    exact hh.symm
  have hsumA : sn A g=sn (List.finRange 4) (fun i=>g (t i)) := by
    unfold A
    rw [←henum]
    simp [sn,List.map_map,Function.comp_def]
  have htra := sn_le (List.finRange 4) (fun i=>g (t i)) (fun i=>6*(a i-b i)+2*(4-a i)) (fun i _=>ht i)
  rw [←hsumA,sum_fin4] at htra
  have hsumall : sn cs g=sn A g+sn B g := sn_filter_split cs _ g
  have hgen (c : Fin 13) : g c≤18 := general_layer_cap X hX p (f c) (hr c)
  have hrest := sn_le B g (fun _=>18) (fun c _=>hgen c)
  rw [sn_const,hB] at hrest
  have h168 : 168≤sn cs g := hcover
  rw [hsumall] at h168
  have h0 := hab 0; have h1 := hab 1; have h2 := hab 2; have h3 := hab 3
  have h4 := ha4 0; have h5 := ha4 1; have h6 := ha4 2; have h7 := ha4 3
  have hallA : ∀ i,a i=4 := by
    intro i
    have he : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide +revert
    rcases he with he|he|he|he <;> subst i <;> omega
  have hAcap : sn A g≤6 := by
    rw [hallA 0,hallA 1,hallA 2,hallA 3] at htra
    omega
  have hBeq : sn B g=162 := by omega
  intro c
  by_cases hm : c∈A
  · obtain ⟨i,hi⟩ := hts c hm
    have hh := hallA i
    unfold a at hh
    rw [hi] at hh
    exact ⟨f c v,by omega⟩
  · have hmB : c∈B := by
      unfold A ActiveSignature.activeColours at hm
      unfold B
      apply List.mem_filter.mpr
      refine ⟨List.mem_finRange _,?_⟩
      by_cases hh : 1<size (f c) (f c v)
      · exact False.elim (hm (List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true hh⟩))
      · simp [hh]
    have hg : g c=18 := by
      have hh := sn_le B g (fun d=>if d=c then g c else 18) (by intro d hd; by_cases h:d=c <;> simp [h,hgen])
      have hnd : B.Nodup := List.filter_sublist.nodup (List.nodup_finRange _)
      have hlen1 : (B.filter (fun d=>decide (d=c))).length=1 := by
        rw [←sn_indicator]
        simp only [decide_eq_true_eq]
        rw [sn_count,List.Nodup.count hnd]
        simp [hmB]
      have hlen2 : (B.filter (fun d=>decide (d≠c))).length=8 := by
        have h := sn_filter_split B (fun d=>decide (d=c)) (fun _=>1)
        rw [sn_const,sn_const,sn_const,hB,hlen1] at h
        have he : B.filter (fun d=> !(decide (d=c))) = B.filter (fun d=>decide (d≠c)) := by
          apply List.filter_congr
          intro d hd
          by_cases hk : d=c <;> simp [hk]
        rw [he] at h
        omega
      have he : sn B (fun d=>if d=c then g c else 18)=g c+8*18 := by
        rw [sn_congr _ _ (fun d=>(if d=c then g c else 0)+(if d≠c then 18 else 0)) (by intro d hd; by_cases h:d=c <;> simp [h]),sn_add]
        have h1 := sn_weight B (fun d=>decide (d=c)) (g c)
        have h2 := sn_weight B (fun d=>decide (d≠c)) 18
        rw [hlen1] at h1; rw [hlen2] at h2
        simp only [decide_eq_true_eq,Nat.one_mul] at h1 h2
        rw [h1,h2]
      rw [he,hBeq] at hh
      have hh2 := hgen c
      omega
    apply Classical.byContradiction
    intro hn
    have hsize (l : Fin 16) : size (f c) l≤4 := by
      have hs := size_bound (f c) 5 (hr c) (by decide) l
      have he : size (f c) l≠5 := fun h=>hn ⟨l,h⟩
      omega
    have hh := unfull_layer_cap X hX p (f c) (hr c) hsize
    change g c≤16 at hh
    omega

#print axioms forced_full_layers
#print axioms general_layer_cap
#print axioms through_layer_cap
end CrossSupply
