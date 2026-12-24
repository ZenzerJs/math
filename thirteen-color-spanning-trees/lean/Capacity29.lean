import Order29
namespace Capacity29
open ComponentEnvelope CrossCounts CrossSupply Capacity19 GeneralForest

/-- Four-part crossing capacity by list size at most nine. The function caps
ordered crossings, with the rank bounds encoded as integer coefficients. -/
theorem nine_cross (l : List (Fin 4)) (hl : l.length≤9) :
    2*cross l≤15*(l.length-1) ∧ (l.length≤8 → cross l≤48) ∧
    (l.length≤7 → cross l≤6*(l.length-1)) := by
  have h : ∀ a b c d : Fin 10,
      let q:=a.val+b.val+c.val+d.val
      let e:=a.val*(q-a.val)+b.val*(q-b.val)+c.val*(q-c.val)+d.val*(q-d.val)
      q≤9→ 2*e≤15*(q-1) ∧ (q≤8→e≤48) ∧ (q≤7→e≤6*(q-1)) := by decide
  have hs := countsum l
  rw [sum_fin4] at hs
  unfold cross
  rw [sum_fin4]
  have hh := h ⟨counts l 0,by have:=count_le_length l 0; omega⟩ ⟨counts l 1,by have:=count_le_length l 1; omega⟩
    ⟨counts l 2,by have:=count_le_length l 2; omega⟩ ⟨counts l 3,by have:=count_le_length l 3; omega⟩ (by simpa [hs] using hl)
  simpa only [hs] using hh

variable {n : Nat}

theorem general_cap29 (X : List (Fin n)) (hX : X.Nodup) (p : Fin n→Fin 4) (f : Fin n→Fin n) (hr : rank f≤8) : layerCross X p f≤60 := by
  have h (l : Fin n) : 2*orderedCross (bucketsOn X f l) p≤15*(size f l-1) := by
    have hs := size_bound f 9 hr (by decide) l
    have hlen := bucketOn_le X hX f l
    rw [ordered_eq_cross]
    have hh := (nine_cross ((bucketsOn X f l).map p) (by simp; omega)).1
    simp only [List.length_map] at hh
    omega
  have hh := sn_le (vs n) _ _ (fun l _=>h l)
  rw [sn_mul,sn_mul,rank_sum] at hh
  change 2*layerCross X p f≤15*rank f at hh
  omega

theorem unfull_cap29 (X : List (Fin n)) (hX : X.Nodup) (p : Fin n→Fin 4) (f : Fin n→Fin n) (hr : rank f≤8)
    (hn : ∀ l,size f l≤8) : layerCross X p f≤50 := by
  by_cases h8 : ∃ l,size f l=8
  · obtain ⟨l,hl⟩ := h8
    have hroot : orderedCross (bucketsOn X f l) p≤48 := by
      have hs := bucketOn_le X hX f l
      rw [ordered_eq_cross]
      exact (nine_cross ((bucketsOn X f l).map p) (by simp; omega)).2.1 (by simp; omega)
    have hrest := sn_le (vs n) (fun k=>if k=l then 0 else orderedCross (bucketsOn X f k) p)
      (fun k=>2*(if k=l then 0 else size f k-1)) (by
        intro k hk
        by_cases he:k=l
        · simp [he]
        · have hi := other_size_cap f l k he
          have hs : size f k≤2 := by omega
          simpa [he] using small_bucket X hX p f k hs)
    rw [sn_mul,rank_other] at hrest
    unfold layerCross
    rw [sn_split _ l]
    omega
  · have h (l : Fin n) : orderedCross (bucketsOn X f l) p≤6*(size f l-1) := by
      have hs := hn l
      have hn' : size f l≠8 := fun he=>h8 ⟨l,he⟩
      have hlen := bucketOn_le X hX f l
      rw [ordered_eq_cross]
      have hh := (nine_cross ((bucketsOn X f l).map p) (by simp; omega)).2.2 (by simp; omega)
      simp only [List.length_map] at hh
      omega
    have hh := sn_le (vs n) _ _ (fun l _=>h l)
    rw [sn_mul,rank_sum] at hh
    change layerCross X p f≤6*rank f at hh
    omega

theorem residual_cross (X : List (Fin n)) (hX : X.Nodup) (p : Fin n→Fin 4) (f : Fin n→Fin n) (l : Fin n) (q : Nat)
    (hs : size f l-1≤q) : orderedCross (bucketsOn X f l) p≤(q+1)*(size f l-1) := by
  have hlen := bucketOn_le X hX f l
  rw [ordered_eq_cross]
  have hh := cross_le_total ((bucketsOn X f l).map p)
  simp only [List.length_map] at hh
  exact Nat.le_trans hh (Nat.mul_le_mul (by omega) (by omega))

theorem through29 (v : Fin n) (p : Fin n→Fin 4) (d : Fin 4) (f : Fin n→Fin n)
    (hr : rank f≤8) (hassign : ∀ w,p w=d → f w=f v) :
    let X := (vs n).erase v
    let a := size f (f v)-1
    let b := counts (X.map p) d
    layerCross X p f+b*(b-1)≤a*(a-1)+(8-a)*(9-a) := by
  dsimp only
  let X := (vs n).erase v
  let a := size f (f v)-1
  let b := counts (X.map p) d
  have hX : X.Nodup := (List.nodup_finRange n).erase _
  have ha8 : a≤8 := by have :=size_bound f 9 hr (by decide) (f v); omega
  have hroot : orderedCross (bucketsOn X f (f v)) p+b*(b-1)≤a*(a-1) := by
    rw [ordered_eq_cross]
    let Y := bucketsOn X f (f v)
    have hY : Y.length=a := root_size v f
    have hcount : counts (Y.map p) d=b := by
      unfold b Y bucketsOn
      rw [count_eq_filter,count_eq_filter,List.filter_filter]
      congr 1
      apply List.filter_congr
      intro w hw
      by_cases h : p w=d <;> simp [h,hassign]
    have hh := through_cancel (Y.map p) d
    rw [List.length_map,hY,hcount] at hh
    exact hh
  have hcap (l : Fin n) (hl : l≠f v) := residual_cross X hX p f l (8-a) (by
    have hh := other_size_cap f (f v) l hl
    omega)
  have hrest := sn_le (vs n) (fun l=>if l=f v then 0 else orderedCross (bucketsOn X f l) p)
    (fun l=>(8-a+1)*(if l=f v then 0 else size f l-1)) (by
      intro l hl; by_cases he:l=f v
      · simp [he]
      · simpa [he] using hcap l he)
  rw [sn_mul,rank_other] at hrest
  have he : layerCross X p f=orderedCross (bucketsOn X f (f v)) p+sn (vs n) (fun l=>if l=f v then 0 else orderedCross (bucketsOn X f l) p) := sn_split _ _
  change layerCross X p f+b*(b-1)≤a*(a-1)+(8-a)*(9-a)
  have hmul := Nat.mul_le_mul_left (8-a+1) (show rank f-a≤8-a by omega)
  have heq : 8-a+1=9-a := by omega
  rw [heq] at hmul hrest
  change sn (vs n) (fun l=>if l=f v then 0 else orderedCross (bucketsOn X f l) p)≤(9-a)*(rank f-a) at hrest
  have hh := Nat.le_trans hrest hmul
  rw [Nat.mul_comm (9-a)] at hh
  omega

#print axioms general_cap29
#print axioms unfull_cap29
#print axioms through29
end Capacity29
