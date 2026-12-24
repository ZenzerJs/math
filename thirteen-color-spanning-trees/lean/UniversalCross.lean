import UniversalFourList
namespace UniversalCross
open ComponentEnvelope CrossSupply CrossCounts Capacity19 Capacity32 UniversalCap UniversalFourList GeneralForest GeneralForest.Tree

theorem cap_le_clique (s : Nat) : cap s≤s*(s-1) := by
  by_cases h:s≤3
  · exact (show ∀ s : Fin 4,cap s.val≤s.val*(s.val-1) from by decide) ⟨s,by omega⟩
  · have hh := Nat.mul_le_mul_left s (show 3*s≤4*(s-1) by omega)
    have he1 : s*(3*s)=3*(s*s) := by simp [Nat.mul_left_comm]
    have he2 : s*(4*(s-1))=4*(s*(s-1)) := by simp [Nat.mul_left_comm]
    rw [he1,he2] at hh
    unfold cap
    have he3 : 3*s*s=3*(s*s) := Nat.mul_assoc _ _ _
    rw [he3]
    omega

theorem clique_merge (a b : Nat) (ha : 1≤a) (hb : 1≤b) :
    a*(a-1)+b*(b-1)≤(a+b-1)*(a+b-2) := by
  let x:=a-1
  let y:=b-1
  have h1 : a=x+1 := by omega
  have h2 : b=y+1 := by omega
  have h3 : a+b-1=x+y+1 := by omega
  have h4 : a+b-2=x+y := by omega
  rw [h3,h4,h1,h2,Nat.add_sub_cancel,Nat.add_sub_cancel]
  simp [Nat.mul_add,Nat.mul_comm] <;> omega

theorem through_uniform_phi (k a : Nat) (ha : 1≤a) (hb : a≤k-1) :
    a*(a-1)+cap (k-a)≤(k-1)*(k-2) := by
  have h1 := cap_le_clique (k-a)
  have h2 := clique_merge a (k-a) ha (by omega)
  have h3 : a+(k-a)-1=k-1 := by omega
  have h4 : a+(k-a)-2=k-2 := by omega
  rw [h3,h4] at h2
  omega

variable {n : Nat}
theorem bucket_capK (X : List (Fin n)) (hX : X.Nodup) (p : Fin n→Fin 4) (f : Fin n→Fin n) (l : Fin n) :
    orderedCross (bucketsOn X f l) p≤cap (size f l-1+1) := by
  have hl := bucketOn_le X hX f l
  rw [ordered_eq_cross]
  have hh := universal_cross ((bucketsOn X f l).map p)
  simp only [List.length_map] at hh
  exact Nat.le_trans hh (cap_monotone _ _ (by omega))

theorem general_capK (k : Nat) (hk : 1≤k) (X : List (Fin n)) (hX : X.Nodup) (p : Fin n→Fin 4) (f : Fin n→Fin n) (hr : rank f≤k-1) : layerCross X p f≤cap k := by
  have h (l : Fin n) : orderedCross (bucketsOn X f l) p≤cap (size f l-1+1) := bucket_capK X hX p f l
  have hh := sn_le (vs n) _ _ (fun l _=>h l)
  have hc := cap_sum_all (vs n) (fun l=>size f l-1)
  rw [rank_sum] at hc
  have he := cap_monotone (rank f+1) k (by omega)
  exact Nat.le_trans hh (Nat.le_trans hc he)

theorem remainder_capK (X : List (Fin n)) (hX : X.Nodup) (p : Fin n→Fin 4) (f : Fin n→Fin n) (l : Fin n) :
    sn (vs n) (fun k=>if k=l then 0 else orderedCross (bucketsOn X f k) p)≤cap (rank f-(size f l-1)+1) := by
  have hh := sn_le (vs n) (fun k=>if k=l then 0 else orderedCross (bucketsOn X f k) p)
    (fun k=>cap ((if k=l then 0 else size f k-1)+1)) (by
      intro k hk; by_cases he:k=l
      · simp [he,cap]
      · simpa [he] using bucket_capK X hX p f k)
  have hc := cap_sum_all (vs n) (fun k=>if k=l then 0 else size f k-1)
  rw [rank_other] at hc
  exact Nat.le_trans hh hc

theorem throughK (k : Nat) (hk : 1≤k) (v : Fin n) (p : Fin n→Fin 4) (d : Fin 4) (f : Fin n→Fin n)
    (hr : rank f≤k-1) (hassign : ∀ w,p w=d → f w=f v) :
    let X := (vs n).erase v
    let a := size f (f v)-1
    let b := counts (X.map p) d
    layerCross X p f+b*(b-1)≤a*(a-1)+cap (k-a) := by
  dsimp only
  let X := (vs n).erase v
  let a := size f (f v)-1
  let b := counts (X.map p) d
  have hX : X.Nodup := (List.nodup_finRange n).erase _
  have hak : a≤k-1 := by have :=size_bound f k hr hk (f v); omega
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
  have hrest := remainder_capK X hX p f (f v)
  have he : layerCross X p f=orderedCross (bucketsOn X f (f v)) p+sn (vs n) (fun l=>if l=f v then 0 else orderedCross (bucketsOn X f l) p) := sn_split _ _
  change layerCross X p f+b*(b-1)≤a*(a-1)+cap (k-a)
  have hmono := cap_monotone (rank f-a+1) (k-a) (by omega)
  change sn (vs n) (fun l=>if l=f v then 0 else orderedCross (bucketsOn X f l) p)≤cap (rank f-a+1) at hrest
  omega

#print axioms through_uniform_phi
#print axioms general_capK
#print axioms throughK
end UniversalCross
