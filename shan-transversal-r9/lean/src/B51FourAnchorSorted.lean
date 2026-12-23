import B51FourMaskClausesDB
set_option autoImplicit false
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause
open B50Common RainbowB49
private theorem ovbits (n a b : Nat) :
    overlap n a b=(List.range n).countP (fun i=>a.testBit i && b.testBit i) := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [overlap,List.range_succ_eq_map,List.countP_cons,List.countP_map,ih,Nat.testBit_zero,Nat.testBit_zero]
    have eq : ((fun i=>a.testBit i && b.testBit i) ∘ Nat.succ) =
        (fun i=>(a/2).testBit i && (b/2).testBit i) := by
      funext i; simp only [Function.comp_apply,Nat.testBit_succ]
    rw [eq]
    by_cases ha : a%2=1 <;> by_cases hb : b%2=1 <;> simp [ha,hb,Nat.add_comm]

theorem permRows {canon : List Nat} {rs ss : List (List Nat)} (h : AnchorSpec canon rs)
    (hp : ss.Perm rs) : AnchorSpec canon ss := by
  constructor
  · exact hp.length_eq.trans h.num
  · exact hp.nodup_iff.mpr h.distinctRows
  · exact fun _ hm=>h.blocksUnique _ (hp.subset hm)
  · exact fun _ hm=>h.admissible _ (hp.subset hm)
  · exact fun _ hm=>h.matching _ (hp.subset hm)
  · exact fun _ hm _ hn=>h.separate _ (hp.subset hm) _ (hp.subset hn)
  · intro i hi; rw [hp.countP_eq]; exact h.caps i hi
  · exact fun i hi hh _ hm=>h.noOutsideSingles i hi hh _ (hp.subset hm)
  · have sumEq {a b : List Nat} (hs : a.Perm b) : a.sum=b.sum := by
      induction hs with
      | nil => rfl
      | cons _ _ ih => simp [ih]
      | swap _ _ _ => simp [Nat.add_left_comm]
      | trans _ _ ih hj => exact ih.trans hj
    rw [sumEq (hp.map _)]; exact h.fewLifts
  · intro p hh
    exact h.three _ ⟨hh.1,fun x hx=>⟨hp.subset (hh.2 _ hx).1,(hh.2 _ hx).2⟩⟩
  · intro p hh
    exact h.four _ ⟨hh.1,fun x hx=>⟨hp.subset (hh.2 _ hx).1,(hh.2 _ hx).2⟩⟩

def pivot (i : Nat) (r : List Nat) := (r.find? (fun b=>b.testBit i)).getD 0

theorem one_pivot {canon : List Nat} {rs : List (List Nat)} (h : AnchorSpec canon rs)
    {i : Nat} (hi : i<10) {r : List Nat} (hr : r∈rs) {a b : Nat}
    (ha : a∈r) (hb : b∈r) (h1 : a.testBit i=true) (h2 : b.testBit i=true) : a=b := by
  apply Classical.byContradiction
  intro hn
  have hh := h.matching _ hr a ha b hb hn
  rw [ovbits] at hh
  have hz := List.countP_eq_zero.mp hh i (List.mem_range.mpr hi)
  simp [h1,h2] at hz

theorem pivot_found {canon : List Nat} {rs : List (List Nat)} (h : AnchorSpec canon rs)
    {i : Nat} (hi : i<10) (hz : canon.countP (fun b=>b.testBit i)=0)
    {r : List Nat} (hr : r∈rs) : pivot i r∈r ∧ (pivot i r).testBit i=true := by
  have hh := h.noOutsideSingles i hi hz r hr
  obtain ⟨a,ha,hb⟩ := List.any_eq_true.mp hh
  cases he : r.find? (fun b=>b.testBit i) with
  | none => exact False.elim ((List.find?_eq_none.mp he a ha) hb)
  | some f =>
    have hmem := List.mem_of_find?_eq_some he
    have hbit := List.find?_some he
    simpa [pivot,he] using And.intro hmem hbit

def Sorted (i : Nat) (rs : List (List Nat)) := rs.Pairwise (fun a b=>pivot i a<pivot i b)
theorem sortAnchors {canon : List Nat} {rs : List (List Nat)} (h : AnchorSpec canon rs)
    {i : Nat} (hi : i<10) (hz : canon.countP (fun b=>b.testBit i)=0) :
    ∃ ss, ss.Perm rs ∧ AnchorSpec canon ss ∧ Sorted i ss := by
  let le := fun a b : List Nat => decide (pivot i a≤pivot i b)
  let ss := rs.mergeSort le
  have hp : ss.Perm rs := List.mergeSort_perm _ _
  have hs := permRows h hp
  have hw : ss.Pairwise (fun a b=>le a b=true) := List.pairwise_mergeSort (le:=le)
    (fun _ _ _ ha hb=>decide_eq_true (Nat.le_trans (decide_eq_true_eq.mp ha) (decide_eq_true_eq.mp hb)))
    (fun a b=>by by_cases hm : pivot i a≤pivot i b <;> have := Nat.le_total (pivot i a) (pivot i b) <;> simp_all [le]) _
  have distinct (a b : List Nat) (ha : a∈ss) (hb : b∈ss) (hn : a≠b) : pivot i a≠pivot i b := by
    intro eq
    exact hs.separate a ha b hb hn (pivot i a) (pivot_found hs hi hz ha).1 (eq ▸ (pivot_found hs hi hz hb).1)
  refine ⟨ss,hp,hs,?_⟩
  exact (hw.and (List.nodup_iff_pairwise_ne.mp hs.distinctRows)).imp_of_mem
    (fun ha hb hh=>Nat.lt_of_le_of_ne (decide_eq_true_eq.mp hh.1) (distinct _ _ ha hb hh.2))

theorem sortedConflict {canon pool : List Nat} {rs : List (List Nat)} (h : AnchorSpec canon rs)
    (hc : Covers pool rs) {i : Nat} (hi : i<10) (hz : canon.countP (fun b=>b.testBit i)=0)
    (hs : Sorted i rs) {c d x y : Nat} (hcd : c<d) (hx : x∈pool) (hy : y∈pool)
    (hiX : x.testBit i=true) (hiY : y.testBit i=true) (hxy : y≤x) :
    Sat (value pool rs) (0,mask pool [(c,x),(d,y)]) := by
  apply neg hc (by simp [hx,hy])
  intro hh
  have hc' := hh _ (show (c,x)∈[(c,x),(d,y)] by simp)
  have hd' := hh _ (show (d,y)∈[(c,x),(d,y)] by simp)
  have h1 := pivot_found h hi hz (row_mem hc'.1)
  have h2 := pivot_found h hi hz (row_mem hd'.1)
  have hx' := one_pivot h hi (row_mem hc'.1) h1.1 hc'.2 h1.2 hiX
  have hy' := one_pivot h hi (row_mem hd'.1) h2.1 hd'.2 h2.2 hiY
  have hlt := List.pairwise_iff_getElem.mp hs c d hc'.1 hd'.1 hcd
  rw [←row_eq hc'.1,←row_eq hd'.1] at hlt
  change pivot i (row rs c)=x at hx'
  change pivot i (row rs d)=y at hy'
  change pivot i (row rs c)<pivot i (row rs d) at hlt
  rw [hx',hy'] at hlt
  exact (Nat.not_lt_of_ge hxy) hlt
#print axioms sortAnchors
#print axioms sortedConflict
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause
