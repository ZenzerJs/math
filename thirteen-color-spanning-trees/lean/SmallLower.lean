import GeneralConventionalTree
namespace SmallLower
open GraphSignature GeneralForest.Tree

def sameCount {A : Type} [DecidableEq A] (a : A) (l : List A) : Nat :=
  (l.filter (fun x => decide (x = a))).length

def samePairs {A : Type} [DecidableEq A] : List A → Nat
  | [] => 0
  | a::l => sameCount a l + samePairs l

theorem unique_le {A : Type} [DecidableEq A] (l : List A) : (uniqueList l).length ≤ l.length := by
  induction l with
  | nil => simp [uniqueList]
  | cons a l ih =>
    unfold uniqueList
    split <;> simp_all <;> omega

theorem count_cons {A : Type} [DecidableEq A] (a b : A) (l : List A) :
    sameCount a (b::l) = sameCount a l + if b = a then 1 else 0 := by
  unfold sameCount
  by_cases h : b = a <;> simp [h] <;> omega

theorem uniq_cons {A : Type} [DecidableEq A] (b : A) (l : List A) :
    (uniqueList (b::l)).length = (uniqueList l).length + if b ∈ l then 0 else 1 := by
  by_cases h : b ∈ l <;> simp [uniqueList,h]

theorem zero_count {A : Type} [DecidableEq A] (a : A) (l : List A) (h : a ∉ l) : sameCount a l = 0 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [List.mem_cons,not_or] at h
    rw [count_cons,ih h.2]
    simp [Ne.symm h.1]

theorem count_unique {A : Type} [DecidableEq A] (a : A) (l : List A) :
    sameCount a l + (uniqueList l).length ≤ l.length + 1 := by
  induction l with
  | nil => simp [sameCount,uniqueList]
  | cons b l ih =>
    rw [count_cons,uniq_cons]
    simp only [List.length_cons]
    by_cases hm : b ∈ l
    · by_cases ha : b = a
      · subst b; simp [hm] <;> omega
      · simp [hm,ha] <;> omega
    · by_cases ha : b = a
      · subst b
        have hz := zero_count a l hm
        have hu := unique_le l
        simp [hm,hz] <;> omega
      · simp [hm,ha] <;> omega

theorem pair_bound {A : Type} [DecidableEq A] (l : List A) :
  2 * samePairs l ≤ (l.length - (uniqueList l).length) * (l.length - (uniqueList l).length + 1) := by
  induction l with
  | nil => simp [samePairs,uniqueList]
  | cons a l ih =>
    have hu := unique_le l
    let r := l.length - (uniqueList l).length
    have hi : 2 * samePairs l ≤ r * (r+1) := ih
    by_cases hm : a ∈ l
    · have hc := count_unique a l
      have hr : sameCount a l ≤ r+1 := by omega
      have hd : (a::l).length - (uniqueList (a::l)).length = r+1 := by
        simp [uniqueList,hm,r]; omega
      rw [hd]
      simp only [samePairs]
      have he : (r+1)*(r+1+1) = r*(r+1)+2*(r+1) := by
        simp [Nat.add_mul,Nat.mul_add] <;> omega
      rw [he]
      omega
    · have hz := zero_count a l hm
      have hd : (a::l).length - (uniqueList (a::l)).length = r := by simp [uniqueList,hm,r]
      rw [hd]
      simp [samePairs,hz,hi]

variable {N K : Nat}
local notation "V" => Fin N
local notation "C" => Fin K

theorem canon_same {A : Type} (f : V → A) (v w : V) :
    f (canon v w).1 = f (canon v w).2 ↔ f w = f v := by
  unfold canon
  split <;> simp [eq_comm]

theorem filter_same_pairs {A : Type} [DecidableEq A] (f : V → A) (l : List V) :
    ((pairs l).filter (fun e => decide (f e.1 = f e.2))).length = samePairs (l.map f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [pairs,List.filter_append,List.length_append,List.filter_map,List.length_map,List.map_cons,samePairs,ih]
    congr 1
    unfold sameCount
    rw [List.filter_map,List.length_map]
    congr 1
    apply List.filter_congr
    intro v hv
    simp only [Function.comp_apply]
    by_cases h : f v = f a
    · have h' := (canon_same f a v).mpr h
      simp [h,h']
    · have h' : f (canon a v).1 ≠ f (canon a v).2 := fun hh => h ((canon_same f a v).mp hh)
      simp [h,h']

theorem colour_complete_edges_bound (colour : V → V → C) (hs : SymmetricColouring colour) (c : C) :
    2 * graphColourEdges colour c (fun _ _ => True) ≤
    (N - distinctCount (vertexList N) (componentNat colour c)) *
    (N - distinctCount (vertexList N) (componentNat colour c) + 1) := by
  classical
  let f := componentNat colour c
  let l := List.finRange N
  have hsub : graphList colour c (fun _ _ => True) ⊆ (pairs l).filter (fun e => decide (f e.1 = f e.2)) := by
    intro e he
    obtain ⟨hp,_,hc⟩ := (graphList_mem colour c _ e).mp he
    apply List.mem_filter.mpr
    refine ⟨hp,decide_eq_true ?_⟩
    have hh := componentNat_covers hs e.1 e.2
    rwa [hc] at hh
  have hlen := (graph_nodup colour c (fun _ _ => True)).length_le_of_subset hsub
  rw [filter_same_pairs] at hlen
  have hbound := pair_bound (l.map f)
  change 2 * (graphList colour c (fun _ _ => True)).length ≤ _
  simp only [List.length_map] at hbound
  have hl : l.length = N := List.length_finRange
  rw [hl] at hbound
  change 2 * samePairs (l.map f) ≤ (N - distinctCount l f)*(N - distinctCount l f + 1) at hbound
  exact Nat.le_trans (Nat.mul_le_mul_left 2 hlen) hbound

#print axioms colour_complete_edges_bound

theorem map_sum_add {A : Type} (l : List A) (f g : A → Nat) :
  (l.map (fun a => f a + g a)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]; omega

theorem count_indicators {A : Type} [DecidableEq A] (l : List A) (a : A) :
  (l.map (fun b => if a = b then 1 else 0)).sum = sameCount a l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [count_cons]
    simp only [List.map_cons,List.sum_cons,ih]
    by_cases h : a=b
    · subst b; simp; omega
    · simp [h,Ne.symm h]

theorem count_one {A : Type} [DecidableEq A] (a : A) (l : List A) (hn : l.Nodup) (hm : a ∈ l) : sameCount a l = 1 := by
  induction l with
  | nil => simp at hm
  | cons b l ih =>
    rw [count_cons]
    have hh := List.nodup_cons.mp hn
    by_cases h : b=a
    · subst b
      rw [zero_count _ _ hh.1]
      simp
    · have hw : a ∈ l := by simpa [Ne.symm h] using hm
      simp [h,ih hh.2 hw]

theorem count_sum {A : Type} [DecidableEq A] (colors words : List A)
    (hn : colors.Nodup) (hall : ∀ w ∈ words, w ∈ colors) :
    (colors.map (fun c => sameCount c words)).sum = words.length := by
  induction words with
  | nil =>
    clear hall
    induction colors with
    | nil => rfl
    | cons a l ih =>
      have hh := ih (List.nodup_cons.mp hn).2
      simpa [sameCount] using hh
  | cons w words ih =>
    have hh := ih (fun u hu => hall u (by simp [hu]))
    have he : (colors.map (fun c => sameCount c (w::words))).sum =
      (colors.map (fun c => sameCount c words + if w=c then 1 else 0)).sum := by
      congr 1
      apply List.map_congr_left
      intro c hc
      exact count_cons c w words
    rw [he,map_sum_add,hh,count_indicators,count_one w colors hn (hall w (by simp))]
    rfl

theorem pairs_length2 (l : List V) : 2 * (pairs l).length = l.length * (l.length-1) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [pairs,List.length_append,List.length_map,List.length_cons]
    cases h : l.length with
    | zero => simpa [h] using ih
    | succ m =>
      have he : (m+1+1)*(m+1) = (m+1)*m + 2*(m+1) := by simp [Nat.add_mul,Nat.mul_add] <;> omega
      simp only [h,Nat.add_sub_cancel] at *
      rw [he]
      omega

theorem complete_count_eq (colour : V → V → C) (c : C) :
    graphColourEdges colour c (fun _ _ => True) =
    sameCount c ((pairs (List.finRange N)).map (fun e => colour e.1 e.2)) := by
  unfold graphColourEdges graphList sameCount
  rw [List.filter_map,List.length_map]
  congr 1
  apply List.filter_congr
  intro e he
  simp

theorem complete_sum (colour : V → V → C) :
    ((List.finRange K).map (fun c => graphColourEdges colour c (fun _ _ => True))).sum =
      (pairs (List.finRange N)).length := by
  have hh := count_sum (List.finRange K) ((pairs (List.finRange N)).map (fun e => colour e.1 e.2))
    (List.nodup_finRange K) (fun w _ => List.mem_finRange w)
  simp only [List.length_map] at hh
  rw [← hh]
  congr 1
  apply List.map_congr_left
  intro c hc
  exact complete_count_eq colour c

theorem sum_double_bound {A : Type} (l : List A) (f : A → Nat) (b : Nat)
    (h : ∀ c ∈ l, 2*f c ≤ b) : 2*(l.map f).sum ≤ l.length*b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hh := ih (fun c hc => h c (by simp [hc]))
    simp [Nat.add_mul]
    omega

theorem actual_lower [NeZero N] (colour : V → V → C) (hs : SymmetricColouring colour) (r : Nat)
    (hlarge : K*r*(r+1) < N*(N-1)) :
    ∃ c : C, ∃ R : V → V → Prop, GraphTree R ∧ r+1 ≤ graphColourEdges colour c R := by
  classical
  apply Classical.byContradiction
  intro hnot
  have hr : ∀ c : C, N - distinctCount (vertexList N) (componentNat colour c) ≤ r := by
    intro c
    obtain ⟨R,hR,he⟩ := (monochromatic_tree_exact_conventional colour hs c).2
    apply Classical.byContradiction
    intro hh
    apply hnot
    exact ⟨c,R,hR,by omega⟩
  have hb : ∀ c : C, 2 * graphColourEdges colour c (fun _ _ => True) ≤ r*(r+1) := by
    intro c
    have h1 := colour_complete_edges_bound colour hs c
    have h2 := hr c
    exact Nat.le_trans h1 (Nat.mul_le_mul h2 (by omega))
  have hsum := sum_double_bound (List.finRange K) (fun c => graphColourEdges colour c (fun _ _ => True)) (r*(r+1)) (fun c _ => hb c)
  rw [complete_sum] at hsum
  have hp := pairs_length2 (List.finRange N)
  simp only [List.length_finRange] at hp hsum
  rw [hp,← Nat.mul_assoc] at hsum
  omega

#print axioms actual_lower

theorem small_2 (colour : Colouring 2 13) (hs : SymmetricColouring colour) :
    ∃ c : Fin 13, ∃ R : Fin 2 → Fin 2 → Prop, GraphTree R ∧ 1 ≤ graphColourEdges colour c R :=
  actual_lower colour hs 0 (by decide)
theorem small_6 (colour : Colouring 6 13) (hs : SymmetricColouring colour) :
    ∃ c : Fin 13, ∃ R : Fin 6 → Fin 6 → Prop, GraphTree R ∧ 2 ≤ graphColourEdges colour c R :=
  actual_lower colour hs 1 (by decide)
theorem small_10 (colour : Colouring 10 13) (hs : SymmetricColouring colour) :
    ∃ c : Fin 13, ∃ R : Fin 10 → Fin 10 → Prop, GraphTree R ∧ 3 ≤ graphColourEdges colour c R :=
  actual_lower colour hs 2 (by decide)
theorem small_14 (colour : Colouring 14 13) (hs : SymmetricColouring colour) :
    ∃ c : Fin 13, ∃ R : Fin 14 → Fin 14 → Prop, GraphTree R ∧ 4 ≤ graphColourEdges colour c R :=
  actual_lower colour hs 3 (by decide)
#print small_2
#print small_6
#print small_10
#print small_14
#print axioms small_2
#print axioms small_6
#print axioms small_10
#print axioms small_14
end SmallLower
