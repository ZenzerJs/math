import Std

namespace OML.ShanR9A0
open List
set_option maxRecDepth 90000
set_option maxHeartbeats 20000000

abbrev Star := List Nat
abbrev Group := Star × Star × Star

def stars : List Star := [[],
 [3],
 [3,12],
 [3,12,48],
 [3,12,80],
 [3,12,96],
 [3,20],
 [3,20,40],
 [3,20,72],
 [3,20,96],
 [3,36],
 [3,36,24],
 [3,36,72],
 [3,36,80],
 [3,68],
 [3,68,24],
 [3,68,40],
 [3,68,48],
 [3,24],
 [3,24,96],
 [3,40],
 [3,40,80],
 [3,72],
 [3,72,48],
 [3,48],
 [3,80],
 [3,96],
 [5],
 [5,10],
 [5,10,48],
 [5,10,80],
 [5,10,96],
 [5,18],
 [5,18,40],
 [5,18,72],
 [5,18,96],
 [5,34],
 [5,34,24],
 [5,34,72],
 [5,34,80],
 [5,66],
 [5,66,24],
 [5,66,40],
 [5,66,48],
 [5,24],
 [5,24,96],
 [5,40],
 [5,40,80],
 [5,72],
 [5,72,48],
 [5,48],
 [5,80],
 [5,96],
 [9],
 [9,6],
 [9,6,48],
 [9,6,80],
 [9,6,96],
 [9,18],
 [9,18,36],
 [9,18,68],
 [9,18,96],
 [9,34],
 [9,34,20],
 [9,34,68],
 [9,34,80],
 [9,66],
 [9,66,20],
 [9,66,36],
 [9,66,48],
 [9,20],
 [9,20,96],
 [9,36],
 [9,36,80],
 [9,68],
 [9,68,48],
 [9,48],
 [9,80],
 [9,96],
 [17],
 [17,6],
 [17,6,40],
 [17,6,72],
 [17,6,96],
 [17,10],
 [17,10,36],
 [17,10,68],
 [17,10,96],
 [17,34],
 [17,34,12],
 [17,34,68],
 [17,34,72],
 [17,66],
 [17,66,12],
 [17,66,36],
 [17,66,40],
 [17,12],
 [17,12,96],
 [17,36],
 [17,36,72],
 [17,68],
 [17,68,40],
 [17,40],
 [17,72],
 [17,96],
 [33],
 [33,6],
 [33,6,24],
 [33,6,72],
 [33,6,80],
 [33,10],
 [33,10,20],
 [33,10,68],
 [33,10,80],
 [33,18],
 [33,18,12],
 [33,18,68],
 [33,18,72],
 [33,66],
 [33,66,12],
 [33,66,20],
 [33,66,24],
 [33,12],
 [33,12,80],
 [33,20],
 [33,20,72],
 [33,68],
 [33,68,24],
 [33,24],
 [33,72],
 [33,80],
 [65],
 [65,6],
 [65,6,24],
 [65,6,40],
 [65,6,48],
 [65,10],
 [65,10,20],
 [65,10,36],
 [65,10,48],
 [65,18],
 [65,18,12],
 [65,18,36],
 [65,18,40],
 [65,34],
 [65,34,12],
 [65,34,20],
 [65,34,24],
 [65,12],
 [65,12,48],
 [65,20],
 [65,20,40],
 [65,36],
 [65,36,24],
 [65,24],
 [65,40],
 [65,48],
 [6],
 [6,24],
 [6,24,96],
 [6,40],
 [6,40,80],
 [6,72],
 [6,72,48],
 [6,48],
 [6,80],
 [6,96],
 [10],
 [10,20],
 [10,20,96],
 [10,36],
 [10,36,80],
 [10,68],
 [10,68,48],
 [10,48],
 [10,80],
 [10,96],
 [18],
 [18,12],
 [18,12,96],
 [18,36],
 [18,36,72],
 [18,68],
 [18,68,40],
 [18,40],
 [18,72],
 [18,96],
 [34],
 [34,12],
 [34,12,80],
 [34,20],
 [34,20,72],
 [34,68],
 [34,68,24],
 [34,24],
 [34,72],
 [34,80],
 [66],
 [66,12],
 [66,12,48],
 [66,20],
 [66,20,40],
 [66,36],
 [66,36,24],
 [66,24],
 [66,40],
 [66,48],
 [12],
 [12,48],
 [12,80],
 [12,96],
 [20],
 [20,40],
 [20,72],
 [20,96],
 [36],
 [36,24],
 [36,72],
 [36,80],
 [68],
 [68,24],
 [68,40],
 [68,48],
 [24],
 [24,96],
 [40],
 [40,80],
 [72],
 [72,48],
 [48],
 [80],
 [96]]
def leftTails : List (Star × Star) := [([],[5,10]),([],[9,6]),([5],[9]),([5],[9,6]),([5],[6]),([5,10],[9]),([5,10],[9,6]),([5,10],[6]),([9],[10]),([9,6],[10]),([6],[10])]
def firstStar : Star := [3,12]
def left (x : Star × Star) : Group := (firstStar,x)
def flat (g : Group) := g.1 ++ g.2.1 ++ g.2.2
def size (g : Group) : Nat := g.1.length + g.2.1.length + g.2.2.length
def getStar (g : Group) (i : Fin 3) : Star := if i=0 then g.1 else if i=1 then g.2.1 else g.2.2

def pairCross (x y : Nat) : Bool := (x != y) && (x &&& y != 0)
def cross (A B : Star) : Bool := A.all (fun a => B.all (pairCross a))

def validRight (g : Group) : Bool := cross g.1 g.2.1 && cross g.1 g.2.2 && cross g.2.1 g.2.2

def room (A B : Star) : Nat :=
  A.foldl (fun z a => B.foldl (fun q b => if a&&&b=0 then q ||| (127 ^^^ (a|||b)) else q) z) 0

def used (A : Star) : Nat := A.foldl Nat.lor 0

def blockedBy (A B : Group) (i j : Fin 3) : Nat :=
  (List.finRange 3).foldl (fun z a =>
    if a=i then z else
    (List.finRange 3).foldl (fun w b =>
      if b=j then w else w ||| room (getStar A a) (getStar B b)) z) 0

/-- Exactly the independent B49 Type-2 addability guard in bitmask form:
    no repeated anchor–outside pair, and no disjoint pair of old one-anchor
    triples avoiding the new mixed triple. The two old anchors themselves
    already meet the new mixed triple. -/
def avail (A B : Group) (i j : Fin 3) : Nat :=
  127 ^^^ (used (getStar A i) ||| used (getStar B j) ||| blockedBy A B i j)

def count7 (x : Nat) : Nat := ((List.range 7).filter (fun i => x.testBit i)).length
def capAB (A B : Group) : Nat := ((List.finRange 3).flatMap fun i =>
    (List.finRange 3).filter fun j => avail A B i j != 0).length
def capAW (A B : Group) : Nat :=
  ((List.finRange 3).map fun i => count7 ((List.finRange 3).foldl (fun z j => z ||| avail A B i j) 0)).sum
def capBW (A B : Group) : Nat :=
  ((List.finRange 3).map fun j => count7 ((List.finRange 3).foldl (fun z i => z ||| avail A B i j) 0)).sum
def cap (A B : Group) := min (capAB A B) (min (capAW A B) (capBW A B))

def avoided (A B : Group) : Bool := (flat A).all fun a => (flat B).all fun b => a != b

/-- Exact B49 right-center normalization: centers are ordered by their
    catalog indices, and pair dependencies are tested independently. -/
def partnerStars (a : Star) : List Star :=
  stars.filter (fun b => Nat.ble b.length a.length && cross a b)

def rightOf (a : Star) : List Group :=
    let P := partnerStars a
    P.flatMap fun b =>
      (P.filter fun c => Nat.ble c.length b.length && cross b c &&
        Nat.ble 2 (a.length+b.length+c.length)).map fun c => (a,b,c)

def rightProfiles : List Group := stars.flatMap rightOf

def testCell (B : Group) (ab : Star × Star) : Bool :=
  let A := left ab
  !(Nat.ble 8 (size A + size B) && avoided A B) ||
    Nat.ble (2 + size A + size B + cap A B) 18

def testRight (a : Star) : Bool := (rightOf a).all (fun B => leftTails.all (testCell B))

theorem catalog_count : stars.length = 232 := by decide


end OML.ShanR9A0
namespace OML.ShanR9A0
open List
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

abbrev Mixed := Fin 3 × Fin 3 × Fin 7
def AB (t : Mixed) := (t.1,t.2.1)
def AW (t : Mixed) := (t.1,t.2.2)
def BW (t : Mixed) := (t.2.1,t.2.2)

private theorem bit_fold_or {α : Type} (f : α → Nat) (l : List α) (i z : Nat)
    (h : z.testBit i = true ∨ ∃ a ∈ l, (f a).testBit i = true) :
    (l.foldl (fun z a => z ||| f a) z).testBit i = true := by
  induction l generalizing z with
  | nil => simpa using h
  | cons a xs ih =>
    change (xs.foldl (fun z a => z ||| f a) (z ||| f a)).testBit i = true
    apply ih
    rcases h with h|⟨x,hx,hx1⟩
    · exact .inl (by simp [h])
    · rcases List.mem_cons.mp hx with rfl|hx
      · exact .inl (by simp [hx1])
      · exact .inr ⟨x,hx,hx1⟩

private theorem subset_length {α : Type} [BEq α] [LawfulBEq α]
    {xs ys : List α} (nd : xs.Nodup) (sub : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ha := sub (List.mem_cons_self)
    obtain ⟨hnot,hnd⟩ := List.nodup_cons.mp nd
    have hsub : xs ⊆ ys.erase a := by
      intro x hx
      have hn : x ≠ a := fun e => hnot (e ▸ hx)
      exact (List.mem_erase_of_ne hn).mpr (sub (List.mem_cons.mpr (.inr hx)))
    have ht := ih hnd hsub
    rw [List.length_erase_of_mem ha] at ht
    have p := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

private def choicesAB (A B : Group) : List (Fin 3 × Fin 3) :=
  (List.finRange 3).flatMap fun i =>
    ((List.finRange 3).filter fun j => avail A B i j != 0).map fun j => (i,j)

private def choicesAW (A B : Group) : List (Fin 3 × Fin 7) :=
  (List.finRange 3).flatMap fun i =>
    ((List.finRange 7).filter fun w =>
      ((List.finRange 3).foldl (fun z j => z ||| avail A B i j) 0).testBit w.val).map fun w => (i,w)

private def choicesBW (A B : Group) : List (Fin 3 × Fin 7) :=
  (List.finRange 3).flatMap fun j =>
    ((List.finRange 7).filter fun w =>
      ((List.finRange 3).foldl (fun z i => z ||| avail A B i j) 0).testBit w.val).map fun w => (j,w)

private theorem choiceAB_len (A B : Group) : (choicesAB A B).length = capAB A B := by
  unfold choicesAB capAB
  rw [List.length_flatMap,List.length_flatMap]
  simp

private theorem fin_filter_bit (x : Nat) :
    ((List.finRange 7).filter fun w => x.testBit w.val).length = count7 x := by
  unfold count7
  have h : (List.finRange 7).map Fin.val = List.range 7 := by decide
  rw [←h,List.filter_map,List.length_map]
  rfl

private theorem choiceAW_len (A B : Group) : (choicesAW A B).length = capAW A B := by
  unfold choicesAW capAW
  rw [List.length_flatMap]
  simp [fin_filter_bit]

private theorem choiceBW_len (A B : Group) : (choicesBW A B).length = capBW A B := by
  unfold choicesBW capBW
  rw [List.length_flatMap]
  simp [fin_filter_bit]

/-- Mathematical counting interface for the exact B49 Type-2 projection
    cap. The three projection no-duplicate assumptions are the distinct-pair
    condition of a genuine linear triple family; admissibility is explicit. -/
theorem projection_cap (A B : Group) (T : List Mixed)
    (hAB : (T.map AB).Nodup) (hAW : (T.map AW).Nodup) (hBW : (T.map BW).Nodup)
    (admit : ∀ t ∈ T, (avail A B t.1 t.2.1).testBit t.2.2.val = true) :
    T.length ≤ cap A B := by
  have hsubAB : T.map AB ⊆ choicesAB A B := by
    intro q hq
    obtain ⟨⟨i,j,w⟩,ht,rfl⟩ := List.mem_map.mp hq
    have hBit := admit (i,j,w) ht
    have hNZ : avail A B i j ≠ 0 := by
      intro he
      rw [he] at hBit
      simp at hBit
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr
      ⟨j,List.mem_filter.mpr ⟨List.mem_finRange _,bne_iff_ne.mpr hNZ⟩,rfl⟩⟩
  have hsubAW : T.map AW ⊆ choicesAW A B := by
    intro q hq
    obtain ⟨⟨i,j,w⟩,ht,rfl⟩ := List.mem_map.mp hq
    have hb := bit_fold_or (fun j => avail A B i j) (List.finRange 3) w.val 0
      (.inr ⟨j,List.mem_finRange j,admit (i,j,w) ht⟩)
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr
      ⟨w,List.mem_filter.mpr ⟨List.mem_finRange _,hb⟩,rfl⟩⟩
  have hsubBW : T.map BW ⊆ choicesBW A B := by
    intro q hq
    obtain ⟨⟨i,j,w⟩,ht,rfl⟩ := List.mem_map.mp hq
    have hb := bit_fold_or (fun i => avail A B i j) (List.finRange 3) w.val 0
      (.inr ⟨i,List.mem_finRange i,admit (i,j,w) ht⟩)
    exact List.mem_flatMap.mpr ⟨j,List.mem_finRange _,List.mem_map.mpr
      ⟨w,List.mem_filter.mpr ⟨List.mem_finRange _,hb⟩,rfl⟩⟩
  have la := subset_length hAB hsubAB
  have lb := subset_length hAW hsubAW
  have lc := subset_length hBW hsubBW
  rw [List.length_map,choiceAB_len] at la
  rw [List.length_map,choiceAW_len] at lb
  rw [List.length_map,choiceBW_len] at lc
  exact Nat.le_min.mpr ⟨la,Nat.le_min.mpr ⟨lb,lc⟩⟩


#print axioms projection_cap
end OML.ShanR9A0
namespace OML.ShanR9A0
open List
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

private theorem fold_or_bit_clear {α : Type} (f : α → Nat) (L : List α) (i z : Nat)
    (hz : z.testBit i = false) (h : ∀ a ∈ L, (f a).testBit i = false) :
    (L.foldl (fun z a => z ||| f a) z).testBit i = false := by
  induction L generalizing z with
  | nil => exact hz
  | cons a as ih =>
    change (as.foldl (fun z a => z ||| f a) (z ||| f a)).testBit i = false
    apply ih
    · have hb := h a (by simp)
      simp [hz,hb]
    · intro b hb
      exact h b (by simp [hb])

private theorem test127 (w : Fin 7) : (127 : Nat).testBit w.val = true := by
  have h : (List.range 7).all (fun i => (127 : Nat).testBit i) = true := by decide
  exact List.all_eq_true.mp h w.val (List.mem_range.mpr w.isLt)

private theorem used_bit_clear (S : Star) (w : Fin 7)
    (h : ∀ x ∈ S, x.testBit w.val = false) :
    (used S).testBit w.val = false :=
  fold_or_bit_clear id S w.val 0 (by simp) h

private theorem room_bit_clear (A B : Star) (w : Fin 7)
    (h : ∀ a ∈ A, ∀ b ∈ B, a&&&b=0 → a.testBit w.val = true ∨ b.testBit w.val = true) :
    (room A B).testBit w.val = false := by
  unfold room
  have aux (L : Star) (z : Nat) (hz : z.testBit w.val = false)
      (he : ∀ a∈L, ∀ b∈B, a&&&b=0 → a.testBit w.val=true ∨ b.testBit w.val=true) :
      (L.foldl (fun z a => B.foldl (fun q b => if a&&&b=0 then q ||| (127 ^^^ (a|||b)) else q) z) z).testBit w.val = false := by
    induction L generalizing z with
    | nil => exact hz
    | cons a as ih =>
      change (as.foldl _ (B.foldl _ z)).testBit w.val = false
      apply ih
      · have hh (b : Nat) (hb : b ∈ B) :
          ((if a&&&b=0 then 127 ^^^ (a|||b) else 0) : Nat).testBit w.val = false := by
          by_cases hbit : a&&&b=0
          · have hf := he a (by simp) b hb hbit
            rcases hf with f|f <;> simp [hbit,test127,f]
          · simp [hbit]
        have hEq : (fun q b : Nat => if a&&&b=0 then q ||| (127 ^^^ (a|||b)) else q) =
            (fun q b : Nat => q ||| if a&&&b=0 then 127 ^^^ (a|||b) else 0) := by
          funext q b
          by_cases H : a&&&b=0 <;> simp [H]
        rw [hEq]
        exact fold_or_bit_clear _ B w.val z hz hh
      · intro a ha b hb hbit
        exact he a (by simp [ha]) b hb hbit
  exact aux A 0 (by simp) h

private theorem blocked_bit_clear (A B : Group) (i j : Fin 3) (w : Fin 7)
    (guard : ∀ a : Fin 3, a ≠ i → ∀ b : Fin 3, b ≠ j →
      ∀ x ∈ getStar A a, ∀ y ∈ getStar B b,
        x&&&y=0 → x.testBit w.val=true ∨ y.testBit w.val=true) :
    (blockedBy A B i j).testBit w.val = false := by
  let C := List.finRange 3
  let inn := fun (a : Fin 3) (z : Nat) => C.foldl
      (fun q b => if b=j then q else q ||| room (getStar A a) (getStar B b)) z
  have IH (a : Fin 3) (ha : a≠i) (z : Nat) (hz : z.testBit w.val=false) :
      (inn a z).testBit w.val=false := by
    unfold inn
    have hEq : (fun q : Nat => fun b : Fin 3 => if b=j then q else q ||| room (getStar A a) (getStar B b)) =
        (fun q : Nat => fun b : Fin 3 => q ||| if b=j then 0 else room (getStar A a) (getStar B b)) := by
      funext q b
      by_cases h : b=j <;> simp [h]
    rw [hEq]
    apply fold_or_bit_clear _ C _ _ hz
    intro b _
    by_cases hb : b=j
    · simp [hb]
    · rw [ite_eq_right hb]
      exact room_bit_clear _ _ _ (guard a ha b hb)
  have aux (C0 : List (Fin 3)) (z : Nat) (hz : z.testBit w.val=false) :
      (C0.foldl (fun q a => if a=i then q else inn a q) z).testBit w.val=false := by
    induction C0 generalizing z with
    | nil => exact hz
    | cons a as ih =>
      change (as.foldl _ (if a=i then z else inn a z)).testBit w.val = false
      apply ih
      by_cases ha : a=i
      · simp [ha,hz]
      · rw [ite_eq_right ha]
        exact IH a ha z hz
  exact aux C 0 (by simp)

/-- Sound B49 bitmask translation of the two local conditions imposed by
    linearity and absence of a third disjoint triple. -/
theorem slot_admissible (A B : Group) (i j : Fin 3) (w : Fin 7)
    (L : ∀ e ∈ getStar A i, e.testBit w.val = false)
    (R : ∀ e ∈ getStar B j, e.testBit w.val = false)
    (guard : ∀ a : Fin 3, a ≠ i → ∀ b : Fin 3, b ≠ j →
      ∀ x ∈ getStar A a, ∀ y ∈ getStar B b,
        x&&&y=0 → x.testBit w.val=true ∨ y.testBit w.val=true) :
    (avail A B i j).testBit w.val = true := by
  simp [avail,test127,used_bit_clear _ _ L,used_bit_clear _ _ R,blocked_bit_clear _ _ _ _ _ guard]

#print axioms slot_admissible
end OML.ShanR9A0
namespace OML.ShanR9A0
open List
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def NTriple (t : List (Fin 13)) : Prop := t.length = 3 ∧ t.Nodup
def Linear (F : List (List (Fin 13))) : Prop :=
  ∀ s ∈ F, ∀ t ∈ F, s ≠ t → ∀ a b, a ∈ s → a ∈ t → b ∈ s → b ∈ t → a=b
def Disjoint (s t : List (Fin 13)) : Prop := ∀ a, a ∈ s → a ∈ t → False

private theorem erase_star_lengths (F : List (List (Fin 13))) (x : Fin 13)
    (h : ∀ e ∈ F, e.length = 3 ∧ x ∈ e) :
    (F.flatMap (fun e => e.erase x)).length = 2*F.length := by
  induction F with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨ha,hm⟩ := h a (by simp)
    have H := ih (fun b hb => h b (by simp [hb]))
    rw [List.flatMap_cons,List.length_append,List.length_erase_of_mem hm,ha,H,List.length_cons,Nat.mul_succ]
    omega

private theorem erase_star_nodup (F : List (List (Fin 13))) (x : Fin 13)
    (nd : F.Nodup) (h : ∀ e ∈ F, e.Nodup ∧ x ∈ e) (lin : Linear F) :
    (F.flatMap (fun e => e.erase x)).Nodup := by
  induction F with
  | nil => simp
  | cons a as ih =>
    obtain ⟨hna,hnd⟩ := List.nodup_cons.mp nd
    have ha := h a (by simp)
    rw [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨ha.1.erase x,ih hnd (fun e he => h e (by simp [he]))
      (fun e he f hf => lin e (by simp [he]) f (by simp [hf])),?_⟩
    intro y hy z hz hd
    subst z
    obtain ⟨b,hb,hyb⟩ := List.mem_flatMap.mp hz
    have hbb := h b (by simp [hb])
    have h1 := ha.1.mem_erase_iff.mp hy
    have h2 := hbb.1.mem_erase_iff.mp hyb
    have h' := lin a (by simp) b (by simp [hb]) (fun eq => hna (eq.symm ▸ hb))
      y x h1.2 h2.2 ha.2 hbb.2
    exact h1.1 h'

theorem star_degree_bound (F : List (List (Fin 13))) (x : Fin 13)
    (U : List (Fin 13)) (nd : F.Nodup) (h : ∀ e ∈ F, NTriple e ∧ x ∈ e)
    (lin : Linear F) (domain : ∀ e ∈ F, e.erase x ⊆ U) :
    2*F.length ≤ U.length := by
  have Hlen := erase_star_lengths F x (fun e he => ⟨(h e he).1.1,(h e he).2⟩)
  have Hnd := erase_star_nodup F x nd (fun e he => ⟨(h e he).1.2,(h e he).2⟩) lin
  rw [←Hlen]
  apply subset_length Hnd
  intro y hy
  obtain ⟨e,he,hym⟩ := List.mem_flatMap.mp hy
  exact domain e he hym

private theorem filter_nd_length_of_bound {α β : Type}
    (xs : List α) (f : α → List β) (n : Nat)
    (h : ∀ a ∈ xs, (f a).length ≤ n) : (xs.flatMap f).length ≤ n*xs.length := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    have a1 := h a (by simp)
    have a2 := ih (fun b hb => h b (by simp [hb]))
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    omega

theorem exists_disjoint_19 (F : List (List (Fin 13))) (nd : F.Nodup)
    (h3 : ∀ e ∈ F, NTriple e) (lin : Linear F) (many : 19≤F.length) :
    ∃ A ∈ F, ∃ B ∈ F, Disjoint A B := by
  classical
  apply Classical.byContradiction
  intro bad
  have hne : F ≠ [] := by
    intro e
    simp [e] at many
  obtain ⟨A,hA⟩ := List.exists_mem_of_ne_nil F hne
  let G := F.erase A
  let U := (List.finRange 13).filter (fun x => !A.contains x)
  let star := fun x => G.filter (fun e => e.contains x)
  have lenU : U.length = 10 := by
    have comp {α : Type} (V : List α) (p : α → Bool) :
        (V.filter p).length + (V.filter (fun v => !(p v))).length = V.length := by
      induction V with
      | nil => rfl
      | cons a V ih => cases e : p a <;> simp [e] <;> omega
    have hsum := comp (List.finRange 13) (fun x => A.contains x)
    have pe : List.Perm ((List.finRange 13).filter (fun x => A.contains x)) A := by
      apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (h3 A hA).2).mpr
      intro x
      simp
    rw [pe.length_eq,(h3 A hA).1,List.length_finRange] at hsum
    change (_ : Nat) + U.length = 13 at hsum
    omega
  have gf : G ⊆ F := fun {_} h => List.mem_of_mem_erase h
  have gl : G.length = F.length-1 := List.length_erase_of_mem hA
  have nodG : G.Nodup := nd.erase A
  have sm (x : Fin 13) (hx : x ∈ A) : (star x).length≤5 := by
    have ht (e : List (Fin 13)) (he : e ∈ star x) : NTriple e ∧ x∈e := by
      exact ⟨h3 e (gf (List.mem_filter.mp he).1),List.contains_iff_mem.mp (List.mem_filter.mp he).2⟩
    have hstar : star x ⊆ F := fun {_} he => gf (List.mem_filter.mp he).1
    have cap := star_degree_bound (star x) x U (nodG.filter _) ht
      (fun s hs t x => lin s (hstar hs) t (hstar x)) ?_
    · omega
    · intro e he y hy
      have ge := (List.mem_filter.mp he).1
      have ne := (nd.mem_erase_iff.mp ge).1
      have ex := (ht e he).2
      have hyy := ((ht e he).1.2.mem_erase_iff.mp hy)
      have outside : y∉A := fun yy => hyy.1 (lin e (gf ge) A hA ne y x hyy.2 yy ex hx)
      exact List.mem_filter.mpr ⟨List.mem_finRange _,by simp [outside]⟩
  have sub : G ⊆ A.flatMap star := by
    intro e he
    have this : ¬ Disjoint A e := fun h => bad ⟨A,hA,e,gf he,h⟩
    have meet : ∃ x ∈ A, x∈e := by
      apply Classical.byContradiction
      intro contra
      exact this (fun x hx hy => contra ⟨x,hx,hy⟩)
    obtain ⟨x,hx,hy⟩ := meet
    exact List.mem_flatMap.mpr ⟨x,hx,List.mem_filter.mpr ⟨he,List.contains_iff_mem.mpr hy⟩⟩
  have bb := subset_length nodG sub
  have hh := filter_nd_length_of_bound A star 5 sm
  rw [gl,(h3 A hA).1] at *
  omega

#print axioms star_degree_bound
#print axioms exists_disjoint_19
end OML.ShanR9A0
namespace OML.ShanR9A0
open List
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000

def HasThreeMatching (F : List (List (Fin 13))) : Prop :=
  ∃ a ∈ F, ∃ b ∈ F, ∃ c ∈ F, Disjoint a b ∧ Disjoint a c ∧ Disjoint b c

def hit (a e : List (Fin 13)) : Bool := e.any (fun v => a.contains v)

private theorem hit_iff (a e : List (Fin 13)) :
    hit a e = true ↔ ∃ v ∈ a, v ∈ e := by
  simp only [hit,List.any_eq_true,List.contains_iff_mem]
  exact ⟨fun ⟨v,hv,hv'⟩ => ⟨v,hv',hv⟩,fun ⟨v,hv,hv'⟩ => ⟨v,hv',hv⟩⟩

private theorem len_filter_complement {α : Type} (L : List α) (p : α → Bool) :
    (L.filter p).length + (L.filter (fun a => !(p a))).length = L.length := by
  induction L with
  | nil => rfl
  | cons a as ih => cases e : p a <;> simp [e] <;> omega

private theorem nodup_map_of_injOn {α β : Type} (L : List α) (f : α → β) (nd : L.Nodup)
    (inj : ∀ a ∈ L, ∀ b ∈ L, f a = f b → a=b) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a as ih =>
    obtain ⟨ha,hn⟩ := List.nodup_cons.mp nd
    rw [List.map_cons]
    refine List.nodup_cons.mpr ⟨?_,ih hn (fun x hx y hy => inj x (by simp [hx]) y (by simp [hy]))⟩
    intro hb
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp hb
    exact ha ((inj b (by simp [hb]) a (by simp) eq) ▸ hb)

/-- Exact B49 first normalized count: once disjoint A/B are selected,
    at most nine triples meet both, and at least eight other triples are
    one-anchor triples. This lemma is on arbitrary original Fin13 label lists. -/
theorem anchor_counts {F : List (List (Fin 13))} (nd : F.Nodup)
    (h3 : ∀ e ∈ F, NTriple e) (lin : Linear F) (many : 19 ≤ F.length)
    (no3 : ¬ HasThreeMatching F) {A B : List (Fin 13)}
    (ha : A ∈ F) (hb : B ∈ F) (disj : Disjoint A B) :
    let G := (F.erase A).erase B
    (((G.filter (fun e => hit A e && hit B e)).length ≤ 9) ∧
      8 ≤ (G.filter (fun e => hit A e && !hit B e)).length +
        (G.filter (fun e => !hit A e && hit B e)).length) := by
  classical
  let G := (F.erase A).erase B
  let X := G.filter (fun e => hit A e && hit B e)
  let Y := G.filter (fun e => hit A e && !hit B e)
  let Z := G.filter (fun e => !hit A e && hit B e)
  have ndG : G.Nodup := (nd.erase A).erase B
  have sub : G ⊆ F := fun {_} h => List.mem_of_mem_erase (List.mem_of_mem_erase h)
  have ab : A ≠ B := by
    intro he
    have hn : A ≠ [] := by
      intro hh
      have h := (h3 A ha).1
      simp [hh] at h
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil A hn
    exact disj x hx (he ▸ hx)
  have hlen : G.length = F.length-2 := by
    have hb' : B ∈ F.erase A := nd.mem_erase_iff.mpr ⟨ab.symm,hb⟩
    unfold G
    rw [List.length_erase_of_mem hb',List.length_erase_of_mem ha]
    omega
  have each (e : List (Fin 13)) (he : e∈G) : hit A e = true ∨ hit B e = true := by
    by_cases hA : hit A e = true
    · exact .inl hA
    · by_cases hB : hit B e = true
      · exact .inr hB
      · have dA : Disjoint A e := fun x hx he => hA ((hit_iff _ _).mpr ⟨x,hx,he⟩)
        have dB : Disjoint B e := fun x hx he => hB ((hit_iff _ _).mpr ⟨x,hx,he⟩)
        exact False.elim (no3 ⟨A,ha,B,hb,e,sub he,disj,dA,dB⟩)
  have eLen (L : List (List (Fin 13))) (hh : ∀ e∈L, hit A e = true ∨ hit B e = true) :
      (L.filter (fun e => hit A e && hit B e)).length +
        (L.filter (fun e => hit A e && !hit B e)).length+
        (L.filter (fun e => !hit A e && hit B e)).length = L.length := by
    induction L with
    | nil => rfl
    | cons a as ih =>
      have k := hh a (by simp)
      have hj := ih (fun b hb => hh b (by simp [hb]))
      cases ea : hit A a <;> cases eb : hit B a <;> simp [ea,eb] at k ⊢ <;> omega
  have total : X.length+Y.length+Z.length = G.length := eLen G each
  have anchorPair (e : List (Fin 13)) (he : e∈X) :
      ∃ a ∈ A, ∃ b ∈ B, a∈e ∧ b∈e := by
    obtain ⟨_,hm⟩ := List.mem_filter.mp he
    have ee : hit A e = true ∧ hit B e = true := by simpa only [Bool.and_eq_true] using hm
    obtain ⟨a,ha,ha'⟩ := (hit_iff A e).mp ee.1
    obtain ⟨b,hb,hb'⟩ := (hit_iff B e).mp ee.2
    exact ⟨a,ha,b,hb,ha',hb'⟩
  let pick : {e : List (Fin 13) // e∈X} → Fin 13 × Fin 13 :=
    fun e => (Classical.choose (anchorPair e.val e.property),
      Classical.choose (Classical.choose_spec (anchorPair e.val e.property)).2)
  have atPair (e : {e : List (Fin 13) // e∈X}) :
      (pick e).1 ∈ A ∧ (pick e).2 ∈ B ∧ (pick e).1 ∈ e.val ∧ (pick e).2 ∈ e.val := by
    have hA := Classical.choose_spec (anchorPair e.val e.property)
    have hB := Classical.choose_spec hA.2
    exact ⟨hA.1,hB.1,hB.2⟩
  have inj (e f : {e : List (Fin 13) // e∈X}) (h : pick e = pick f) : e=f := by
    have hE := atPair e
    have hF := atPair f
    have ge : e.val∈F := sub (List.mem_filter.mp e.property).1
    have gf : f.val∈F := sub (List.mem_filter.mp f.property).1
    apply Subtype.ext
    apply Classical.byContradiction
    intro ne
    rw [←h] at hF
    have eq := lin e.val ge f.val gf ne (pick e).1 (pick e).2 hE.2.2.1 hF.2.2.1 hE.2.2.2 hF.2.2.2
    exact disj (pick e).1 hE.1 (eq.symm ▸ hE.2.1)
  let U := A.flatMap fun a => B.map (fun b => (a,b))
  have subX : X.attach.map pick ⊆ U := by
    intro t ht
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp ht
    have p := atPair e
    exact List.mem_flatMap.mpr ⟨(pick e).1,p.1,List.mem_map.mpr ⟨(pick e).2,p.2.1,rfl⟩⟩
  have aNd : X.attach.Nodup := by
    have hN : (X.attach.map Subtype.val).Nodup := by
      rw [List.attach_map_subtype_val]
      exact ndG.filter _
    exact (List.pairwise_map.mp hN).imp (fun h e => h (congrArg Subtype.val e))
  have iNd := nodup_map_of_injOn X.attach pick aNd (fun e _ f _ h => inj e f h)
  have cap := subset_length iNd subX
  have lenU : U.length = 9 := by
    unfold U
    rw [List.length_flatMap]
    simp only [List.length_map,(h3 B hb).1]
    have cst (Q : List (Fin 13)) : (Q.map (fun _ => 3)).sum = 3*Q.length := by
      induction Q with
      | nil => rfl
      | cons a as ih =>
        rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.mul_succ]
        omega
    rw [cst,(h3 A ha).1]
  rw [List.length_map,List.length_attach,lenU] at cap
  change X.length ≤ 9 ∧ 8 ≤ Y.length + Z.length
  exact ⟨cap,by omega⟩

#print axioms anchor_counts
end OML.ShanR9A0
namespace OML.ShanR9A0
open List
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

def allPairs : List Nat := [3,5,9,17,33,65,6,10,18,34,66,12,20,36,68,24,40,72,48,80,96]

def genMatches (fuel used : Nat) : List Nat → List Star
  | [] => [[]]
  | a::as =>
    match fuel with
    | 0 => [[]]
    | f+1 => genMatches (f+1) used as ++
       if used&&&a=0 then (genMatches f (used|||a) as).map (fun s => a::s) else []

/-- Completeness of the small matchings catalogue up to permutation. -/
theorem genMatches_complete (fuel used : Nat) (es S : List Nat) (nd : S.Nodup)
    (sub : S ⊆ es) (hsize : S.length ≤ fuel)
    (okU : ∀ a ∈ S, used&&&a=0)
    (matchOK : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → a&&&b = 0) :
    ∃ T ∈ genMatches fuel used es, List.Perm S T := by
  classical
  induction es generalizing S fuel used with
  | nil =>
    have hh : S = [] := List.eq_nil_of_subset_nil sub
    exact ⟨[],by simp [genMatches],.of_eq hh⟩
  | cons a es ih =>
    cases fuel with
    | zero =>
      have hh : S = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hsize)
      exact ⟨[],by simp [genMatches],.of_eq hh⟩
    | succ f =>
      rw [genMatches]
      by_cases ha : a∈S
      · have h1 : S.erase a ⊆ es := by
          intro b hb
          have hm := nd.mem_erase_iff.mp hb
          exact (List.mem_cons.mp (sub hm.2)).resolve_left hm.1
        have hn : (S.erase a).length ≤ f := by rw [List.length_erase_of_mem ha]; omega
        have lin : ∀ x∈S.erase a, ∀ y∈S.erase a, x≠y → x&&&y=0 :=
          fun x hx y hy => matchOK x (List.mem_of_mem_erase hx) y (List.mem_of_mem_erase hy)
        have hNew : ∀ b ∈ S.erase a, (used|||a)&&&b=0 := by
          intro b hb
          have hh := nd.mem_erase_iff.mp hb
          rw [Nat.and_or_distrib_right,okU b hh.2,matchOK a ha b hh.2 hh.1.symm]
          rfl
        obtain ⟨U,hU,hperm⟩ := ih f (used|||a) (S.erase a) (nd.erase a) h1 hn hNew lin
        rw [ite_eq_left (okU a ha)]
        exact ⟨a::U,List.mem_append.mpr (.inr (List.mem_map.mpr ⟨U,hU,rfl⟩)),
          (List.perm_cons_erase ha).trans (.cons a hperm)⟩
      · have h1 : S ⊆ es := fun {_} hb => (List.mem_cons.mp (sub hb)).resolve_left (fun e=>ha (e ▸ hb))
        obtain ⟨U,hU,hperm⟩ := ih (f+1) used S nd h1 hsize okU matchOK
        exact ⟨U,List.mem_append.mpr (.inl hU),hperm⟩

theorem right_in_catalogue {a b c : Star} (ha : a ∈ stars) (hb : b ∈ stars) (hc : c ∈ stars)
    (hab : b.length ≤ a.length) (hbc : c.length ≤ b.length)
    (hxab : cross a b = true) (hxac : cross a c = true) (hxbc : cross b c = true)
    (hn : 2 ≤ a.length+b.length+c.length) : (a,b,c) ∈ rightProfiles := by
  have hac := Nat.le_trans hbc hab
  have hp1 : b ∈ partnerStars a := List.mem_filter.mpr ⟨hb,by simp [Nat.ble_eq,hab,hxab]⟩
  have hp2 : c ∈ partnerStars a := List.mem_filter.mpr ⟨hc,by simp [Nat.ble_eq,hac,hxac]⟩
  apply List.mem_flatMap.mpr
  refine ⟨a,ha,?_⟩
  unfold rightOf
  exact List.mem_flatMap.mpr
    ⟨b,hp1,List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨hp2,by simp [Nat.ble_eq,hbc,hxbc,hn]⟩,rfl⟩⟩

def leftLocal : List Star := stars.filter fun a => cross firstStar a && a.all (fun b => Nat.blt b 16)
def goodLeftPair (a b : Star) : Bool :=
   !(Nat.ble 2 (a.length+b.length) && cross a b) ||
     leftTails.contains (a,b) || leftTails.contains (b,a)

theorem leftCatalog : leftLocal.all (fun a => leftLocal.all (goodLeftPair a)) = true := by decide

theorem left_tail_catalogued {a b : Star} (ha : a∈leftLocal) (hb : b∈leftLocal)
    (hsize : 2 ≤ a.length+b.length) (crossAB : cross a b = true) :
    (a,b) ∈ leftTails ∨ (b,a) ∈ leftTails := by
  have H := List.all_eq_true.mp (List.all_eq_true.mp leftCatalog a ha) b hb
  simpa [goodLeftPair,Nat.ble_eq_true_of_le hsize,crossAB,Bool.or_eq_true,contains_iff_mem] using H

#print axioms genMatches_complete
#print axioms right_in_catalogue
#print axioms left_tail_catalogued
end OML.ShanR9A0
namespace OML.ShanR9A0
open List

/-- Probe the cheap anchor-pair projection first; almost every normalized
    profile in the independent replay terminates at that comparison. -/
def testCellFast (B : Group) (ab : Star × Star) : Bool :=
  let A := left ab
  let k := 2 + size A + size B
  !(Nat.ble 8 (size A + size B) && avoided A B) ||
    Nat.ble (k + capAB A B) 18 ||
    Nat.ble (k + capAW A B) 18 ||
    Nat.ble (k + capBW A B) 18

def testRightFast (a : Star) : Bool := (rightOf a).all (fun B => leftTails.all (testCellFast B))

theorem fast_cell_sound (B : Group) (ab : Star × Star) (h : testCellFast B ab = true) :
    testCell B ab = true := by
  unfold testCellFast at h
  unfold testCell
  simp only [Bool.or_eq_true,Nat.ble_eq] at h ⊢
  rcases h with ((no|p)|q)|r
  · exact .inl no
  · exact .inr (Nat.le_trans (Nat.add_le_add_left (Nat.min_le_left _ _) _) p)
  · exact .inr (Nat.le_trans
      (Nat.add_le_add_left (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)) _) q)
  · exact .inr (Nat.le_trans
      (Nat.add_le_add_left (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)) _) r)

theorem fast_right_sound (a : Star) (h : testRightFast a = true) :
    testRight a = true := by
  apply List.all_eq_true.mpr
  intro B hb
  apply List.all_eq_true.mpr
  intro ab hl
  exact fast_cell_sound B ab (List.all_eq_true.mp (List.all_eq_true.mp h B hb) ab hl)

#print axioms fast_right_sound
end OML.ShanR9A0

namespace OML.ShanR9A0
open List

def splitPairs : List Nat → List (Nat × List Nat)
  | [] => []
  | a::as => splitPairs as ++ [(a,as)]

def chunkMatches (x : Nat × List Nat) : List Star :=
  (genMatches 2 x.1 x.2).map (fun l => x.1::l)

theorem genMatches_split (es : List Nat) :
    genMatches 3 0 es = [] :: ((splitPairs es).flatMap chunkMatches) := by
  induction es with
  | nil => rfl
  | cons a as ih =>
    have hzero : 0 &&& a = 0 := by simp
    rw [genMatches,ite_eq_left hzero,ih]
    simp [splitPairs,chunkMatches]

def checkChunk (x : Nat × List Nat) : Bool := (chunkMatches x).all (fun t => stars.contains t)

private theorem chunk0 : checkChunk (3,[5,9,17,33,65,6,10,18,34,66,12,20,36,68,24,40,72,48,80,96]) = true := by decide
private theorem chunk1 : checkChunk (5,[9,17,33,65,6,10,18,34,66,12,20,36,68,24,40,72,48,80,96]) = true := by decide
private theorem chunk2 : checkChunk (9,[17,33,65,6,10,18,34,66,12,20,36,68,24,40,72,48,80,96]) = true := by decide
private theorem chunk3 : checkChunk (17,[33,65,6,10,18,34,66,12,20,36,68,24,40,72,48,80,96]) = true := by decide
private theorem chunk4 : checkChunk (33,[65,6,10,18,34,66,12,20,36,68,24,40,72,48,80,96]) = true := by decide
private theorem chunk5 : checkChunk (65,[6,10,18,34,66,12,20,36,68,24,40,72,48,80,96]) = true := by decide
private theorem chunk6 : checkChunk (6,[10,18,34,66,12,20,36,68,24,40,72,48,80,96]) = true := by decide
private theorem chunk7 : checkChunk (10,[18,34,66,12,20,36,68,24,40,72,48,80,96]) = true := by decide
private theorem chunk8 : checkChunk (18,[34,66,12,20,36,68,24,40,72,48,80,96]) = true := by decide
private theorem chunk9 : checkChunk (34,[66,12,20,36,68,24,40,72,48,80,96]) = true := by decide
private theorem chunk10 : checkChunk (66,[12,20,36,68,24,40,72,48,80,96]) = true := by decide
private theorem chunk11 : checkChunk (12,[20,36,68,24,40,72,48,80,96]) = true := by decide
private theorem chunk12 : checkChunk (20,[36,68,24,40,72,48,80,96]) = true := by decide
private theorem chunk13 : checkChunk (36,[68,24,40,72,48,80,96]) = true := by decide
private theorem chunk14 : checkChunk (68,[24,40,72,48,80,96]) = true := by decide
private theorem chunk15 : checkChunk (24,[40,72,48,80,96]) = true := by decide
private theorem chunk16 : checkChunk (40,[72,48,80,96]) = true := by decide
private theorem chunk17 : checkChunk (72,[48,80,96]) = true := by decide
private theorem chunk18 : checkChunk (48,[80,96]) = true := by decide
private theorem chunk19 : checkChunk (80,[96]) = true := by decide
private theorem chunk20 : checkChunk (96,[]) = true := by decide

theorem matchChunksCovered : (splitPairs allPairs).all checkChunk = true := by
  simp only [allPairs,splitPairs,List.all_append,List.all_cons,List.all_nil,Bool.true_and,
    chunk0,chunk1,chunk2,chunk3,chunk4,chunk5,chunk6,chunk7,chunk8,chunk9,chunk10,chunk11,chunk12,chunk13,chunk14,chunk15,chunk16,chunk17,chunk18,chunk19,chunk20]

theorem full_catalogue_check : (genMatches 3 0 allPairs).all (fun s => stars.contains s) = true := by
  apply List.all_eq_true.mpr
  intro T hT
  rw [genMatches_split] at hT
  rcases List.mem_cons.mp hT with rfl | h
  · decide
  · obtain ⟨x,hx,hy⟩ := List.mem_flatMap.mp h
    exact List.all_eq_true.mp (List.all_eq_true.mp matchChunksCovered x hx) T hy

theorem stars_complete (S : Star) (nd : S.Nodup) (hsize : S.length ≤ 3)
    (sub : S ⊆ allPairs) (ok : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → a&&&b = 0) :
    ∃ T ∈ stars, List.Perm S T := by
  obtain ⟨T,hT,hperm⟩ := genMatches_complete 3 0 allPairs S nd sub hsize (by simp) ok
  exact ⟨T,List.contains_iff_mem.mp (List.all_eq_true.mp full_catalogue_check T hT),hperm⟩

#print axioms full_catalogue_check
#print axioms stars_complete
end OML.ShanR9A0
namespace OML.ShanR9A0
open List
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Extend ordered anchors and the two chosen disjoint outlet pairs to all
    physical labels, without changing the order of their first ten slots. -/
theorem ordered_anchor_frame (A B C D : List (Fin 13))
    (ha : A.length=3) (hb : B.length=3) (hc : C.length=2) (hd : D.length=2)
    (nd : (A++B++C++D).Nodup) :
    ∃ R : List (Fin 13), R.length=3 ∧ (A++B++C++D++R).Nodup ∧
      (A++B++C++D++R).length=13 ∧ ∀ x, x∈A++B++C++D++R := by
  let S := A++B++C++D
  let U := List.finRange 13
  let R := U.filter (fun x => !(S.contains x))
  have lenS : S.length=10 := by simp [S,ha,hb,hc,hd]
  have ndU : U.Nodup := List.nodup_finRange _
  have isS : List.Perm (U.filter (fun x => S.contains x)) S := by
    apply (List.perm_ext_iff_of_nodup (ndU.filter _) nd).mpr
    intro x
    simp [U,S]
  have hlen := len_filter_complement U (fun x => S.contains x)
  have lenU : U.length=13 := List.length_finRange
  rw [isS.length_eq,lenS,lenU] at hlen
  have lenR : R.length=3 := by
    change 10 + R.length = 13 at hlen
    omega
  have hdR : R.Nodup := ndU.filter _
  refine ⟨R,lenR,?_,?_,?_⟩
  · change (S++R).Nodup
    refine List.nodup_append.mpr ⟨nd,hdR,?_⟩
    intro x hx y hy e
    subst y
    have hp := (List.mem_filter.mp hy).2
    have hc : S.contains x = true := List.contains_iff_mem.mpr hx
    rw [hc] at hp
    simp at hp
  · change (S++R).length=13
    rw [List.length_append,lenS,lenR]
  · intro x
    change x∈S++R
    by_cases h : x∈S
    · exact List.mem_append.mpr (.inl h)
    · exact List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨List.mem_finRange _,by simp [h]⟩))

def framePoint (O : List (Fin 13)) (hl : O.length=13) (i : Fin 13) : Fin 13 :=
  O[i.val]'(hl.symm ▸ i.isLt)

theorem framePoint_injective {O : List (Fin 13)} (hl : O.length=13) (hnd : O.Nodup) :
    ∀ i j, framePoint O hl i = framePoint O hl j → i = j := by
  intro i j e
  exact Fin.ext (hnd.eq_of_getElem_eq (hl.symm ▸ i.isLt) (hl.symm ▸ j.isLt) e)

theorem framePoint_surjective {O : List (Fin 13)} (hl : O.length=13) (all : ∀ x, x∈O) :
    ∀ x, ∃ i : Fin 13, framePoint O hl i=x := by
  intro x
  obtain ⟨j,hj,hj'⟩ := List.mem_iff_getElem.mp (all x)
  exact ⟨⟨j,hl ▸ hj⟩,hj'⟩

def pairMask (x y : Fin 7) : Nat := (2^x.val) ||| (2^y.val)

theorem pairMask_bit (x y w : Fin 7) :
    (pairMask x y).testBit w.val = true ↔ w=x ∨ w=y := by
  rw [pairMask,Nat.testBit_or,Nat.testBit_two_pow,Nat.testBit_two_pow]
  simp only [Bool.or_eq_true,decide_eq_true_eq]
  exact ⟨fun h => h.elim (fun e => .inl (Fin.ext e.symm)) (fun e => .inr (Fin.ext e.symm)),
    fun h => h.elim (fun e => .inl (congrArg Fin.val e.symm)) (fun e => .inr (congrArg Fin.val e.symm))⟩

theorem pairMask_iff_shared_zero (a b c d : Fin 7) :
    pairMask a b &&& pairMask c d = 0 ↔
      ∀ w : Fin 7, (w=a ∨ w=b) → (w=c ∨ w=d) → False := by
  constructor
  · intro h w hw hw'
    have k := congrArg (fun t : Nat => t.testBit w.val) h
    rw [Nat.testBit_and,(pairMask_bit _ _ _).mpr hw,(pairMask_bit _ _ _).mpr hw'] at k
    simp at k
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases hi : i < 7
    · let w : Fin 7 := ⟨i,hi⟩
      by_cases ha : (pairMask a b).testBit w.val = true
      · have hb : (pairMask c d).testBit w.val = false := by
          cases e : (pairMask c d).testBit w.val
          · rfl
          · exact False.elim (h w ((pairMask_bit _ _ _).mp ha) ((pairMask_bit _ _ _).mp e))
        change ((pairMask a b).testBit w.val && (pairMask c d).testBit w.val) = _
        simp [ha,hb]
      · have ha' : (pairMask a b).testBit w.val = false := by simpa using ha
        change ((pairMask a b).testBit w.val && (pairMask c d).testBit w.val) = _
        simp [ha']
    · have ha : a.val ≠ i := by have hh := a.isLt; omega
      have hb : b.val ≠ i := by have hh := b.isLt; omega
      simp [pairMask,Nat.testBit_two_pow,ha,hb]

theorem pairMask_mem_allPairs (a b : Fin 7) (h : a≠b) : pairMask a b ∈ allPairs := by
  have tab : (List.finRange 7).all (fun x => (List.finRange 7).all (fun y =>
      (x==y) || allPairs.contains (pairMask x y))) = true := by decide
  have q := List.all_eq_true.mp (List.all_eq_true.mp tab a (List.mem_finRange _)) b (List.mem_finRange _)
  simpa [Bool.or_eq_true,beq_iff_eq,contains_iff_mem,h] using q

#print axioms ordered_anchor_frame
#print axioms framePoint_injective
#print axioms framePoint_surjective
#print axioms pairMask_bit
#print axioms pairMask_iff_shared_zero
#print axioms pairMask_mem_allPairs
end OML.ShanR9A0
namespace OML.ShanR9A0
open List

def RowsVerified : Prop := ∀ a ∈ stars, testRight a = true

theorem rows_verified_of_all (h : stars.all testRight = true) : RowsVerified :=
  fun a ha => List.all_eq_true.mp h a ha

theorem normalized_cap_of_rows (rows : RowsVerified)
    {L : Star × Star} (hl : L ∈ leftTails) {B : Group} (hb : B ∈ rightProfiles)
    (hn : 8 ≤ size (left L) + size B) (ha : avoided (left L) B = true) :
    2 + size (left L) + size B + cap (left L) B ≤ 18 := by
  obtain ⟨a,ha',hB⟩ := List.mem_flatMap.mp hb
  have tr := List.all_eq_true.mp (rows a ha') B hB
  have test := List.all_eq_true.mp tr L hl
  have hn' : Nat.ble 8 (size (left L) + size B) = true := Nat.ble_eq_true_of_le hn
  simpa [testCell,hn',ha,Nat.ble_eq] using test

theorem normalized_total_cap_of_rows (rows : RowsVerified)
    {L : Star × Star} (hl : L ∈ leftTails) {B : Group} (hb : B ∈ rightProfiles)
    (hn : 8 ≤ size (left L) + size B) (ha : avoided (left L) B = true) (T : List Mixed)
    (hAB : (T.map AB).Nodup) (hAW : (T.map AW).Nodup) (hBW : (T.map BW).Nodup)
    (adm : ∀ t ∈ T, (avail (left L) B t.1 t.2.1).testBit t.2.2.val = true) :
    2 + size (left L) + size B + T.length ≤ 18 := by
  have h := projection_cap (left L) B T hAB hAW hBW adm
  have h2 := normalized_cap_of_rows rows hl hb hn ha
  omega

#print axioms normalized_cap_of_rows
#print axioms normalized_total_cap_of_rows
end OML.ShanR9A0
namespace OML.ShanR9A0
open List
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

def leftOnly (F : List (List (Fin 13))) (A B : List (Fin 13)) : List (List (Fin 13)) :=
  ((F.erase A).erase B).filter (fun e => hit A e && !hit B e)

def centerLinks (F : List (List (Fin 13))) (A B : List (Fin 13)) (x : Fin 13) : List (List (Fin 13)) :=
  (leftOnly F A B).filter (fun e => e.contains x)

private theorem leftOnly_facts {F : List (List (Fin 13))} (nd : F.Nodup) {A B e : List (Fin 13)}
    (he : e ∈ leftOnly F A B) :
    e ∈ F ∧ e≠A ∧ e≠B ∧ (∃ x ∈ A, x∈e) ∧ (∀ x∈B, x∉e) := by
  have he1 := List.mem_filter.mp he
  have heB := ((nd.erase A).mem_erase_iff.mp he1.1)
  have heA := nd.mem_erase_iff.mp heB.2
  have htt : hit A e = true ∧ hit B e = false := by
    have hp : hit A e=true ∧ (!hit B e)=true := by simpa only [Bool.and_eq_true] using he1.2
    refine ⟨hp.1,?_⟩
    cases hb' : hit B e <;> simp_all
  refine ⟨heA.2,heA.1,heB.1,(hit_iff A e).mp htt.1,?_⟩
  intro x hx hy
  have H := (hit_iff B e).mpr ⟨x,hx,hy⟩
  rw [htt.2] at H
  simp at H

private theorem left_links_facts {F : List (List (Fin 13))} {A B e : List (Fin 13)}
    {x : Fin 13} (nd : F.Nodup) (h3 : ∀ t∈F, NTriple t) (lin : Linear F) (ha : A∈F) (hx : x∈A)
    (he : e∈centerLinks F A B x) :
    (e∈F ∧ e≠A ∧ e≠B ∧ x∈e) ∧ ∀ w∈e.erase x, w∉A ∧ w∉B := by
  have H := List.mem_filter.mp he
  have facts := leftOnly_facts nd H.1
  have xE := List.contains_iff_mem.mp H.2
  refine ⟨⟨facts.1,facts.2.1,facts.2.2.1,xE⟩,?_⟩
  intro w hw
  have wp : w∈e := List.mem_of_mem_erase hw
  have hn : w≠x := ((h3 e facts.1).2.mem_erase_iff.mp hw).1
  exact ⟨fun hA => hn (lin e facts.1 A ha facts.2.1 w x wp hA xE hx),fun hB => facts.2.2.2.2 w hB wp⟩
end OML.ShanR9A0
namespace OML.ShanR9A0
open List
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

def outsideLabels (A B : List (Fin 13)) : List (Fin 13) :=
  (List.finRange 13).filter (fun w => !((A++B).contains w))

theorem outsideLabels_card {A B : List (Fin 13)} (ha : NTriple A) (hb : NTriple B)
    (d : Disjoint A B) : (outsideLabels A B).length=7 := by
  let S := A++B
  have nd : S.Nodup := List.nodup_append.mpr ⟨ha.2,hb.2,fun x hx y hy eq => d x hx (eq.symm ▸ hy)⟩
  have len : S.length=6 := by simp [S,ha.1,hb.1]
  have perm : List.Perm ((List.finRange 13).filter (fun x => S.contains x)) S := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) nd).mpr
    intro x
    simp
  have h := len_filter_complement (List.finRange 13) (fun x => S.contains x)
  rw [perm.length_eq,len,List.length_finRange] at h
  change 6 + (outsideLabels A B).length = 13 at h
  omega

private theorem centerLinks_subset {F : List (List (Fin 13))} {A B : List (Fin 13)}
    {x : Fin 13} : centerLinks F A B x ⊆ F :=
  fun {_} ht => List.mem_of_mem_erase (List.mem_of_mem_erase (List.mem_filter.mp (List.mem_filter.mp ht).1).1)

private theorem centerLinks_nodup {F : List (List (Fin 13))} (nd : F.Nodup)
    (A B : List (Fin 13)) (x : Fin 13) : (centerLinks F A B x).Nodup :=
  (((nd.erase A).erase B).filter _).filter _

theorem center_at_most_three {F : List (List (Fin 13))} (nd : F.Nodup)
    (h3 : ∀ t∈F, NTriple t) (lin : Linear F)
    {A B : List (Fin 13)} (ha : A∈F) (hb : B∈F) (dis : Disjoint A B) {x : Fin 13} (hx : x∈A) :
    (centerLinks F A B x).length ≤ 3 := by
  let S := centerLinks F A B x
  let O := outsideLabels A B
  have hh (t : List (Fin 13)) (ht : t∈S) : NTriple t ∧ x∈t :=
    ⟨h3 t (centerLinks_subset ht), List.contains_iff_mem.mp (List.mem_filter.mp ht).2⟩
  have dom (t : List (Fin 13)) (ht : t∈S) : t.erase x ⊆ O := by
    intro w hw
    have hg := (left_links_facts nd h3 lin ha hx ht).2 w hw
    have hn : w∉A++B := fun hm => (List.mem_append.mp hm).elim hg.1 hg.2
    exact List.mem_filter.mpr ⟨List.mem_finRange _,by simp [hn]⟩
  have H := star_degree_bound S x O (centerLinks_nodup nd A B x) hh
    (fun s hs t ht => lin s (centerLinks_subset hs) t (centerLinks_subset ht)) dom
  rw [outsideLabels_card (h3 A ha) (h3 B hb) dis] at H
  change S.length ≤ 3
  omega

private theorem same_center_petals_disjoint {F : List (List (Fin 13))}
    (h3 : ∀ t∈F, NTriple t) (lin : Linear F)
    {A B e f : List (Fin 13)} {x : Fin 13}
    (he : e∈centerLinks F A B x) (hf : f∈centerLinks F A B x) (ne : e≠f) :
    Disjoint (e.erase x) (f.erase x) := by
  intro z hz1 hz2
  have hEf := centerLinks_subset he
  have hFf := centerLinks_subset hf
  have eX : x∈e := List.contains_iff_mem.mp (List.mem_filter.mp he).2
  have fX : x∈f := List.contains_iff_mem.mp (List.mem_filter.mp hf).2
  have hne := ((h3 e hEf).2.mem_erase_iff.mp hz1).1
  exact hne (lin e hEf f hFf ne z x (List.mem_of_mem_erase hz1) (List.mem_of_mem_erase hz2) eX fX)

theorem opposite_center_petals_meet {F : List (List (Fin 13))} (nd : F.Nodup)
    (h3 : ∀ t∈F, NTriple t) (lin : Linear F) (no3 : ¬ HasThreeMatching F)
    {A B e f : List (Fin 13)} {x y : Fin 13} (ha : A∈F) (hb : B∈F)
    (hx : x∈A) (hy : y∈A) (hxy : x≠y)
    (he : e∈centerLinks F A B x) (hf : f∈centerLinks F A B y) :
    ∃ w ∈ e.erase x, w∈f.erase y := by
  classical
  have hE := leftOnly_facts nd (List.mem_filter.mp he).1
  have hF := leftOnly_facts nd (List.mem_filter.mp hf).1
  have hEx : x∈e := List.contains_iff_mem.mp (List.mem_filter.mp he).2
  have hFy : y∈f := List.contains_iff_mem.mp (List.mem_filter.mp hf).2
  have heB : Disjoint e B := fun t te tb => hE.2.2.2.2 t tb te
  have hfB : Disjoint f B := fun t tf tb => hF.2.2.2.2 t tb tf
  have notDis : ¬ Disjoint e f := fun h => no3 ⟨e,hE.1,f,hF.1,B,hb,h,heB,hfB⟩
  have EX : ∃ w∈e, w∈f := by
    apply Classical.byContradiction
    intro z
    exact notDis (fun w he hf => z ⟨w,he,hf⟩)
  obtain ⟨w,hw,hw'⟩ := EX
  have wx : w≠x := by
    intro hh
    subst w
    exact hxy (lin f hF.1 A ha hF.2.1 x y hw' hx hFy hy)
  have wy : w≠y := by
    intro hh
    subst w
    exact hxy (lin e hE.1 A ha hE.2.1 x y hEx hx hw hy)
  exact ⟨w,(h3 e hE.1).2.mem_erase_iff.mpr ⟨wx,hw⟩,
    (h3 f hF.1).2.mem_erase_iff.mpr ⟨wy,hw'⟩⟩

/-- Existing B49 heavy-side step on actual physical lists: a side with four
    or more one-anchor triples has a center with exactly two petals. -/
theorem physical_heavy_center {F : List (List (Fin 13))} (nd : F.Nodup)
    (h3 : ∀ t∈F, NTriple t) (lin : Linear F) (no3 : ¬ HasThreeMatching F)
    {A B : List (Fin 13)} (ha : A∈F) (hb : B∈F) (dis : Disjoint A B)
    (heavy : 4 ≤ (leftOnly F A B).length) :
    ∃ x∈A, (centerLinks F A B x).length = 2 := by
  classical
  let G := leftOnly F A B
  let S := fun x => centerLinks F A B x
  change 4 ≤ G.length at heavy
  have ndG : G.Nodup := (((nd.erase A).erase B).filter _)
  have cs (x : Fin 13) (hx : x∈A) : (S x).length≤3 :=
    center_at_most_three nd h3 lin ha hb dis hx
  have exists2 : ∃ x∈A, 2≤(S x).length := by
    apply Classical.byContradiction
    intro n2
    have hsub : G ⊆ A.flatMap S := by
      intro e he
      obtain ⟨x,hx,he'⟩ := (leftOnly_facts nd he).2.2.2.1
      exact List.mem_flatMap.mpr ⟨x,hx,List.mem_filter.mpr ⟨he,List.contains_iff_mem.mpr he'⟩⟩
    have atMost : ∀ x∈A, (S x).length≤1 := by
      intro x hx
      have H : ¬2≤(S x).length := fun h => n2 ⟨x,hx,h⟩
      omega
    have h1 := subset_length ndG hsub
    have h2 := filter_nd_length_of_bound A S 1 atMost
    rw [(h3 A ha).1] at h2
    omega
  obtain ⟨x,hx,h2⟩ := exists2
  refine ⟨x,hx,?_⟩
  have hcap := cs x hx
  change (S x).length = 2
  by_cases H : (S x).length≤2
  · omega
  have hlen : (S x).length=3 := by omega
  have other : ∃ e∈G, x∉e := by
    apply Classical.byContradiction
    intro k
    have hsub : G ⊆ S x := by
      intro e he
      have he2 : x∈e := Classical.byContradiction (fun hh => k ⟨e,he,hh⟩)
      exact List.mem_filter.mpr ⟨he,List.contains_iff_mem.mpr he2⟩
    have H2 := subset_length ndG hsub
    omega
  obtain ⟨e,he,eNot⟩ := other
  obtain ⟨y,hy,eY⟩ := (leftOnly_facts nd he).2.2.2.1
  have hey : e∈S y := List.mem_filter.mpr ⟨he,List.contains_iff_mem.mpr eY⟩
  have ne : x≠y := fun eq => eNot (eq.symm ▸ eY)
  obtain ⟨a,b,c,hS⟩ : ∃ a b c, S x=[a,b,c] := ⟨_,_,_,List.eq_getElem_of_length_eq_three _ hlen⟩
  have hma : a∈S x := by rw [hS]; simp
  have hmb : b∈S x := by rw [hS]; simp
  have hmc : c∈S x := by rw [hS]; simp
  have ndS := centerLinks_nodup nd A B x
  change (S x).Nodup at ndS
  rw [hS] at ndS
  obtain ⟨hNot,hRest⟩ := List.nodup_cons.mp ndS
  have nab : a≠b := fun eq => hNot (by simp [eq])
  have nac : a≠c := fun eq => hNot (by simp [eq])
  have nbc : b≠c := fun eq => (List.nodup_cons.mp hRest).1 (by simp [eq])
  obtain ⟨u,hu,hu'⟩ := opposite_center_petals_meet nd h3 lin no3 ha hb hx hy ne hma hey
  obtain ⟨v,hv,hv'⟩ := opposite_center_petals_meet nd h3 lin no3 ha hb hx hy ne hmb hey
  obtain ⟨w,hw,hw'⟩ := opposite_center_petals_meet nd h3 lin no3 ha hb hx hy ne hmc hey
  have uv : u≠v := fun eq => same_center_petals_disjoint h3 lin hma hmb nab u hu (eq.symm ▸ hv)
  have uw : u≠w := fun eq => same_center_petals_disjoint h3 lin hma hmc nac u hu (eq.symm ▸ hw)
  have vw : v≠w := fun eq => same_center_petals_disjoint h3 lin hmb hmc nbc v hv (eq.symm ▸ hw)
  have hS1 : [u,v,w] ⊆ e.erase y := by
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl
    · exact hu'
    · exact hv'
    · exact hw'
  have cap := subset_length (xs:=[u,v,w]) (by simp [uv,uw,vw]) hS1
  rw [List.length_erase_of_mem eY,(h3 e (centerLinks_subset hey)).1] at cap
  simp at cap

#print axioms outsideLabels_card
#print axioms center_at_most_three
#print axioms opposite_center_petals_meet
#print axioms physical_heavy_center
end OML.ShanR9A0
namespace OML.ShanR9A0
open List
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

structure AnchorFrame (F : List (List (Fin 13))) (A B : List (Fin 13)) where
  center : Fin 13
  e : List (Fin 13)
  f : List (Fin 13)
  padding : List (Fin 13)
  center_mem : center∈A
  center_complete : centerLinks F A B center = [e,f]
  left_len : (center::A.erase center).length=3
  right_len : B.length=3
  petal_e_len : (e.erase center).length=2
  petal_f_len : (f.erase center).length=2
  pad_len : padding.length=3
  order_nd : ((center::A.erase center)++B++e.erase center++f.erase center++padding).Nodup
  order_len : ((center::A.erase center)++B++e.erase center++f.erase center++padding).length=13
  order_all : ∀ q, q∈(center::A.erase center)++B++e.erase center++f.erase center++padding

def AnchorFrame.order {F A B} (K : AnchorFrame F A B) :=
  (K.center::A.erase K.center)++B++K.e.erase K.center++K.f.erase K.center++K.padding

theorem canonical_anchor_frame {F : List (List (Fin 13))} (nd : F.Nodup)
    (h3 : ∀ t∈F, NTriple t) (lin : Linear F) (hNo : ¬ HasThreeMatching F)
    {A B : List (Fin 13)} (ha : A∈F) (hb : B∈F) (dis : Disjoint A B)
    (heavy : 4≤(leftOnly F A B).length) :
    Nonempty (AnchorFrame F A B) := by
  obtain ⟨x,hx,hlen⟩ := physical_heavy_center nd h3 lin hNo ha hb dis heavy
  obtain ⟨e,f,heq⟩ : ∃ a b, centerLinks F A B x=[a,b] :=
    ⟨_,_,List.eq_getElem_of_length_eq_two _ hlen⟩
  have he : e∈centerLinks F A B x := by simp [heq]
  have hf : f∈centerLinks F A B x := by simp [heq]
  have ne : e≠f := by
    have hn := centerLinks_nodup nd A B x
    rw [heq] at hn
    simpa using hn
  have he1 := left_links_facts nd h3 lin ha hx he
  have hf1 := left_links_facts nd h3 lin ha hx hf
  let A' := x::A.erase x
  let C := e.erase x
  let D := f.erase x
  have pt : List.Perm A A' := List.perm_cons_erase hx
  have nA : A'.Nodup := pt.nodup (h3 A ha).2
  have cA : A'.length=3 := pt.length_eq.symm.trans (h3 A ha).1
  have cC : C.length=2 := by
    unfold C
    rw [List.length_erase_of_mem he1.1.2.2.2,(h3 e he1.1.1).1]
  have cD : D.length=2 := by
    unfold D
    rw [List.length_erase_of_mem hf1.1.2.2.2,(h3 f hf1.1.1).1]
  have hdAB : (A'++B).Nodup := List.nodup_append.mpr ⟨nA,(h3 B hb).2,
    fun a h b k j => dis a (pt.mem_iff.mpr h) (j.symm ▸ k)⟩
  have hdABC : (A'++B++C).Nodup := by
    refine List.nodup_append.mpr ⟨hdAB,(h3 e he1.1.1).2.erase x,?_⟩
    intro a h b k j
    subst b
    obtain ⟨K1,K2⟩ := he1.2 a k
    exact (List.mem_append.mp h).elim (fun q=>K1 (pt.mem_iff.mpr q)) K2
  have hdABCD : (A'++B++C++D).Nodup := by
    refine List.nodup_append.mpr ⟨hdABC,(h3 f hf1.1.1).2.erase x,?_⟩
    intro a h b k j
    subst b
    obtain ⟨K1,K2⟩ := hf1.2 a k
    exact (List.mem_append.mp h).elim (fun z =>
      (List.mem_append.mp z).elim (fun q => K1 (pt.mem_iff.mpr q)) K2)
      (fun v => same_center_petals_disjoint h3 lin he hf ne a v k)
  obtain ⟨R,hR,ndAll,hl,all⟩ := ordered_anchor_frame A' B C D cA (h3 B hb).1 cC cD hdABCD
  exact ⟨⟨x,e,f,R,hx,heq,cA,(h3 B hb).1,cC,cD,hR,ndAll,hl,all⟩⟩

/-- Every other left-center link uses only the four canonical petal labels. -/
theorem other_A_links_in_four {F : List (List (Fin 13))} (nd : F.Nodup)
    (h3 : ∀ t∈F, NTriple t) (lin : Linear F) (hNo : ¬ HasThreeMatching F)
    {A B : List (Fin 13)} (ha : A∈F) (hb : B∈F) (K : AnchorFrame F A B)
    {y : Fin 13} (hy : y∈A) (neq : y≠K.center)
    {g : List (Fin 13)} (hg : g∈centerLinks F A B y) :
    g.erase y ⊆ K.e.erase K.center ++ K.f.erase K.center := by
  classical
  have he : K.e∈centerLinks F A B K.center := by simp [K.center_complete]
  have hf : K.f∈centerLinks F A B K.center := by simp [K.center_complete]
  have ne : K.e≠K.f := by
    have hn := centerLinks_nodup nd A B K.center
    rw [K.center_complete] at hn
    simpa using hn
  obtain ⟨w,hw,hw1⟩ := opposite_center_petals_meet nd h3 lin hNo ha hb hy K.center_mem neq hg he
  obtain ⟨z,hz,hz1⟩ := opposite_center_petals_meet nd h3 lin hNo ha hb hy K.center_mem neq hg hf
  have wz : w≠z := fun eq => same_center_petals_disjoint h3 lin he hf ne w hw1 (eq.symm ▸ hz1)
  have gy : y∈g := List.contains_iff_mem.mp (List.mem_filter.mp hg).2
  have len : (g.erase y).length = 2 := by rw [List.length_erase_of_mem gy,(h3 g (centerLinks_subset hg)).1]
  intro q hq
  by_cases hqw : q=w
  · exact List.mem_append.mpr (.inl (hqw.symm ▸ hw1))
  by_cases hqz : q=z
  · exact List.mem_append.mpr (.inr (hqz.symm ▸ hz1))
  have n : ([q,w,z] : List (Fin 13)).Nodup := by simp [hqw,hqz,wz]
  have hsub : [q,w,z] ⊆ g.erase y := by
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl
    · exact hq
    · exact hw
    · exact hz
  have H := subset_length n hsub
  rw [len] at H
  simp at H

#print axioms canonical_anchor_frame
#print axioms other_A_links_in_four
end OML.ShanR9A0
namespace OML.ShanR9A0
open List
set_option maxRecDepth 20000
set_option maxHeartbeats 2300000

def AnchorFrame.outletList {F A B} (K : AnchorFrame F A B) :=
  K.e.erase K.center ++ K.f.erase K.center ++ K.padding

theorem AnchorFrame.outlet_len {F A B} (K : AnchorFrame F A B) : K.outletList.length=7 := by
  simp [AnchorFrame.outletList,K.petal_e_len,K.petal_f_len,K.pad_len]

theorem AnchorFrame.outlet_nodup {F A B} (K : AnchorFrame F A B) : K.outletList.Nodup := by
  have he : K.order = ((K.center::A.erase K.center)++B) ++ K.outletList := by
    simp [AnchorFrame.order,AnchorFrame.outletList,List.append_assoc]
  have hnd : K.order.Nodup := K.order_nd
  rw [he] at hnd
  exact (List.nodup_append.mp hnd).2.1

def AnchorFrame.outletAt {F A B} (K : AnchorFrame F A B) (i : Fin 7) :=
  K.outletList[i.val]'(K.outlet_len.symm ▸ i.isLt)

def AnchorFrame.leftAt {F A B} (K : AnchorFrame F A B) (i : Fin 3) :=
  (K.center::A.erase K.center)[i.val]'(K.left_len.symm ▸ i.isLt)

def AnchorFrame.rightAt {F A B} (K : AnchorFrame F A B) (i : Fin 3) :=
  B[i.val]'(K.right_len.symm ▸ i.isLt)

theorem AnchorFrame.outlet_inj {F A B} (K : AnchorFrame F A B) :
    ∀ i j, K.outletAt i = K.outletAt j → i=j := by
  intro i j h
  exact Fin.ext (K.outlet_nodup.eq_of_getElem_eq (K.outlet_len.symm ▸ i.isLt)
    (K.outlet_len.symm ▸ j.isLt) h)

theorem AnchorFrame.left_inj {F A B} (K : AnchorFrame F A B) (ndA : A.Nodup) :
    ∀ i j, K.leftAt i = K.leftAt j → i=j := by
  intro i j h
  have nd := (List.perm_cons_erase K.center_mem).nodup ndA
  exact Fin.ext (nd.eq_of_getElem_eq (K.left_len.symm ▸ i.isLt) (K.left_len.symm ▸ j.isLt) h)

theorem AnchorFrame.right_inj {F A B} (K : AnchorFrame F A B) (ndB : B.Nodup) :
    ∀ i j, K.rightAt i = K.rightAt j → i=j := by
  intro i j h
  exact Fin.ext (ndB.eq_of_getElem_eq (K.right_len.symm ▸ i.isLt) (K.right_len.symm ▸ j.isLt) h)

theorem AnchorFrame.left_iff {F A B} (K : AnchorFrame F A B) (x : Fin 13) :
    x∈A ↔ ∃ i : Fin 3, K.leftAt i=x := by
  have pe := List.perm_cons_erase K.center_mem
  constructor
  · intro hx
    obtain ⟨i,hj,h⟩ := List.mem_iff_getElem.mp (pe.mem_iff.mp hx)
    exact ⟨⟨i,K.left_len ▸ hj⟩,h⟩
  · rintro ⟨i,h⟩
    apply pe.mem_iff.mpr
    exact List.mem_iff_getElem.mpr ⟨i.val,K.left_len.symm ▸ i.isLt,h⟩

theorem AnchorFrame.right_iff {F A B} (K : AnchorFrame F A B) (x : Fin 13) :
    x∈B ↔ ∃ i : Fin 3, K.rightAt i=x := by
  constructor
  · intro hx
    obtain ⟨i,hj,h⟩ := List.mem_iff_getElem.mp hx
    exact ⟨⟨i,K.right_len ▸ hj⟩,h⟩
  · rintro ⟨i,h⟩
    exact List.mem_iff_getElem.mpr ⟨i.val,K.right_len.symm ▸ i.isLt,h⟩

theorem AnchorFrame.outlet_iff {F A B} (K : AnchorFrame F A B) (x : Fin 13) :
    x∈K.outletList ↔ ∃ i : Fin 7, K.outletAt i=x := by
  constructor
  · intro hx
    obtain ⟨i,hj,h⟩ := List.mem_iff_getElem.mp hx
    exact ⟨⟨i,K.outlet_len ▸ hj⟩,h⟩
  · rintro ⟨i,h⟩
    exact List.mem_iff_getElem.mpr ⟨i.val,K.outlet_len.symm ▸ i.isLt,h⟩

theorem AnchorFrame.mem_outlet_iff {F A B} (K : AnchorFrame F A B) (x : Fin 13) :
    x∈K.outletList ↔ x∉A ∧ x∉B := by
  let AB := (K.center::A.erase K.center)++B
  have hOrd : K.order = AB ++ K.outletList := by
    simp [AB,AnchorFrame.order,AnchorFrame.outletList,List.append_assoc]
  have nd : K.order.Nodup := K.order_nd
  rw [hOrd] at nd
  have memAB : x∈AB ↔ x∈A ∨ x∈B := by
    rw [List.mem_append,←(List.perm_cons_erase K.center_mem).mem_iff]
  have mAll : x∈AB++K.outletList := by rw [←hOrd]; exact K.order_all _
  constructor
  · intro hx
    have hno : x∉AB := fun h => (List.nodup_append.mp nd).2.2 x h x hx rfl
    exact ⟨fun p => hno (memAB.mpr <| .inl p),fun p => hno (memAB.mpr <| .inr p)⟩
  · intro hx
    exact (List.mem_append.mp mAll).resolve_left (fun q=>(memAB.mp q).elim hx.1 hx.2)

theorem AnchorFrame.first_two_petals {F A B} (K : AnchorFrame F A B) :
    K.e.erase K.center = [K.outletAt 0,K.outletAt 1] ∧
    K.f.erase K.center = [K.outletAt 2,K.outletAt 3] := by
  obtain ⟨a,b,he⟩ : ∃ a b, K.e.erase K.center=[a,b] :=
    ⟨_,_,List.eq_getElem_of_length_eq_two _ K.petal_e_len⟩
  obtain ⟨c,d,hf⟩ : ∃ c d, K.f.erase K.center=[c,d] :=
    ⟨_,_,List.eq_getElem_of_length_eq_two _ K.petal_f_len⟩
  have g (i : Fin 7) :
      K.outletAt i = ([a,b,c,d]++K.padding)[i.val]'(by simp [K.pad_len]) := by
    unfold AnchorFrame.outletAt AnchorFrame.outletList
    simp [he,hf]
  rw [g 0,g 1,g 2,g 3,he,hf]
  exact ⟨rfl,rfl⟩

theorem outlet_pair_codec {F A B} (K : AnchorFrame F A B) {L : List (Fin 13)}
    (len : L.length=2) (nd : L.Nodup) (sub : L ⊆ K.outletList) :
    ∃ a b : Fin 7, a≠b ∧ pairMask a b∈allPairs ∧
      ∀ i : Fin 7, (pairMask a b).testBit i.val = true ↔ K.outletAt i∈L := by
  obtain ⟨u,v,rfl⟩ : ∃ u v, L=[u,v] := ⟨_,_,List.eq_getElem_of_length_eq_two L len⟩
  obtain ⟨a,ha⟩ := (K.outlet_iff u).mp (sub (by simp))
  obtain ⟨b,hb⟩ := (K.outlet_iff v).mp (sub (by simp))
  have uv : u≠v := by simpa using nd
  have ab : a≠b := by intro e; subst b; exact uv (ha.symm.trans hb)
  refine ⟨a,b,ab,pairMask_mem_allPairs a b ab,?_⟩
  intro i
  rw [pairMask_bit]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (rfl|rfl)
    · exact .inl ha
    · exact .inr hb
  · rintro (e|e)
    · exact .inl (K.outlet_inj i a (e.trans ha.symm))
    · exact .inr (K.outlet_inj i b (e.trans hb.symm))

#print axioms AnchorFrame.mem_outlet_iff
#print axioms AnchorFrame.first_two_petals
#print axioms outlet_pair_codec
end OML.ShanR9A0
namespace OML.ShanR9A0
open List
set_option maxRecDepth 25000
set_option maxHeartbeats 3800000

def LinkedMask (out : Fin 7 → Fin 13) (p : Nat) (e : List (Fin 13)) : Prop :=
  ∀ i, p.testBit i.val = true ↔ out i ∈ e

structure EncodedStar (S : List (List (Fin 13))) (out : Fin 7 → Fin 13) where
  masks : Star
  catalogued : masks∈stars
  exact_count : masks.length=S.length
  sound : ∀ p∈masks, ∃ e∈S, LinkedMask out p e
  complete : ∀ e∈S, ∃ p∈masks, LinkedMask out p e

private theorem allPairs_small {p : Nat} (hp : p∈allPairs) : p<128 := by
  have check : allPairs.all (fun i => Nat.blt i 128) = true := by decide
  exact Nat.blt_eq.mp (List.all_eq_true.mp check p hp)

private theorem highBit_clear {p i : Nat} (hp : p<128) (hi : 7≤i) : p.testBit i = false := by
  have hA : p < 2^7 := hp
  have hB : 2^7 ≤ 2^i := Nat.pow_le_pow_right (by decide) hi
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hA hB)

theorem pair_mask_eq_of_bits {p q : Nat} (hp : p<128) (hq : q<128)
    (h : ∀ i : Fin 7, p.testBit i.val = true ↔ q.testBit i.val = true) : p=q := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i<7
  · have hh := h ⟨i,hi⟩
    cases a : p.testBit i <;> cases b : q.testBit i <;> simp_all
  · rw [highBit_clear hp (by omega),highBit_clear hq (by omega)]

private theorem encode_outlet_edge {F A B} (K : AnchorFrame F A B) {x : Fin 13}
    {e : List (Fin 13)} (h3 : NTriple e) (ex : x∈e)
    (se : e.erase x ⊆ K.outletList) (xOut : x∉K.outletList) :
    ∃ p ∈ allPairs, LinkedMask K.outletAt p e := by
  have len : (e.erase x).length=2 := by rw [List.length_erase_of_mem ex,h3.1]
  obtain ⟨a,b,_,hm,hq⟩ := outlet_pair_codec K len (h3.2.erase x) se
  refine ⟨pairMask a b,hm,?_⟩
  intro i
  have hW := (K.outlet_iff (K.outletAt i)).mpr ⟨i,rfl⟩
  have hn : K.outletAt i≠x := fun eq => xOut (eq ▸ hW)
  rw [hq i,h3.2.mem_erase_iff]
  simp [hn]

/-- Encode a whole selected center's physical one-anchor edges as a certified
    catalogue star, retaining both directions of the incidence relation. -/
theorem encode_physical_star {F A B} (K : AnchorFrame F A B) (S : List (List (Fin 13)))
    (nd : S.Nodup) (hF : S ⊆ F) (h3 : ∀ e∈F, NTriple e) (lin : Linear F)
    (x : Fin 13) (xOut : x∉K.outletList) (len : S.length≤3)
    (hx : ∀ e∈S, x∈e ∧ e.erase x ⊆ K.outletList) :
    Nonempty (EncodedStar S K.outletAt) := by
  classical
  have enc (e : {e // e∈S}) : ∃ p ∈ allPairs, LinkedMask K.outletAt p e.val :=
    encode_outlet_edge K (h3 e.val (hF e.property)) (hx e.val e.property).1
      (hx e.val e.property).2 xOut
  let pick := fun e => Classical.choose (enc e)
  have spec (e : {e // e∈S}) : pick e∈allPairs ∧ LinkedMask K.outletAt (pick e) e.val :=
    Classical.choose_spec (enc e)
  let L := S.attach.map pick
  have lev : L.length=S.length := by simp [L]
  have inj (e f : {e // e∈S}) (h : pick e = pick f) : e=f := by
    apply Subtype.ext
    apply Classical.byContradiction
    intro ne
    have hl : (e.val.erase x).length=2 := by
      rw [List.length_erase_of_mem (hx e.val e.property).1,(h3 e.val (hF e.property)).1]
    have nn : e.val.erase x ≠ [] := by
      intro q; rw [q] at hl; simp at hl
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ nn
    obtain ⟨i,hi⟩ := (K.outlet_iff v).mp ((hx e.val e.property).2 hv)
    have he := List.mem_of_mem_erase hv
    have hf : v∈f.val := by
      have hb := (spec e).2 i
      have hbit := hb.mpr (hi.symm ▸ he)
      rw [h] at hbit
      exact hi ▸ ((spec f).2 i).mp hbit
    have e' := lin e.val (hF e.property) f.val (hF f.property) ne v x he hf
      (hx e.val e.property).1 (hx f.val f.property).1
    exact ((h3 e.val (hF e.property)).2.mem_erase_iff.mp hv).1 e'
  have ndA : S.attach.Nodup := by
    have hh : (S.attach.map Subtype.val).Nodup := by rwa [List.attach_map_subtype_val]
    exact (List.pairwise_map.mp hh).imp (fun q e => q (congrArg Subtype.val e))
  have ndL : L.Nodup := nodup_map_of_injOn S.attach pick ndA (fun a _ b _ e => inj a b e)
  have subL : L ⊆ allPairs := by
    intro p hp
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hp
    exact (spec e).1
  have rel : ∀ p∈L, ∀ q∈L, p≠q → p&&&q=0 := by
    intro p hp q hq ne
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp hq
    have neEF : e.val≠f.val := fun e' => ne (congrArg pick (Subtype.ext e'))
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j<7
    · let i : Fin 7 := ⟨j,hj⟩
      rw [Nat.testBit_and]
      change ((pick e).testBit i.val && (pick f).testBit i.val) = _
      by_cases hpe : (pick e).testBit i.val=true
      · by_cases hpf : (pick f).testBit i.val=true
        · exfalso
          have e' := lin e.val (hF e.property) f.val (hF f.property) neEF
            (K.outletAt i) x (((spec e).2 i).mp hpe) (((spec f).2 i).mp hpf)
            (hx e.val e.property).1 (hx f.val f.property).1
          exact xOut (e' ▸ (K.outlet_iff _).mpr ⟨i,rfl⟩)
        · have h : (pick f).testBit i.val=false := by simpa using hpf
          simp [h]
      · have h : (pick e).testBit i.val=false := by simpa using hpe
        simp [h]
    · rw [Nat.testBit_and,highBit_clear (allPairs_small (spec e).1) (by omega)]
      simp
  obtain ⟨T,hT,hperm⟩ := stars_complete L ndL (by omega) subL rel
  refine ⟨⟨T,hT,hperm.length_eq.symm.trans lev,?_,?_⟩⟩
  · intro p hp
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp (hperm.mem_iff.mpr hp)
    exact ⟨e.val,e.property,(spec e).2⟩
  · intro e he
    let v : {v // v∈S} := ⟨e,he⟩
    exact ⟨pick v,hperm.mem_iff.mp (List.mem_map.mpr ⟨v,List.mem_attach S v,rfl⟩),(spec v).2⟩

#print axioms encode_physical_star
end OML.ShanR9A0
namespace OML.ShanR9A0
open List
set_option maxHeartbeats 4500000
set_option maxRecDepth 25000

theorem encode_left_center {F A B} (K : AnchorFrame F A B) (nd : F.Nodup)
    (h3 : ∀ e∈F,NTriple e) (lin : Linear F) (ha : A∈F) (hb : B∈F) (d : Disjoint A B)
    {x : Fin 13} (hx : x∈A) : Nonempty (EncodedStar (centerLinks F A B x) K.outletAt) := by
  have hn : x∉K.outletList := fun h => ((K.mem_outlet_iff x).mp h).1 hx
  apply encode_physical_star K _ (centerLinks_nodup nd A B x) centerLinks_subset h3 lin x hn
    (center_at_most_three nd h3 lin ha hb d hx)
  intro e he
  have h := left_links_facts nd h3 lin ha hx he
  exact ⟨h.1.2.2.2,fun {_} w => (K.mem_outlet_iff _).mpr (h.2 _ w)⟩

theorem encode_right_center {F A B} (K : AnchorFrame F A B) (nd : F.Nodup)
    (h3 : ∀ e∈F,NTriple e) (lin : Linear F) (ha : A∈F) (hb : B∈F) (d : Disjoint A B)
    {x : Fin 13} (hx : x∈B) : Nonempty (EncodedStar (centerLinks F B A x) K.outletAt) := by
  have hn : x∉K.outletList := fun h => ((K.mem_outlet_iff x).mp h).2 hx
  have d' : Disjoint B A := fun x a b => d x b a
  apply encode_physical_star K _ (centerLinks_nodup nd B A x) centerLinks_subset h3 lin x hn
    (center_at_most_three nd h3 lin hb ha d' hx)
  intro e he
  have h := left_links_facts nd h3 lin hb hx he
  exact ⟨h.1.2.2.2,fun {_} w => (K.mem_outlet_iff _).mpr ⟨(h.2 _ w).2,(h.2 _ w).1⟩⟩

private theorem two_common_outsiders_force_same {F A B} (K : AnchorFrame F A B)
    (h3 : ∀ e∈F,NTriple e) (lin : Linear F)
    {e f : List (Fin 13)} (he : e∈F) (hf : f∈F)
    {x : Fin 13} (hx : x∈e) (sub : e.erase x ⊆ K.outletList)
    {p : Nat} (pe : LinkedMask K.outletAt p e) (pf : LinkedMask K.outletAt p f) : e=f := by
  classical
  apply Classical.byContradiction
  intro ne
  have len : (e.erase x).length=2 := by rw [List.length_erase_of_mem hx,(h3 e he).1]
  obtain ⟨u,v,h⟩ : ∃ u v, e.erase x=[u,v] := ⟨_,_,List.eq_getElem_of_length_eq_two _ len⟩
  have ND := (h3 e he).2.erase x
  rw [h] at ND
  have uv : u≠v := by simpa using ND
  have hu : u∈e.erase x := by rw [h]; simp
  have hv : v∈e.erase x := by rw [h]; simp
  obtain ⟨i,hi⟩ := (K.outlet_iff u).mp (sub hu)
  obtain ⟨j,hj⟩ := (K.outlet_iff v).mp (sub hv)
  have eu := List.mem_of_mem_erase hu
  have ev := List.mem_of_mem_erase hv
  have b₁ := (pe i).mpr (hi.symm ▸ eu)
  have b₂ := (pe j).mpr (hj.symm ▸ ev)
  exact uv (lin e he f hf ne u v eu (hi ▸ (pf i).mp b₁) ev (hj ▸ (pf j).mp b₂))

theorem same_side_encoded_cross {F A B} (K : AnchorFrame F A B) (nd : F.Nodup)
    (h3 : ∀ e∈F,NTriple e) (lin : Linear F) (no3 : ¬ HasThreeMatching F)
    {U V : List (Fin 13)} (hU : U∈F) (hV : V∈F)
    {x y : Fin 13} (hx : x∈U) (hy : y∈U) (hne : x≠y)
    (EA : EncodedStar (centerLinks F U V x) K.outletAt)
    (EB : EncodedStar (centerLinks F U V y) K.outletAt)
    (outside : ∀ z, z∉U → z∉V → z∈K.outletList) :
    cross EA.masks EB.masks = true := by
  apply List.all_eq_true.mpr
  intro p hp
  apply List.all_eq_true.mpr
  intro q hq
  obtain ⟨e,he,pe⟩ := EA.sound p hp
  obtain ⟨f,hf,pf⟩ := EB.sound q hq
  have ea := left_links_facts nd h3 lin hU hx he
  have fb := left_links_facts nd h3 lin hU hy hf
  have ne : e≠f := by
    intro eq
    subst f
    exact hne (lin e ea.1.1 U hU ea.1.2.1 x y ea.1.2.2.2 hx fb.1.2.2.2 hy)
  have pq : p≠q := by
    intro eq
    subst q
    exact ne (two_common_outsiders_force_same K h3 lin ea.1.1 fb.1.1 ea.1.2.2.2
      (fun {_} hw => outside _ (ea.2 _ hw).1 (ea.2 _ hw).2) pe pf)
  obtain ⟨w,wE,wF⟩ := opposite_center_petals_meet nd h3 lin no3 hU hV hx hy hne he hf
  obtain ⟨i,hi⟩ := (K.outlet_iff w).mp (outside w (ea.2 w wE).1 (ea.2 w wE).2)
  have b₁ := (pe i).mpr (hi.symm ▸ List.mem_of_mem_erase wE)
  have b₂ := (pf i).mpr (hi.symm ▸ List.mem_of_mem_erase wF)
  have band : p&&&q≠0 := by
    intro z
    have hz := congrArg (fun q : Nat => q.testBit i.val) z
    rw [Nat.testBit_and,b₁,b₂] at hz
    simp at hz
  simp [pairCross,pq,band]

theorem opposite_side_encoded_avoid {F A B} (K : AnchorFrame F A B) (nd : F.Nodup)
    (h3 : ∀ e∈F,NTriple e) (lin : Linear F) (ha : A∈F)
    {x y : Fin 13} (hx : x∈A)
    (EA : EncodedStar (centerLinks F A B x) K.outletAt)
    (EB : EncodedStar (centerLinks F B A y) K.outletAt) :
    ∀ p∈EA.masks, ∀ q∈EB.masks, p≠q := by
  intro p hp q hq eq
  obtain ⟨e,he,pe⟩ := EA.sound p hp
  obtain ⟨f,hf,pf⟩ := EB.sound q hq
  subst q
  have ea := left_links_facts nd h3 lin ha hx he
  have fb := leftOnly_facts nd (List.mem_filter.mp hf).1
  have ne : e≠f := by
    intro eq
    subst f
    obtain ⟨z,hz,hze⟩ := fb.2.2.2.1
    exact (leftOnly_facts nd (List.mem_filter.mp he).1).2.2.2.2 z hz hze
  exact ne (two_common_outsiders_force_same K h3 lin ea.1.1 fb.1 ea.1.2.2.2
    (fun {_} hw => (K.mem_outlet_iff _).mpr (ea.2 _ hw)) pe pf)

theorem first_left_star {F A B} (K : AnchorFrame F A B) (_nd : F.Nodup) (h3 : ∀ e∈F,NTriple e) :
    ∃ E : EncodedStar (centerLinks F A B K.center) K.outletAt, E.masks=firstStar := by
  have he : K.e∈centerLinks F A B K.center := by simp [K.center_complete]
  have hf : K.f∈centerLinks F A B K.center := by simp [K.center_complete]
  have notCenter (i : Fin 7) : K.outletAt i≠K.center := by
    intro eq
    exact ((K.mem_outlet_iff _).mp ((K.outlet_iff _).mpr ⟨i,rfl⟩)).1 (eq.symm ▸ K.center_mem)
  have outEq (i j : Fin 7) : K.outletAt i = K.outletAt j ↔ i=j :=
    ⟨K.outlet_inj i j, fun e => congrArg K.outletAt e⟩
  have L : LinkedMask K.outletAt 3 K.e := by
    intro i
    have b : pairMask 0 1 = 3 := by decide
    rw [←b,pairMask_bit]
    have p := (h3 K.e (centerLinks_subset he)).2.mem_erase_iff (a:=K.outletAt i) (b:=K.center)
    rw [K.first_two_petals.1] at p
    have hp : K.outletAt i∈K.e ↔ K.outletAt i∈[K.outletAt 0,K.outletAt 1] := by
      rw [p]
      simp [notCenter i]
    rw [hp]
    simp [outEq]
  have R : LinkedMask K.outletAt 12 K.f := by
    intro i
    have b : pairMask 2 3 = 12 := by decide
    rw [←b,pairMask_bit]
    have p := (h3 K.f (centerLinks_subset hf)).2.mem_erase_iff (a:=K.outletAt i) (b:=K.center)
    rw [K.first_two_petals.2] at p
    have hp : K.outletAt i∈K.f ↔ K.outletAt i∈[K.outletAt 2,K.outletAt 3] := by
      rw [p]
      simp [notCenter i]
    rw [hp]
    simp [outEq]
  let E : EncodedStar (centerLinks F A B K.center) K.outletAt :=
    ⟨firstStar,by decide,by simp [firstStar,K.center_complete],
      fun p hp => by
        simp [firstStar] at hp
        rcases hp with rfl|rfl
        · exact ⟨K.e,he,L⟩
        · exact ⟨K.f,hf,R⟩,
      fun e he' => by
        rw [K.center_complete] at he'
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he'
        rcases he' with rfl|rfl
        · exact ⟨3,by decide,L⟩
        · exact ⟨12,by decide,R⟩⟩
  exact ⟨E,rfl⟩

#print axioms encode_left_center
#print axioms encode_right_center
#print axioms same_side_encoded_cross
#print axioms opposite_side_encoded_avoid
#print axioms first_left_star
end OML.ShanR9A0
namespace OML.ShanR9A0
open List

/-- Decode the all-mixed triples (one label in each anchor and one
    outside label). This does not claim any slot guard or dominance. -/
theorem mixed_decoder
    (F : List (List (Fin 13))) (hF : F.Nodup)
    (h3 : ∀ e∈F,NTriple e) (lin : Linear F)
    (A B : List (Fin 13)) (hA : A∈F) (hB : B∈F) (hAB : Disjoint A B)
    (a b : Fin 3 → Fin 13) (w : Fin 7 → Fin 13)
    (a_surj : ∀ x, x∈A ↔ ∃ i, a i=x)
    (b_surj : ∀ x, x∈B ↔ ∃ j, b j=x)
    (w_surj : ∀ x, x∉A ∧ x∉B ↔ ∃ k, w k=x) :
    let mixed := ((F.erase A).erase B).filter (fun e=>hit A e && hit B e)
    ∃ T : List Mixed, T.length=mixed.length ∧
      (T.map AB).Nodup ∧ (T.map AW).Nodup ∧ (T.map BW).Nodup ∧
      (∀ t∈T, ∃ e∈mixed, ∀ x, x∈e ↔ x=a t.1 ∨ x=b t.2.1 ∨ x=w t.2.2) := by
  classical
  let mixed := ((F.erase A).erase B).filter (fun e=>hit A e && hit B e)
  have hM (e : List (Fin 13)) (he : e∈mixed) : e∈F ∧ e≠A ∧ e≠B ∧
      (∃ x∈e,x∈A) ∧ (∃ y∈e,y∈B) := by
    obtain ⟨hErase,hHits⟩ := List.mem_filter.mp he
    obtain ⟨hEB,hErase⟩ := (hF.erase A).mem_erase_iff.mp hErase
    obtain ⟨hEA,hmem⟩ := hF.mem_erase_iff.mp hErase
    obtain ⟨ha,hb⟩ := (Bool.and_eq_true _ _).mp hHits
    have hHit {P : List (Fin 13)} (hp : hit P e=true) : ∃ x∈e,x∈P := by
      obtain ⟨x,hxe,hxP⟩ := List.any_eq_true.mp hp
      exact ⟨x,hxe,by simpa using hxP⟩
    exact ⟨hmem,hEA,hEB,hHit ha,hHit hb⟩
  have aa (i : Fin 3) : a i∈A := (a_surj _).mpr ⟨i,rfl⟩
  have bb (j : Fin 3) : b j∈B := (b_surj _).mpr ⟨j,rfl⟩
  have ww (k : Fin 7) : w k∉A ∧ w k∉B := (w_surj _).mpr ⟨k,rfl⟩
  have hnAB (i j : Fin 3) : a i≠b j := fun hh=>hAB _ (aa i) (hh ▸ bb j)
  have hnAW (i : Fin 3) (k : Fin 7) : a i≠w k := fun hh=>(ww k).1 (hh ▸ aa i)
  have hnBW (j : Fin 3) (k : Fin 7) : b j≠w k := fun hh=>(ww k).2 (hh ▸ bb j)
  have chooseMixed (e : List (Fin 13)) (he : e∈mixed) :
      ∃ t : Mixed, ∀ x, x∈e ↔ x=a t.1 ∨ x=b t.2.1 ∨ x=w t.2.2 := by
    obtain ⟨hEF,hEA,hEB,⟨x,hxe,hxa⟩,⟨y,hye,hyb⟩⟩ := hM e he
    have hlen := (h3 e hEF).1
    have hND := (h3 e hEF).2
    obtain ⟨i,rfl⟩ := (a_surj x).mp hxa
    obtain ⟨j,rfl⟩ := (b_surj y).mp hyb
    have hOther : ∃ z∈e,z≠a i ∧ z≠b j := by
      by_cases h : ∃ z∈e,z≠a i ∧ z≠b j
      · exact h
      exfalso
      have hSub : e ⊆ [a i,b j] := by
        intro z hz
        by_cases hx : z=a i
        · simp [hx]
        by_cases hy : z=b j
        · simp [hy]
        exact False.elim (h ⟨z,hz,hx,hy⟩)
      have hL := hND.length_le_of_subset hSub
      simp only [List.length_cons,List.length_nil] at hL
      omega
    obtain ⟨z,hze,hza,hzb⟩ := hOther
    have hnoA : z∉A := fun hzA=>hza (lin e hEF A hA hEA z (a i) hze hzA hxe hxa)
    have hnoB : z∉B := fun hzB=>hzb (lin e hEF B hB hEB z (b j) hze hzB hye hyb)
    obtain ⟨k,rfl⟩ := (w_surj z).mp ⟨hnoA,hnoB⟩
    refine ⟨(i,j,k),fun u=>⟨?_,?_⟩⟩
    · intro hu
      change u=a i ∨ u=b j ∨ u=w k
      by_cases hai : u=a i
      · exact Or.inl hai
      by_cases hbj : u=b j
      · exact Or.inr (Or.inl hbj)
      by_cases hwk : u=w k
      · exact Or.inr (Or.inr hwk)
      exfalso
      have hn₄ : ([u,a i,b j,w k] : List (Fin 13)).Nodup := by
        simp [hai,hbj,hwk,hnAB,hnAW,hnBW]
      have hAll : ([u,a i,b j,w k] : List (Fin 13)) ⊆ e := by
        intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl|rfl|rfl|rfl <;> assumption
      have hL := hn₄.length_le_of_subset hAll
      simp only [List.length_cons,List.length_nil] at hL
      omega
    · change (u=a i ∨ u=b j ∨ u=w k) → u∈e
      rintro (rfl|rfl|rfl) <;> assumption
  let select (e : List (Fin 13)) : Mixed :=
    if he : e∈mixed then Classical.choose (chooseMixed e he) else (0,0,0)
  have hh (e : List (Fin 13)) (he : e∈mixed) : ∀ x,
      x∈e ↔ x=a (select e).1 ∨ x=b (select e).2.1 ∨ x=w (select e).2.2 := by
    simpa only [select,dite_eq_left he] using Classical.choose_spec (chooseMixed e he)
  have hMN : mixed.Nodup := List.filter_sublist.nodup ((hF.erase A).erase B)
  have nodupProjection (X Y : Type) (p : Mixed → X × Y) (first : X → Fin 13) (second : Y → Fin 13)
      (hFirst : ∀ e∈mixed, first (p (select e)).1∈e)
      (hSecond : ∀ e∈mixed, second (p (select e)).2∈e)
      (hDifferent : ∀ e∈mixed, first (p (select e)).1≠second (p (select e)).2) :
      ((mixed.map select).map p).Nodup := by
    rw [List.map_map,List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp_of_mem (p:=List.nodup_iff_pairwise_ne.mp hMN)
    intro e f he hf hn hp
    change p (select e)=p (select f) at hp
    have hEE := (hM e he).1
    have hFF := (hM f hf).1
    have hFirst' : first (p (select e)).1∈f := by rw [hp]; exact hFirst f hf
    have hSecond' : second (p (select e)).2∈f := by rw [hp]; exact hSecond f hf
    exact hDifferent e he (lin e hEE f hFF hn _ _ (hFirst e he) hFirst' (hSecond e he) hSecond')
  have hFirst (e : List (Fin 13)) (he : e∈mixed) : a (select e).1∈e :=
    (hh e he _).mpr (Or.inl rfl)
  have hSecond (e : List (Fin 13)) (he : e∈mixed) : b (select e).2.1∈e :=
    (hh e he _).mpr (Or.inr (Or.inl rfl))
  have hThird (e : List (Fin 13)) (he : e∈mixed) : w (select e).2.2∈e :=
    (hh e he _).mpr (Or.inr (Or.inr rfl))
  refine ⟨mixed.map select,List.length_map _,?_,?_,?_,?_⟩
  · exact nodupProjection _ _ AB a b hFirst hSecond (fun e _=>hnAB (select e).1 (select e).2.1)
  · exact nodupProjection _ _ AW a w hFirst hThird (fun e _=>hnAW (select e).1 (select e).2.2)
  · exact nodupProjection _ _ BW b w hSecond hThird (fun e _=>hnBW (select e).2.1 (select e).2.2)
  · intro t ht
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ht
    exact ⟨e,he,hh e he⟩

#print axioms mixed_decoder

end OML.ShanR9A0
namespace OML.ShanR9A0
open List
set_option maxHeartbeats 4500000
set_option maxRecDepth 25000

private theorem fin3_cases (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by
  have h := i.isLt
  by_cases e : i.val=0
  · exact .inl (Fin.ext e)
  by_cases e' : i.val=1
  · exact .inr (.inl (Fin.ext e'))
  exact .inr (.inr (Fin.ext (by omega)))

private theorem flatMap_disjoint_nodup {α β : Type} (L : List α) (f : α→List β)
    (n : L.Nodup) (nd : ∀ a∈L,(f a).Nodup)
    (dis : ∀ a∈L,∀ b∈L,a≠b→∀ x∈f a,x∉f b) :
    (L.flatMap f).Nodup := by
  induction L with
  | nil => simp
  | cons a as ih =>
    obtain ⟨hna,hn⟩ := List.nodup_cons.mp n
    rw [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨nd a (by simp), ih hn (fun q hq => nd q (by simp [hq]))
      (fun a ha b hb => dis a (by simp [ha]) b (by simp [hb])),?_⟩
    intro x hx y hy he
    subst y
    obtain ⟨b,hb,hxb⟩ := List.mem_flatMap.mp hy
    exact dis a (by simp) b (by simp [hb]) (fun eq=>hna (eq.symm ▸ hb)) x hx hxb

theorem center_count_formula {F : List (List (Fin 13))} (nd : F.Nodup) (lin : Linear F)
    {A B : List (Fin 13)} (ha : A∈F) (a : Fin 3 → Fin 13)
    (ainj : ∀ i j, a i=a j → i=j) (av : ∀ x, x∈A ↔ ∃ i, a i=x) :
    (centerLinks F A B (a 0)).length + (centerLinks F A B (a 1)).length +
      (centerLinks F A B (a 2)).length = (leftOnly F A B).length := by
  let C := List.finRange 3
  let f := fun i => centerLinks F A B (a i)
  let V := C.flatMap f
  have ndV : V.Nodup := flatMap_disjoint_nodup C f (List.nodup_finRange _)
    (fun i _ => centerLinks_nodup nd A B (a i)) (by
      intro i _ j _ hn e ei ej
      have hL := leftOnly_facts nd (List.mem_filter.mp ei).1
      have e1 : a i∈e := List.contains_iff_mem.mp (List.mem_filter.mp ei).2
      have e2 : a j∈e := List.contains_iff_mem.mp (List.mem_filter.mp ej).2
      have q := lin e hL.1 A ha hL.2.1 (a i) (a j) e1 ((av _).mpr ⟨i,rfl⟩) e2 ((av _).mpr ⟨j,rfl⟩)
      exact hn (ainj i j q))
  have ndG : (leftOnly F A B).Nodup := ((nd.erase A).erase B).filter _
  have perm : List.Perm V (leftOnly F A B) := by
    apply (List.perm_ext_iff_of_nodup ndV ndG).mpr
    intro e
    constructor
    · intro h
      obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
      exact (List.mem_filter.mp hi).1
    · intro h
      obtain ⟨x,hx,he⟩ := (leftOnly_facts nd h).2.2.2.1
      obtain ⟨i,hi⟩ := (av x).mp hx
      exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_filter.mpr
        ⟨h,List.contains_iff_mem.mpr (hi.symm ▸ he)⟩⟩
  have len := perm.length_eq
  unfold V at len
  rw [List.length_flatMap] at len
  have eu : C=[0,1,2] := by decide
  rw [eu] at len
  simpa [f,Nat.add_assoc] using len

theorem swap_left_only {F : List (List (Fin 13))} {A B : List (Fin 13)} :
    leftOnly F B A = ((F.erase A).erase B).filter (fun e=> !hit A e && hit B e) := by
  unfold leftOnly
  rw [List.erase_comm B A]
  apply List.filter_congr
  intro e _
  exact Bool.and_comm _ _

structure CodedSide {F A B} (K : AnchorFrame F A B) (U V : List (Fin 13)) where
  label : Fin 3 → Fin 13
  injective : ∀ i j, label i = label j → i=j
  member_iff : ∀ x, x∈U ↔ ∃ i, label i=x
  enc : ∀ i, EncodedStar (centerLinks F U V (label i)) K.outletAt

def CodedSide.group {F A B K U V} (S : @CodedSide F A B K U V) : Group :=
  ((S.enc 0).masks,(S.enc 1).masks,(S.enc 2).masks)

theorem CodedSide.star_eq {F A B K U V} (S : @CodedSide F A B K U V) (i : Fin 3) :
    getStar S.group i = (S.enc i).masks := by
  rcases fin3_cases i with rfl|rfl|rfl <;> rfl

theorem CodedSide.sum_eq {F A B K U V} (S : @CodedSide F A B K U V)
    (nd : F.Nodup) (lin : Linear F) (hu : U∈F) :
    size S.group = (leftOnly F U V).length := by
  unfold CodedSide.group size
  rw [(S.enc 0).exact_count,(S.enc 1).exact_count,(S.enc 2).exact_count]
  exact center_count_formula nd lin hu S.label S.injective S.member_iff

def vec3 {α : Type} (a b c : α) (i : Fin 3) : α := if i=0 then a else if i=1 then b else c

theorem vec3_inj {α : Type} {a b c : α} (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    ∀ i j, vec3 a b c i=vec3 a b c j → i=j := by
  intro i j
  rcases fin3_cases i with rfl|rfl|rfl <;> rcases fin3_cases j with rfl|rfl|rfl <;>
    simp [vec3,ab,ac,bc,Ne.symm ab,Ne.symm ac,Ne.symm bc]

theorem vec3_mem {α : Type} (a b c x : α) :
    (x=a ∨ x=b ∨ x=c) ↔ ∃ i : Fin 3, vec3 a b c i=x := by
  constructor
  · rintro (rfl|rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  · rintro ⟨i,hi⟩
    rcases fin3_cases i with rfl|rfl|rfl
    · exact .inl hi.symm
    · exact .inr (.inl hi.symm)
    · exact .inr (.inr hi.symm)

def CodedSide.relabel {F A B K U V} (S : @CodedSide F A B K U V) (p : Fin 3→Fin 3)
    (inj : ∀ i j, p i=p j → i=j) (surj : ∀ i, ∃ j,p j=i) : @CodedSide F A B K U V where
  label := S.label ∘ p
  injective := fun i j h => inj i j (S.injective _ _ h)
  member_iff := fun x =>
    ⟨fun h => by
       obtain ⟨i,hi⟩ := (S.member_iff x).mp h
       obtain ⟨j,hj⟩ := surj i
       exact ⟨j,by simpa [Function.comp_def,hj] using hi⟩,
     fun ⟨j,hj⟩ => (S.member_iff x).mpr ⟨p j,hj⟩⟩
  enc := fun i => S.enc (p i)

theorem descending_three (f : Fin 3→Nat) :
    ∃ a b c : Fin 3, a≠b ∧ a≠c ∧ b≠c ∧
      (∀ i : Fin 3, i=a ∨ i=b ∨ i=c) ∧ f c≤f b ∧ f b≤f a := by
  by_cases ab : f 0≤f 1 <;> by_cases ac : f 0≤f 2 <;> by_cases bc : f 1≤f 2
  · refine ⟨2,1,0,by decide,by decide,by decide,?_,ab,bc⟩
    intro i; rcases fin3_cases i with h|h|h
    · exact .inr (.inr h)
    · exact .inr (.inl h)
    · exact .inl h
  · refine ⟨1,2,0,by decide,by decide,by decide,?_,ac,by omega⟩
    intro i; rcases fin3_cases i with h|h|h
    · exact .inr (.inr h)
    · exact .inl h
    · exact .inr (.inl h)
  · omega
  · refine ⟨1,0,2,by decide,by decide,by decide,?_,by omega,ab⟩
    intro i; rcases fin3_cases i with h|h|h
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr h)
  · refine ⟨2,0,1,by decide,by decide,by decide,?_,by omega,ac⟩
    intro i; rcases fin3_cases i with h|h|h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · exact .inl h
  · omega
  · refine ⟨0,2,1,by decide,by decide,by decide,?_,bc,by omega⟩
    intro i; rcases fin3_cases i with h|h|h
    · exact .inl h
    · exact .inr (.inr h)
    · exact .inr (.inl h)
  · refine ⟨0,1,2,by decide,by decide,by decide,fin3_cases,by omega,by omega⟩

#print axioms center_count_formula
#print axioms CodedSide.sum_eq
#print axioms descending_three
end OML.ShanR9A0
namespace OML.ShanR9A0
open List
set_option maxHeartbeats 6000000
set_option maxRecDepth 25000

private theorem only_four_low_mask {p : Nat} (hp : p∈allPairs)
    (h4 : p.testBit 4=false) (h5 : p.testBit 5=false) (h6 : p.testBit 6=false) :
    p<16 := by
  have table : allPairs.all (fun q => q.testBit 4 || q.testBit 5 || q.testBit 6 || Nat.blt q 16) = true :=
    by decide
  have h := List.all_eq_true.mp table p hp
  simpa [h4,h5,h6] using h

theorem other_masks_low {F A B} (K : AnchorFrame F A B) (nd : F.Nodup)
    (h3 : ∀ t∈F,NTriple t) (lin : Linear F) (hNo : ¬ HasThreeMatching F)
    (ha : A∈F) (hb : B∈F) {y : Fin 13} (hy : y∈A) (hne : y≠K.center)
    (E : EncodedStar (centerLinks F A B y) K.outletAt) :
    ∀ p∈E.masks, p<16 := by
  intro p hp
  obtain ⟨e,he,hMask⟩ := E.sound p hp
  have allp : p∈allPairs := by
    have table : stars.all (fun S=> S.all (fun p=>allPairs.contains p)) = true := by decide
    exact List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp table E.masks E.catalogued) p hp)
  have hi (i : Fin 7) (hi : 4≤i.val) : p.testBit i.val = false := by
    cases h : p.testBit i.val
    · rfl
    · have heW := (hMask i).mp h
      have hW := (K.outlet_iff _).mpr ⟨i,rfl⟩
      have hneq : K.outletAt i≠y := fun z => ((K.mem_outlet_iff _).mp hW).1 (z.symm ▸ hy)
      have member := (h3 e (centerLinks_subset he)).2.mem_erase_iff.mpr ⟨hneq,heW⟩
      have d2 := other_A_links_in_four nd h3 lin hNo ha hb K hy hne he member
      rw [K.first_two_petals.1,K.first_two_petals.2] at d2
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at d2
      rcases d2 with (e|e)|(e|e)
      all_goals have hE := K.outlet_inj _ _ e
      all_goals have hN := congrArg Fin.val hE
      all_goals omega
  exact only_four_low_mask allp (hi 4 (by decide)) (hi 5 (by decide)) (hi 6 (by decide))

private theorem left_catalog_max (L : Star × Star) (h : L∈leftTails) : size (left L)≤6 := by
  have table : leftTails.all (fun L=>Nat.ble (size (left L)) 6) = true := by decide
  exact Nat.le_of_ble_eq_true (List.all_eq_true.mp table L h)

theorem canonical_A_group {F A B} (K : AnchorFrame F A B) (nd : F.Nodup)
    (h3 : ∀ t∈F,NTriple t) (lin : Linear F) (hNo : ¬HasThreeMatching F)
    (ha : A∈F) (hb : B∈F) (hAB : Disjoint A B) (heavy : 4≤(leftOnly F A B).length) :
    ∃ S : CodedSide K A B, ∃ L∈leftTails, S.group=left L := by
  classical
  have loc (i : Fin 3) : K.leftAt i∈A := (K.left_iff _).mpr ⟨i,rfl⟩
  have inj := K.left_inj (h3 A ha).2
  have hz : K.leftAt 0 = K.center := rfl
  obtain ⟨E0,hE0⟩ := first_left_star K nd h3
  obtain ⟨E1⟩ := encode_left_center K nd h3 lin ha hb hAB (loc 1)
  obtain ⟨E2⟩ := encode_left_center K nd h3 lin ha hb hAB (loc 2)
  let E : ∀ i, EncodedStar (centerLinks F A B (K.leftAt i)) K.outletAt := fun i =>
    if h : i=0 then h.symm ▸ E0 else
    if h' : i=1 then h'.symm ▸ E1 else
      ((fin3_cases i).resolve_left h |>.resolve_left h').symm ▸ E2
  let S : CodedSide K A B := ⟨K.leftAt,inj,K.left_iff,E⟩
  have e0 : (S.enc 0).masks=firstStar := hE0
  have e1 : (S.enc 1).masks=E1.masks := rfl
  have e2 : (S.enc 2).masks=E2.masks := rfl
  have o (z : Fin 13) (p : z∉A) (q : z∉B) := (K.mem_outlet_iff z).mpr ⟨p,q⟩
  have nne (i : Fin 3) (hi : i≠0) : K.leftAt i≠K.center := fun h=>hi (inj i 0 (h.trans hz.symm))
  have l1 : E1.masks∈leftLocal := by
    have d' : K.center≠K.leftAt 1 := fun h => nne 1 (by decide) h.symm
    have hC := same_side_encoded_cross K nd h3 lin hNo ha hb K.center_mem (loc 1) d' E0 E1 o
    rw [hE0] at hC
    have hh := other_masks_low K nd h3 lin hNo ha hb (loc 1) (nne 1 (by decide)) E1
    exact List.mem_filter.mpr ⟨E1.catalogued,by
      simpa [hC,List.all_eq_true,Nat.blt_eq] using hh⟩
  have l2 : E2.masks∈leftLocal := by
    have d' : K.center≠K.leftAt 2 := fun h => nne 2 (by decide) h.symm
    have hC := same_side_encoded_cross K nd h3 lin hNo ha hb K.center_mem (loc 2) d' E0 E2 o
    rw [hE0] at hC
    have hh := other_masks_low K nd h3 lin hNo ha hb (loc 2) (nne 2 (by decide)) E2
    exact List.mem_filter.mpr ⟨E2.catalogued,by
      simpa [hC,List.all_eq_true,Nat.blt_eq] using hh⟩
  have cross12 := same_side_encoded_cross K nd h3 lin hNo ha hb (loc 1) (loc 2)
    (fun h=>(by decide : (1:Fin 3)≠2) (inj _ _ h)) E1 E2 o
  have actual : size S.group = (leftOnly F A B).length := S.sum_eq nd lin ha
  unfold CodedSide.group size at actual
  rw [e0,e1,e2] at actual
  have elen : firstStar.length = 2 := rfl
  simp only at actual
  rw [elen] at actual
  have atLeast : 2≤E1.masks.length+E2.masks.length := by omega
  rcases left_tail_catalogued l1 l2 atLeast cross12 with h|h
  · refine ⟨S,(E1.masks,E2.masks),h,?_⟩
    unfold CodedSide.group left
    rw [e0,e1,e2]
  · let p := vec3 (0:Fin 3) 2 1
    have pi := vec3_inj (by decide : (0:Fin 3)≠2) (by decide : (0:Fin 3)≠1) (by decide : (2:Fin 3)≠1)
    have ps (i : Fin 3) : ∃ j, p j=i := (vec3_mem 0 2 1 i).mp (by
      rcases fin3_cases i with h|h|h
      · exact .inl h
      · exact .inr (.inr h)
      · exact .inr (.inl h))
    let S' := S.relabel p pi ps
    refine ⟨S',(E2.masks,E1.masks),h,?_⟩
    change ((S.enc 0).masks,(S.enc 2).masks,(S.enc 1).masks)=_
    rw [e0,e1,e2]
    rfl

theorem canonical_B_group {F A B} (K : AnchorFrame F A B) (nd : F.Nodup)
    (h3 : ∀ t∈F,NTriple t) (lin : Linear F) (hNo : ¬HasThreeMatching F)
    (ha : A∈F) (hb : B∈F) (hAB : Disjoint A B) (enough : 2≤(leftOnly F B A).length) :
    ∃ S : CodedSide K B A, S.group∈rightProfiles := by
  classical
  have loc (i : Fin 3) : K.rightAt i∈B := (K.right_iff _).mpr ⟨i,rfl⟩
  let E := fun i => Classical.choice (encode_right_center K nd h3 lin ha hb hAB (loc i))
  let S : CodedSide K B A := ⟨K.rightAt,K.right_inj (h3 B hb).2,K.right_iff,E⟩
  obtain ⟨a,b,c,ab,ac,bc,all,hcb,hba⟩ := descending_three (fun i => (E i).masks.length)
  let p := vec3 a b c
  have ps (i : Fin 3) : ∃ j, p j=i := (vec3_mem a b c i).mp (all i)
  let S' := S.relabel p (vec3_inj ab ac bc) ps
  refine ⟨S',?_⟩
  change ((E a).masks,(E b).masks,(E c).masks)∈rightProfiles
  have o (z : Fin 13) (p : z∉B) (q : z∉A) := (K.mem_outlet_iff z).mpr ⟨q,p⟩
  have C (i j : Fin 3) (h : i≠j) : cross (E i).masks (E j).masks = true :=
    same_side_encoded_cross K nd h3 lin hNo hb ha (loc i) (loc j)
      (fun q=>h (K.right_inj (h3 B hb).2 i j q)) (E i) (E j) o
  refine right_in_catalogue (E a).catalogued (E b).catalogued (E c).catalogued hba hcb
    (C a b ab) (C a c ac) (C b c bc) ?_
  have ce := S'.sum_eq nd lin hb
  rw [← ce] at enough
  exact enough

#print axioms canonical_A_group
#print axioms canonical_B_group
end OML.ShanR9A0
namespace OML.ShanR9A0
open List
set_option maxHeartbeats 6000000
set_option maxRecDepth 25000

theorem CodedSide.mem_flat {F A B K U V} (S : @CodedSide F A B K U V) {p : Nat}
    (h : p∈flat S.group) : ∃ i, p∈(S.enc i).masks := by
  change p∈(S.enc 0).masks++(S.enc 1).masks++(S.enc 2).masks at h
  simp only [List.mem_append] at h
  rcases h with (h|h)|h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩

theorem coded_sides_avoided {F A B K}
    (L : @CodedSide F A B K A B) (R : @CodedSide F A B K B A)
    (nd : F.Nodup) (h3 : ∀ t∈F,NTriple t) (lin : Linear F) (ha : A∈F) :
    avoided L.group R.group = true := by
  unfold avoided
  apply List.all_eq_true.mpr
  intro p hp
  apply List.all_eq_true.mpr
  intro q hq
  obtain ⟨i,hi⟩ := L.mem_flat hp
  obtain ⟨j,hj⟩ := R.mem_flat hq
  have h := opposite_side_encoded_avoid K nd h3 lin ha ((L.member_iff _).mpr ⟨i,rfl⟩)
    (L.enc i) (R.enc j) p hi q hj
  simpa using h

private theorem no_outlet_reuse {F A B K U V}
    (S : @CodedSide F A B K U V) (nd : F.Nodup) (lin : Linear F)
    {e : List (Fin 13)} (he : e∈F) (i : Fin 3) (w : Fin 7)
    (anchor : S.label i ∈ e) (ext : K.outletAt w∈e)
    (y : Fin 13) (yV : y∈V) (ye : y∈e)
    (out : K.outletAt w∉U) :
    ∀ p∈getStar S.group i, p.testBit w.val = false := by
  intro p hp
  rw [S.star_eq] at hp
  obtain ⟨f,hf,q⟩ := (S.enc i).sound p hp
  cases hbit : p.testBit w.val
  · rfl
  · have hL := leftOnly_facts nd (List.mem_filter.mp hf).1
    have hnf : e≠f := fun eq => hL.2.2.2.2 y yV (eq ▸ ye)
    have hxf := List.contains_iff_mem.mp (List.mem_filter.mp hf).2
    have eq := lin e he f hL.1 hnf (K.outletAt w) (S.label i) ext ((q w).mp hbit) anchor hxf
    exact False.elim (out (eq.symm ▸ (S.member_iff _).mpr ⟨i,rfl⟩))

private theorem mixed_avoids_other_center {F A B K U V}
    (S : @CodedSide F A B K U V) (nd : F.Nodup) (lin : Linear F)
    (hu : U∈F) {e f : List (Fin 13)} {i a : Fin 3}
    (ai : a≠i) {y w : Fin 13} (yV : y∈V)
    (hf : f∈centerLinks F U V (S.label a)) (notW : w∉f)
    (ed : ∀ x∈e, x=S.label i ∨ x=y ∨ x=w) : Disjoint e f := by
  intro x xe xf
  have hf' := leftOnly_facts nd (List.mem_filter.mp hf).1
  rcases ed x xe with rfl|rfl|rfl
  · have hi : S.label i∈U := (S.member_iff _).mpr ⟨i,rfl⟩
    have ha : S.label a∈U := (S.member_iff _).mpr ⟨a,rfl⟩
    have haf := List.contains_iff_mem.mp (List.mem_filter.mp hf).2
    exact ai ((S.injective i a (lin f hf'.1 U hu hf'.2.1
      (S.label i) (S.label a) xf hi haf ha)).symm)
  · exact hf'.2.2.2.2 _ yV xf
  · exact notW xf

theorem mixed_physical_slot {F A B K}
    (L : @CodedSide F A B K A B) (R : @CodedSide F A B K B A)
    (nd : F.Nodup) (lin : Linear F) (no3 : ¬HasThreeMatching F)
    (ha : A∈F) (hb : B∈F) {e : List (Fin 13)} (he : e∈F)
    (i j : Fin 3) (w : Fin 7)
    (ed : ∀ x, x∈e ↔ x=L.label i ∨ x=R.label j ∨ x=K.outletAt w) :
    (avail L.group R.group i j).testBit w.val = true := by
  have eA := (ed (L.label i)).mpr (.inl rfl)
  have eB := (ed (R.label j)).mpr (.inr (.inl rfl))
  have ext := (ed (K.outletAt w)).mpr (.inr (.inr rfl))
  have iA := (L.member_iff (L.label i)).mpr ⟨i,rfl⟩
  have jB := (R.member_iff (R.label j)).mpr ⟨j,rfl⟩
  have o := (K.mem_outlet_iff _).mp ((K.outlet_iff _).mpr ⟨w,rfl⟩)
  apply slot_admissible L.group R.group i j w
  · exact no_outlet_reuse L nd lin he i w eA ext (R.label j) jB eB o.1
  · exact no_outlet_reuse R nd lin he j w eB ext (L.label i) iA eA o.2
  intro a ai b bj p hp q hq eq
  rw [L.star_eq] at hp
  rw [R.star_eq] at hq
  obtain ⟨f,hf,pf⟩ := (L.enc a).sound p hp
  obtain ⟨g,hg,qg⟩ := (R.enc b).sound q hq
  have lF := leftOnly_facts nd (List.mem_filter.mp hf).1
  have rF := leftOnly_facts nd (List.mem_filter.mp hg).1
  apply Classical.byContradiction
  intro hz
  have owf : K.outletAt w∉f := fun hw => hz (.inl ((pf w).mpr hw))
  have owg : K.outletAt w∉g := fun hw => hz (.inr ((qg w).mpr hw))
  have ef := mixed_avoids_other_center L nd lin ha ai jB hf owf (fun x hx=>(ed x).mp hx)
  have eg := mixed_avoids_other_center R nd lin hb bj iA hg owg (fun x hx => by
    rcases (ed x).mp hx with z|z|z
    · exact .inr (.inl z)
    · exact .inl z
    · exact .inr (.inr z))
  have fg : Disjoint f g := by
    intro x xf xg
    have nxA : x∉A := fun hx => rF.2.2.2.2 x hx xg
    have nxB : x∉B := fun hx => lF.2.2.2.2 x hx xf
    obtain ⟨k,hk⟩ := (K.outlet_iff x).mp ((K.mem_outlet_iff x).mpr ⟨nxA,nxB⟩)
    have kp := (pf k).mpr (hk.symm ▸ xf)
    have kq := (qg k).mpr (hk.symm ▸ xg)
    have hk' := congrArg (fun z : Nat => z.testBit k.val) eq
    rw [Nat.testBit_and,kp,kq] at hk'
    simp at hk'
  exact no3 ⟨e,he,f,lF.1,g,rF.1,ef,eg,fg⟩

#print axioms mixed_physical_slot
#print axioms coded_sides_avoided
end OML.ShanR9A0
namespace OML.ShanR9A0
open List
set_option maxHeartbeats 6000000
set_option maxRecDepth 25000

def bothHits (F : List (List (Fin 13))) (A B : List (Fin 13)) : List (List (Fin 13)) :=
  ((F.erase A).erase B).filter (fun e=>hit A e && hit B e)

theorem anchor_partition_count {F : List (List (Fin 13))} (nd : F.Nodup)
    (h3 : ∀ e ∈ F, NTriple e) (no3 : ¬HasThreeMatching F) {A B : List (Fin 13)}
    (ha : A∈F) (hb : B∈F) (disj : Disjoint A B) :
    F.length = 2 + (leftOnly F A B).length + (leftOnly F B A).length + (bothHits F A B).length := by
  let G := (F.erase A).erase B
  have hne : A ≠ B := by
    intro e
    have hnil : A≠[] := by
      intro hh
      have hl := (h3 A ha).1
      simp [hh] at hl
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil A hnil
    exact disj x hx (e ▸ hx)
  have hG : G.length = F.length-2 := by
    have hb' : B ∈ F.erase A := nd.mem_erase_iff.mpr ⟨hne.symm,hb⟩
    unfold G
    rw [List.length_erase_of_mem hb',List.length_erase_of_mem ha]
    omega
  have hF : 2≤F.length := by
    have hM := List.length_pos_iff.mpr (List.ne_nil_of_mem (nd.mem_erase_iff.mpr ⟨hne.symm,hb⟩))
    rw [List.length_erase_of_mem ha] at hM
    omega
  have each : ∀ e∈G, hit A e=true ∨ hit B e=true := by
    intro e he
    have sub : e∈F := List.mem_of_mem_erase (List.mem_of_mem_erase he)
    by_cases hA : hit A e=true
    · exact .inl hA
    · by_cases hB : hit B e=true
      · exact .inr hB
      · have dA : Disjoint A e := fun x hx he => hA ((hit_iff _ _).mpr ⟨x,hx,he⟩)
        have dB : Disjoint B e := fun x hx he => hB ((hit_iff _ _).mpr ⟨x,hx,he⟩)
        exact False.elim (no3 ⟨A,ha,B,hb,e,sub,disj,dA,dB⟩)
  have counting (J : List (List (Fin 13))) (hh : ∀ e∈J, hit A e=true ∨ hit B e=true) :
      (J.filter (fun e=>hit A e && !hit B e)).length +
      (J.filter (fun e=> !hit A e && hit B e)).length +
      (J.filter (fun e=>hit A e && hit B e)).length = J.length := by
    induction J with
    | nil => rfl
    | cons a as ih =>
      have k := hh a (by simp)
      have hj := ih (fun b hb => hh b (by simp [hb]))
      cases ea : hit A a <;> cases eb : hit B a <;> simp [ea,eb] at k ⊢ <;> omega
  have sum := counting G each
  rw [swap_left_only (F:=F) (A:=A) (B:=B)]
  change F.length = 2 + (G.filter (fun e=>hit A e && !hit B e)).length +
    (G.filter (fun e=> !hit A e && hit B e)).length +
    (G.filter (fun e=>hit A e && hit B e)).length
  omega

private theorem contradiction_of_heavy_19 (rows : RowsVerified)
    {F : List (List (Fin 13))} (nd : F.Nodup) (h3 : ∀ e∈F,NTriple e) (lin : Linear F)
    (many : 19≤F.length) (no3 : ¬HasThreeMatching F) {A B : List (Fin 13)}
    (ha : A∈F) (hb : B∈F) (disj : Disjoint A B)
    (heavy : 4≤(leftOnly F A B).length)
    (one : 8≤(leftOnly F A B).length+(leftOnly F B A).length) : False := by
  obtain ⟨K⟩ := canonical_anchor_frame nd h3 lin no3 ha hb disj heavy
  obtain ⟨L,D,hD,eL⟩ := canonical_A_group K nd h3 lin no3 ha hb disj heavy
  have lct := L.sum_eq nd lin ha
  have lMax : (leftOnly F A B).length≤6 := by rw [←lct,eL]; exact left_catalog_max D hD
  have bMin : 2≤(leftOnly F B A).length := by omega
  obtain ⟨R,hR⟩ := canonical_B_group K nd h3 lin no3 ha hb disj bMin
  have rct := R.sum_eq nd lin hb
  have ct : 8≤size L.group+size R.group := by omega
  have av := coded_sides_avoided L R nd h3 lin ha
  have out_iff (x : Fin 13) : x∉A ∧ x∉B ↔ ∃ k, K.outletAt k=x :=
    (K.mem_outlet_iff x).symm.trans (K.outlet_iff x)
  obtain ⟨T,tct,tAB,tAW,tBW,dec⟩ :=
    mixed_decoder F nd h3 lin A B ha hb disj L.label R.label K.outletAt L.member_iff R.member_iff out_iff
  have ht : ∀ t∈T, (avail L.group R.group t.1 t.2.1).testBit t.2.2.val=true := by
    intro t member
    obtain ⟨e,he,ed⟩ := dec t member
    have hF := List.mem_of_mem_erase (List.mem_of_mem_erase (List.mem_filter.mp he).1)
    exact mixed_physical_slot L R nd lin no3 ha hb hF _ _ _ ed
  rw [eL] at ct av ht
  have bound := normalized_total_cap_of_rows rows hD hR ct av T tAB tAW tBW ht
  rw [←eL,lct,rct] at bound
  change T.length=(bothHits F A B).length at tct
  rw [tct] at bound
  have total := anchor_partition_count nd h3 no3 ha hb disj
  omega

/-- Semantic transport for B49 A=0. Its sole premise is the explicit
    finite catalogue of normalized right-star rows. -/
theorem matching_three_of_linear_19 (rows : RowsVerified)
    (F : List (List (Fin 13))) (nd : F.Nodup) (h3 : ∀ e∈F,NTriple e)
    (lin : Linear F) (many : 19≤F.length) : HasThreeMatching F := by
  apply Classical.byContradiction
  intro no3
  obtain ⟨A,ha,B,hb,d⟩ := exists_disjoint_19 F nd h3 lin many
  have pair := (anchor_counts nd h3 lin many no3 ha hb d).2
  rw [← swap_left_only (F:=F) (A:=A) (B:=B)] at pair
  change 8≤(leftOnly F A B).length + (leftOnly F B A).length at pair
  by_cases ah : 4≤(leftOnly F A B).length
  · exact contradiction_of_heavy_19 rows nd h3 lin many no3 ha hb d ah pair
  · exact contradiction_of_heavy_19 rows nd h3 lin many no3 hb ha (fun x hx hy => d x hy hx)
      (by omega) (by omega)

#print axioms anchor_partition_count
#print axioms matching_three_of_linear_19
end OML.ShanR9A0
namespace OML.ShanR9A0
open List

def testLeftChunks (a : Star) : Bool :=
  leftTails.all (fun ab => (rightOf a).all (fun B => testCellFast B ab))

theorem test_chunks_sound {a : Star} (h : testLeftChunks a = true) : testRight a = true := by
  apply fast_right_sound
  apply List.all_eq_true.mpr
  intro B hb
  apply List.all_eq_true.mpr
  intro ab hab
  exact List.all_eq_true.mp (List.all_eq_true.mp h ab hab) B hb

#print axioms test_chunks_sound
end OML.ShanR9A0
