import PaschU2Top

namespace ShanDenseSemantics.Pasch25U2W0Audit.Next
open ShanDenseSearch

/-- In the occupied-slot equality case, every live slot is filled. -/
inductive Fill : List (List Mask) → List Mask → Prop
  | nil : Fill [] []
  | cons {o L t ts} : t ∈ o → Fill L ts → Fill (o::L) (t::ts)

def keep (g : Mask → Bool) (k : Bool) (o : List Mask) : Bool :=
  k == false && o.any g

def activeSlots (g : Mask → Bool) : List Slot → List (List Mask)
  | [] => []
  | (k,o)::L =>
    if keep g k o then o.filter g :: activeSlots g L else activeSlots g L

def picked (g : Mask → Bool) : List (Bool × Mask) → List Mask
  | [] => []
  | (k,t)::Z =>
    if k == false && g t then t :: picked g Z else picked g Z

theorem pCount_cons_exact (g : Mask → Bool) (Z : List (Bool × Mask)) (k : Bool) (t : Mask) :
    pCount ((k,t)::Z) false g = pCount Z false g + (if (k == false && g t) then 1 else 0) := by
  exact List.countP_cons

theorem sCount_cons_exact (g : Mask → Bool) (L : List Slot) (k : Bool) (o : List Mask) :
    sCount ((k,o)::L) false g = sCount L false g + (if keep g k o then 1 else 0) := by
  exact List.countP_cons

theorem fill_of_equal_count {L Z} (hf : Fits L Z) (g : Mask → Bool)
    (hEq : pCount Z false g = sCount L false g) :
    Fill (activeSlots g L) (picked g Z) := by
  induction hf with
  | nil => exact .nil
  | @skip L Z a hf ih =>
    obtain ⟨k,o⟩ := a
    have hle := fits_count hf false g
    rw [sCount_cons_exact] at hEq
    cases hK : keep g k o with
    | true =>
      rw [hK] at hEq
      have : pCount Z false g = sCount L false g + 1 := hEq
      omega
    | false =>
      rw [hK] at hEq
      change pCount Z false g = sCount L false g + 0 at hEq
      simpa only [activeSlots,hK,Bool.false_eq_true,↓reduceIte] using
        ih (hEq.trans (Nat.add_zero _))
  | @take L Z k o t hm hf ih =>
    have hle := fits_count hf false g
    rw [pCount_cons_exact,sCount_cons_exact] at hEq
    cases hT : (k == false && g t) with
    | true =>
      have hg := (Bool.and_eq_true_iff.mp hT).2
      have ho := List.any_eq_true.mpr ⟨t,hm,hg⟩
      have hK : keep g k o = true := by simp [keep, (Bool.and_eq_true_iff.mp hT).1, ho]
      rw [hT,hK] at hEq
      have hes : pCount Z false g = sCount L false g := Nat.add_right_cancel hEq
      have child := ih hes
      simpa only [picked,activeSlots,hT,hK,↓reduceIte] using
        (Fill.cons (List.mem_filter.mpr ⟨hm,hg⟩) child)
    | false =>
      rw [hT] at hEq
      cases hK : keep g k o with
      | true =>
        rw [hK] at hEq
        have : pCount Z false g + 0 = sCount L false g + 1 := hEq
        omega
      | false =>
        rw [hK] at hEq
        have hes : pCount Z false g = sCount L false g := Nat.add_right_cancel hEq
        simpa only [picked,activeSlots,hT,hK,Bool.false_eq_true,↓reduceIte] using ih hes

/-- Checker for a family that must take one edge from each domain. Input domain
order is fixed, so the proof does not trust the Python diagnostic's MRV choice. -/
def fillSearch : (L : List (List Mask)) → (old : List Mask) → Bool
  | [], _ => true
  | o::L, old => o.any fun t => admissible 4 old t && fillSearch L (t::old)

theorem fillSearch_sound {H} (hc : Coherent 4 H) {L ts} (h : Fill L ts) (old)
    (hm : ∀ t ∈ old ++ ts, t ∈ H) (hn : (old ++ ts).Nodup) : fillSearch L old = true := by
  induction h generalizing old with
  | nil => rfl
  | @cons o L t ts ht hs ih =>
    have p := rotate_head old t ts
    have ha := extension_admissible_of_full hc hm hn (show t ∈ t::ts from List.mem_cons_self)
    have hb := ih (t::old) (fun q hq => hm q (p.mem_iff.mpr hq)) (p.nodup hn)
    exact List.any_eq_true.mpr ⟨t,ht,by simp [ha,hb]⟩

def crossSlots : List (List Mask) :=
  [[265,521,1033,2057,4105,8201], [273,529,1041,2065,4113,8209],
   [289,545,1057,2081,4129,8225], [266,522,1034,2058,4106,8202],
   [274,530,1042,2066,4114,8210], [290,546,1058,2082,4130,8226],
   [268,524,1036,2060,4108,8204], [276,532,1044,2068,4116,8212],
   [292,548,1060,2084,4132,8228]]

-- The first representative (321,386,578,4225) with one compatible
-- right quadruple. This is exactly one local root, not a physical row.
theorem sample_cross_false :
    fillSearch crossSlots
      [321,386,578,4225,648,1096,1168,2208,7,56,1792,6400,10752,13312] = false := by
  decide +kernel

#print axioms fill_of_equal_count
#print axioms fillSearch_sound
#print axioms sample_cross_false
end ShanDenseSemantics.Pasch25U2W0Audit.Next
