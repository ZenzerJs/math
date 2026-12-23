import OneMissingParts
namespace ShanDenseSearch.FanoOneMissing
open ShanDenseSemantics
open Fano235 (combinations)

def omitted (i : Fin 15) : Mask := aPairs[i.val]?.getD 0
def cap (i : Fin 15) : Mask := if ((omitted i) &&& 64) = 0 then 9 else 65
def words : Array Nat := #[62129658859368976,62129658859307536,62129658857341456,62129658859368976,62129658856015156,62129658859307521,62129658857341441,62129658859368961,62129658856014676,62129658855953236,62129658857340961,62129658859368481,62129658856015171,62129658855953731,62129658853987651]
def perm (i : Fin 15) (j : Label) : Label :=
  ⟨((words[i.val]?.getD 0 >>> (j.val*4)) &&& 15)%14,Nat.mod_lt _ (by decide)⟩
abbrev move (i : Fin 15) := renameMask (perm i)

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem index_omitted (C : List Mask) (hc : C ∈ combinations 14 aPairs) :
  ∃ i : Fin 15, C = aPairs.erase (omitted i) := by
  have t : (combinations 14 aPairs).isPerm ((List.finRange 15).map (fun i => aPairs.erase (omitted i)))
      = true := by decide +kernel
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ((List.isPerm_iff.mp t).mem_iff.mp hc)
  exact ⟨i,rfl⟩

theorem perm_inj : ∀ i : Fin 15, Function.Injective (perm i) := by
  change ∀ i : Fin 15, ∀ x y : Label, perm i x = perm i y → x=y
  decide +kernel
theorem perm_surj : ∀ i : Fin 15, Function.Surjective (perm i) := by
  change ∀ i : Fin 15, ∀ y : Label, ∃ x : Label, perm i x = y
  decide +kernel
theorem perm_side : ∀ i : Fin 15, ∀ x : Label, (perm i x).val < 7 ↔ x.val < 7 := by decide +kernel
theorem perm_seed : ∀ i : Fin 15, (FanoU2TwoSided.seed.map (move i)).isPerm FanoU2TwoSided.seed = true :=
  by decide +kernel
theorem move_f : ∀ i : Fin 15, axes.all (fun x => ((fOpts x).map (move i)).isPerm (fOpts x)) = true :=
  by decide +kernel
theorem move_a : ∀ i : Fin 15,
    (((aPairs.erase (omitted i)).map (fun x => (aOpts x).map (move i))).isPerm
      ((aPairs.erase (cap i)).map aOpts)) = true := by decide +kernel

/-- The missing A-pair is normalized without changing any compulsory F-pair. -/
theorem normalize {m w : Nat} {H E B : List Mask} (h : FanoSemanticRow m 2 w H E)
    (hB : B ⊆ axes) (hF : ∀ p ∈ B, Hit (fOpts p) H)
    (i : Fin 15) (hA : ∀ p ∈ aPairs.erase (omitted i), Hit (aOpts p) H) :
    ∃ H' E' c, (c=9 ∨ c=65) ∧ FanoSemanticRow m 2 w H' E' ∧
      (∀ p ∈ B, Hit (fOpts p) H') ∧ (∀ p ∈ aPairs.erase c, Hit (aOpts p) H') := by
  refine ⟨H.map (move i), E.map (move i), cap i, ?_,
    h.renameRow (perm i) (perm_inj i) (perm_surj i) (perm_side i)
      (List.isPerm_iff.mp (perm_seed i)),?_,?_⟩
  · unfold cap; split <;> simp_all
  · intro p hp
    obtain ⟨t,ht,htH⟩ := hF p hp
    have permut := List.isPerm_iff.mp (List.all_eq_true.mp (move_f i) p (hB hp))
    exact ⟨move i t,permut.mem_iff.mp (List.mem_map.mpr ⟨t,ht,rfl⟩),
      List.mem_map.mpr ⟨t,htH,rfl⟩⟩
  · intro p hp
    have hr := (List.isPerm_iff.mp (move_a i)).mem_iff.mpr
      (List.mem_map.mpr ⟨p,hp,rfl⟩ : aOpts p ∈ (aPairs.erase (cap i)).map aOpts)
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp hr
    obtain ⟨t,ht,htH⟩ := hA q hq
    exact ⟨move i t,eq ▸ List.mem_map.mpr ⟨t,ht,rfl⟩,List.mem_map.mpr ⟨t,htH,rfl⟩⟩

theorem physical_one_missing {m w : Nat} {H E : List Mask} (h : FanoSemanticRow m 2 w H E)
    (cnt : m-4-2-w=14) :
    ∃ B ∈ combinations w axes, ∃ H' E' c, (c=9 ∨ c=65) ∧ FanoSemanticRow m 2 w H' E' ∧
      (∀ p ∈ B, Hit (fOpts p) H') ∧ (∀ p ∈ aPairs.erase c, Hit (aOpts p) H') := by
  obtain ⟨B,hB,C,hC,hF,hA⟩ := physical_pairs h
  rw [cnt] at hC
  obtain ⟨i,hi⟩ := index_omitted _ hC
  exact ⟨B,hB,normalize h (comb_subset hB) hF i (hi ▸ hA)⟩

private theorem combos_cons {k : Nat} {xs B : List Mask} {x : Mask} (h : B ∈ combinations k xs) :
    B ∈ combinations k (x::xs) := by
  cases k with
  | zero => simpa [combinations] using h
  | succ k => exact List.mem_append_right _ h

theorem combo_tail {k : Nat} {xs B : List Mask} (h : B ∈ combinations (k+1) xs) :
    B.tail ∈ combinations k xs := by
  induction xs generalizing B with
  | nil => simp [combinations] at h
  | cons a xs ih =>
    rcases List.mem_append.mp h with h|h
    · obtain ⟨C,hC,rfl⟩ := List.mem_map.mp h
      exact combos_cons hC
    · exact combos_cons (ih h)

/-- To exclude (25,2,5), a length-free exclusion for the normalized four-F
    + fourteen-A hit sets suffices; we never delete an actual edge from the
    original graph or assert that a deleted graph retains minimum degree. -/
theorem fano2525_of_four_certificate
    (checked : ∀ B ∈ combinations 4 axes, ∀ c, (c=9 ∨ c=65) → ∀ H : List Mask,
     Coherent 4 H → FanoU2TwoSided.seed ⊆ H →
     (∀ p ∈ B, Hit (fOpts p) H) → (∀ p ∈ aPairs.erase c, Hit (aOpts p) H) → False)
    {H E : List Mask} (h : FanoSemanticRow 25 2 5 H E) : False := by
  obtain ⟨B,hB,H',E',c,hc,row,hf,ha⟩ := physical_one_missing h (by decide)
  have co := coherent_of_semantics row.triples row.linear row.noFour row.residue
  have sub : FanoU2TwoSided.seed ⊆ H' := fun t ht => row.perm.mem_iff.mp (List.mem_append_left _ ht)
  have bt : B.tail ⊆ B := by
    cases B with
    | nil => simp
    | cons _ _ => exact fun x hx => List.mem_cons_of_mem _ hx
  exact checked B.tail (combo_tail hB) c hc H' co sub (fun p hp => hf p (bt hp)) ha

#print axioms normalize
#print axioms physical_one_missing
#print axioms fano2525_of_four_certificate
end ShanDenseSearch.FanoOneMissing
