import ShanDenseFanoCut

namespace ShanDenseSearch
open ShanDenseSemantics (Label vertexMask support)

def axis2449 (p : Fin 4) (i : Label) : Label :=
  let tables : List (List Label) :=
    [[0,1,2,3,4,5], [1,0,2,4,3,5], [3,4,5,0,1,2], [4,3,5,1,0,2]]
  if i.val < 6 then
    (((tables[p.val]?).getD [])[i.val]?).getD i
  else i

def axisEncode : List Label → Mask
  | [] => 0
  | i::is => vertexMask i.val ||| axisEncode is

def axisMask (p : Fin 4) (t : Mask) : Mask :=
  axisEncode ((support t).map (axis2449 p))

def seed2449 : List Mask := aSeed 4 ++ fanoSeed

set_option maxHeartbeats 0 in
theorem axis2449_injective : ∀ p : Fin 4, Function.Injective (axis2449 p) := by
  change ∀ p : Fin 4, ∀ i j : Label, axis2449 p i = axis2449 p j → i = j
  decide +kernel

set_option maxHeartbeats 0 in
theorem axis2449_surjective : ∀ p : Fin 4, Function.Surjective (axis2449 p) := by
  change ∀ p : Fin 4, ∀ j : Label, ∃ i : Label, axis2449 p i = j
  decide +kernel

theorem axis2449_preserves_A : ∀ p : Fin 4, ∀ i : Label,
    (axis2449 p i).val < 7 ↔ i.val < 7 := by decide +kernel

theorem axis2449_seed_perm : ∀ p : Fin 4,
    (seed2449.map (axisMask p)).isPerm seed2449 = true := by decide +kernel

def firstOwners : List Mask :=
  let slots := slotFamily seed2449 (List.range 7) ((List.range 7).map (· + 7))
  (slots.head!.2).filter (admissible 4 seed2449)

theorem firstOwners_val : firstOwners = [2305,2306,2308,2312,2320,2336] := by
  decide +kernel

theorem first_owner_orbits_fin : ∀ j : Fin 6, ∃ p : Fin 4,
    axisMask p (2304 ||| (1 <<< j.val)) = 2305 ∨
    axisMask p (2304 ||| (1 <<< j.val)) = 2308 := by decide +kernel

theorem first_owner_orbits :
    ∀ t ∈ firstOwners, ∃ p : Fin 4, axisMask p t = 2305 ∨ axisMask p t = 2308 := by
  intro t ht
  rw [firstOwners_val] at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with h|h|h|h|h|h <;> subst t
  · exact first_owner_orbits_fin 0
  · exact first_owner_orbits_fin 1
  · exact first_owner_orbits_fin 2
  · exact first_owner_orbits_fin 3
  · exact first_owner_orbits_fin 4
  · exact first_owner_orbits_fin 5

#print axioms axis2449_injective
#print axioms axis2449_surjective
#print axioms axis2449_preserves_A
#print axioms axis2449_seed_perm
#print axioms firstOwners_val
#print axioms first_owner_orbits
end ShanDenseSearch

