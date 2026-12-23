import ShanDenseFanoSemanticCensus

namespace ShanDenseSemantics.Fano18Physical

abbrev Profile := Nat × Nat × Nat
abbrev Rows (L : List Profile) : Prop :=
  ∀ m u w, (m,u,w) ∈ L → ∀ H E, ¬ FanoSemanticRow m u w H E

/-- Exact order of fanoResidual12_literal in ShanDenseFanoPhysical16Checked. -/
def rest12 : List Profile := [(24,2,3),(24,2,4),(24,2,5),(24,2,6),(24,2,7),
  (24,3,5),(24,3,6),(25,2,4),(25,2,5),(25,2,6),(25,2,7),(25,3,6)]
def rest10 : List Profile := [(24,2,3),(24,2,4),(24,2,5),(24,2,6),(24,2,7),
  (24,3,5),(25,2,4),(25,2,5),(25,2,6),(25,2,7)]

theorem exact_erase : (rest12.erase (25,3,6)).erase (24,3,6) = rest10 := by decide +kernel

theorem rest12_of_rows (p24 : ∀ H E, ¬FanoSemanticRow 24 3 6 H E)
    (p25 : ∀ H E, ¬FanoSemanticRow 25 3 6 H E)
    (r : Rows rest10) : Rows rest12 := by
  intro m u w hm H E h
  by_cases eq : (m,u,w) = (25,3,6)
  · simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    exact p25 H E h
  · have h11 := (List.mem_erase_of_ne eq).mpr hm
    by_cases eq' : (m,u,w) = (24,3,6)
    · simp only [Prod.mk.injEq] at eq'
      obtain ⟨rfl,rfl,rfl⟩ := eq'
      exact p24 H E h
    · have h10 := (List.mem_erase_of_ne eq').mpr h11
      rw [exact_erase] at h10
      exact r m u w h10 H E h

/-- Plug into any old interface consuming exactly the twelve physical rows. -/
theorem lift {Goal : Prop} (old : Rows rest12 → Goal)
    (p24 : ∀ H E, ¬FanoSemanticRow 24 3 6 H E)
    (p25 : ∀ H E, ¬FanoSemanticRow 25 3 6 H E)
    (r : Rows rest10) : Goal := old (rest12_of_rows p24 p25 r)

/-- The already audited sixteen profiles as a literal, independent of generated numeral module names. -/
def old16 : List Profile := [(24,2,8),(25,2,8),(24,3,7),(25,3,7),
  (24,2,9),(24,3,8),(24,3,9),(24,4,7),(24,4,8),(24,4,9),(24,5,9),
  (25,2,9),(25,3,8),(25,3,9),(25,4,8),(25,4,9)]

theorem census : (old16 ++ rest12).Nodup ∧ old16.length = 16 ∧ rest10.length = 10 := by decide +kernel

theorem cover {m u w : Nat} (hm : m = 24 ∨ m = 25) (h0 : 2 ≤ u) (h1 : u ≤ 5)
    (h2 : w ≤ 9) (h3 : m + 2*u ≤ 25+w) : (m,u,w) ∈ old16 ∨ (m,u,w) ∈ rest12 := by
  have hu : u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 := by omega
  rcases hm with rfl | rfl <;> rcases hu with rfl | rfl | rfl | rfl <;>
    simp [old16,rest12] <;> omega

theorem relabelled {H : List Mask} (done : Rows old16)
    (p24 : ∀ H E, ¬FanoSemanticRow 24 3 6 H E)
    (p25 : ∀ H E, ¬FanoSemanticRow 25 3 6 H E) (r : Rows rest10)
    (hm : H.length = 24 ∨ H.length = 25) (p : FanoFourPattern H) (hn : H.Nodup)
    (ht : ∀ t ∈ H, triple t) (hl : Linear H) (hnot : ¬HasFour H)
    (hc : RemainderBound 4 H) (hd : MinDegree H) : False := by
  apply exclude_relabelled_fanoFour_if_semantic_rows _ hm p hn ht hl hnot hc hd
  intro m u w hm' hu hu' hw hw' K E
  rcases cover hm' hu hu' hw hw' with a|a
  · exact done m u w a K E
  · exact rest12_of_rows p24 p25 r m u w a K E

#print axioms census
#print axioms cover
#print axioms relabelled
#print axioms exact_erase
#print axioms rest12_of_rows
#print axioms lift
end ShanDenseSemantics.Fano18Physical
