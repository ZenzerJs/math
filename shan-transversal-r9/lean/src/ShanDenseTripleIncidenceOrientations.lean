import ShanDenseIntersectionComplementTriangles

namespace ShanDenseSemantics.ExactMoment.IncidenceMoment

def tripleSum (F : List Mask) (f : Mask → Mask → Mask → Nat) : Nat :=
  (F.map fun a => (F.map fun b => (F.map fun c => f a b c).sum).sum).sum

theorem tripleSum_congr {F : List Mask} {f g : Mask → Mask → Mask → Nat}
    (h : ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, f a b c = g a b c) :
    tripleSum F f = tripleSum F g := by
  unfold tripleSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  apply congrArg List.sum
  apply List.map_congr_left
  intro b hb
  apply congrArg List.sum
  apply List.map_congr_left
  intro c hc
  exact h a ha b hb c hc

theorem tripleSum_add (F : List Mask) (f g : Mask → Mask → Mask → Nat) :
    tripleSum F (fun a b c => f a b c + g a b c) = tripleSum F f + tripleSum F g := by
  simp only [tripleSum,sum_map_add_nat_moment]

theorem tripleSum_swap12 (F : List Mask) (f : Mask → Mask → Mask → Nat) :
    tripleSum F (fun a b c => f b a c) = tripleSum F f := by
  unfold tripleSum
  exact sum_map_transpose_nat_moment F F (fun a b => (F.map fun c => f b a c).sum)

theorem tripleSum_swap23 (F : List Mask) (f : Mask → Mask → Mask → Nat) :
    tripleSum F (fun a b c => f a c b) = tripleSum F f := by
  unfold tripleSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  exact sum_map_transpose_nat_moment F F (fun b c => f a c b)

theorem tripleSum_rotate (F : List Mask) (f : Mask → Mask → Mask → Nat) :
    tripleSum F (fun a b c => f c a b) = tripleSum F f :=
  (tripleSum_swap23 F (fun a b c => f b a c)).trans (tripleSum_swap12 F f)

def orderedWeight (f : Mask → Mask → Mask → Nat) (a b c : Mask) : Nat :=
  if a ≠ b ∧ a ≠ c ∧ b ≠ c then f a b c else 0

private def halfWeight (f : Mask → Mask → Mask → Nat) (a b c : Mask) : Nat :=
  if a < b ∧ a ≠ c ∧ b ≠ c then f a b c else 0

private def ascWeight (f : Mask → Mask → Mask → Nat) (a b c : Mask) : Nat :=
  if a < b ∧ b < c then f a b c else 0

private theorem ord_split (f : Mask → Mask → Mask → Nat)
    (sym12 : ∀ a b c, f b a c = f a b c) (a b c : Nat) :
    orderedWeight f a b c = halfWeight f a b c + halfWeight f b a c := by
  rcases Nat.lt_trichotomy a b with hab | he | hba
  · have hne : a ≠ b := by omega
    have hnot : ¬ b < a := by omega
    simp [orderedWeight,halfWeight,hab,hne,hnot]
  · subst b
    simp [orderedWeight,halfWeight]
  · have hne : a ≠ b := by omega
    have hnot : ¬ a < b := by omega
    simp [orderedWeight,halfWeight,hba,hne,hnot,sym12 a b c,and_comm]

private theorem half_split (f : Mask → Mask → Mask → Nat)
    (sym12 : ∀ a b c, f b a c = f a b c) (sym23 : ∀ a b c, f a c b = f a b c)
    (a b c : Nat) :
    halfWeight f a b c = ascWeight f c a b + ascWeight f a c b + ascWeight f a b c := by
  by_cases hab : a < b
  · by_cases hac : a = c
    · subst c
      have hba : ¬ b < a := by omega
      simp [halfWeight,ascWeight,hab,hba]
    · by_cases hbc : b = c
      · subst c
        have hba : ¬ b < a := by omega
        simp [halfWeight,ascWeight,hab,hba]
      · by_cases hca : c < a
        · have hac' : ¬ a < c := by omega
          have hbc' : ¬ b < c := by omega
          have hc : f c a b = f a b c := (sym12 a c b).trans (sym23 a b c)
          simp [halfWeight,ascWeight,hab,hac,hbc,hca,hac',hbc',hc]
        · have hac' : a < c := by omega
          by_cases hcb : c < b
          · have hbc' : ¬ b < c := by omega
            simp [halfWeight,ascWeight,hab,hac,hbc,hca,hac',hcb,hbc',sym23 a b c]
          · have hbc' : b < c := by omega
            simp [halfWeight,ascWeight,hab,hac,hbc,hca,hac',hcb,hbc']
  · by_cases hac' : a < c
    · have hcb : ¬ c < b := by omega
      simp [halfWeight,ascWeight,hab,hac',hcb]
    · simp [halfWeight,ascWeight,hab,hac']

private theorem sum_flatMap {α : Type} (L : List α) (g : α → List Nat) :
    (L.flatMap g).sum = (L.map (fun x => (g x).sum)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [List.flatMap_cons,List.sum_append,ih]

private theorem oriented_sum_eq_tripleSum (F : List Mask) (f : Mask → Mask → Mask → Nat) :
    ((increasingEdgeTriples F).map (fun p => f p.1 p.2.1 p.2.2)).sum =
      tripleSum F (ascWeight f) := by
  unfold increasingEdgeTriples tripleSum
  simp only [List.map_flatMap,sum_flatMap,List.map_map,Function.comp_apply,
    sum_filter_if_nat_moment,Bool.and_eq_true,decide_eq_true_eq,ascWeight]

/-- Any symmetric weight on the ordered, pairwise-distinct triples counts
    every increasing triple exactly six times. -/
theorem ordered_sum_eq_six_increasing (F : List Mask) (f : Mask → Mask → Mask → Nat)
    (sym12 : ∀ a b c, f b a c = f a b c) (sym23 : ∀ a b c, f a c b = f a b c) :
    tripleSum F (orderedWeight f) =
      6 * ((increasingEdgeTriples F).map (fun p => f p.1 p.2.1 p.2.2)).sum := by
  rw [oriented_sum_eq_tripleSum]
  have ho : tripleSum F (orderedWeight f) =
      tripleSum F (fun a b c => halfWeight f a b c + halfWeight f b a c) := by
    apply tripleSum_congr
    intro a ha b hb c hc
    exact ord_split f sym12 a b c
  have hh : tripleSum F (halfWeight f) =
      tripleSum F (fun a b c => ascWeight f c a b + ascWeight f a c b + ascWeight f a b c) := by
    apply tripleSum_congr
    intro a ha b hb c hc
    exact half_split f sym12 sym23 a b c
  rw [ho,tripleSum_add,tripleSum_swap12 F (halfWeight f),hh]
  simp only [tripleSum_add,tripleSum_rotate F (ascWeight f),tripleSum_swap23 F (ascWeight f)]
  omega

#print axioms ordered_sum_eq_six_increasing
end ShanDenseSemantics.ExactMoment.IncidenceMoment

