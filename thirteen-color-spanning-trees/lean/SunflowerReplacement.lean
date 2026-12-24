import Std

namespace SunflowerReplacement

def replacement {α : Type} (core : List α) (chosen : List α → Bool)
    (sig : List α) : List α :=
  if chosen sig then core else sig

def intersection {α : Type} (a b : List α) : Prop :=
  ∃ x, x ∈ a ∧ x ∈ b

theorem replacement_subset {α : Type} (core sig : List α)
    (chosen : List α → Bool) (h : chosen sig = true → core ⊆ sig) :
    replacement core chosen sig ⊆ sig := by
  unfold replacement
  split
  · exact h ‹_›
  · exact List.Subset.refl _

/-- Pairwise signature intersection survives replacement of chosen
signatures by a common core meeting every original signature.
The chosen signatures also contain the core (subset lemma above). -/
theorem replacement_intersects {α : Type}
    (core a b : List α) (chosen : List α → Bool)
    (hab : intersection a b) (ha : intersection core a)
    (hb : intersection core b) :
    intersection (replacement core chosen a) (replacement core chosen b) := by
  unfold replacement
  split <;> split
  · obtain ⟨x,hx,_⟩ := ha
    exact ⟨x,hx,hx⟩
  · exact hb
  · obtain ⟨x,hx,hxa⟩ := ha
    exact ⟨x,hxa,hx⟩
  · exact hab

/-- All signatures in a finite vertex list remain mutually intersecting,
including equal signatures. -/
theorem replacement_all_intersections {α : Type}
    (core : List α) (chosen : List α → Bool) (sigs : List (List α))
    (hpair : ∀ a, a ∈ sigs → ∀ b, b ∈ sigs → intersection a b)
    (hcore : ∀ a, a ∈ sigs → intersection core a) :
    ∀ a, a ∈ sigs.map (replacement core chosen) →
      ∀ b, b ∈ sigs.map (replacement core chosen) → intersection a b := by
  intro a ha b hb
  obtain ⟨a0,ha0,rfl⟩ := List.mem_map.mp ha
  obtain ⟨b0,hb0,rfl⟩ := List.mem_map.mp hb
  exact replacement_intersects core a0 b0 chosen (hpair a0 ha0 b0 hb0)
    (hcore a0 ha0) (hcore b0 hb0)

/-- Number of signature occurrences containing the given label.
Repeated vertex signatures contribute separately; repeated copies
of a label inside the same signature do not. -/
def incidence {α : Type} [DecidableEq α] (label : α)
    (sigs : List (List α)) : Nat :=
  match sigs with
  | [] => 0
  | a :: rest => (if label ∈ a then 1 else 0) + incidence label rest

theorem replacement_incidence_le {α : Type} [DecidableEq α]
    (core : List α) (chosen : List α → Bool) (sigs : List (List α))
    (hsub : ∀ a, a ∈ sigs → chosen a = true → core ⊆ a)
    (label : α) :
    incidence label (sigs.map (replacement core chosen)) ≤ incidence label sigs := by
  induction sigs with
  | nil => exact Nat.le_refl _
  | cons a rest ih =>
      have hs := replacement_subset core a chosen (hsub a (by simp))
      have hle := ih (fun b hb => hsub b (List.mem_cons.mpr (Or.inr hb)))
      have hhead : (if label ∈ replacement core chosen a then 1 else 0) ≤
          (if label ∈ a then 1 else 0) := by
        split
        · have h : label ∈ a := hs ‹_›
          simp [h]
        · split <;> omega
      change (if label ∈ replacement core chosen a then 1 else 0) +
           incidence label (rest.map (replacement core chosen)) ≤
           (if label ∈ a then 1 else 0) + incidence label rest
      exact Nat.add_le_add hhead hle

/-- A label of incidence m contributes max(m−1,0) to the rank
of its clique. Nat subtraction implements the maximum, including
zero-incidence and singleton labels. -/
def rankSum {α : Type} [DecidableEq α]
    (labels : List α) (sigs : List (List α)) : Nat :=
  match labels with
  | [] => 0
  | l :: rest => (incidence l sigs - 1) + rankSum rest sigs

/-- Replacement cannot increase the sum of clique ranks across any
fixed list of labels (in particular the distinct labels of a color).
Labels disappearing entirely contribute zero. -/
theorem replacement_rank_nonincrease {α : Type} [DecidableEq α]
    (core : List α) (chosen : List α → Bool) (sigs : List (List α))
    (hsub : ∀ a, a ∈ sigs → chosen a = true → core ⊆ a)
    (labels : List α) :
    rankSum labels (sigs.map (replacement core chosen)) ≤ rankSum labels sigs := by
  induction labels with
  | nil => exact Nat.le_refl _
  | cons l rest ih =>
      have hle := replacement_incidence_le core chosen sigs hsub l
      change (incidence l (sigs.map (replacement core chosen)) - 1) +
          rankSum rest (sigs.map (replacement core chosen)) ≤
          (incidence l sigs - 1) + rankSum rest sigs
      omega

#print axioms replacement_subset
#print axioms replacement_all_intersections
#print axioms replacement_incidence_le
#print axioms replacement_rank_nonincrease

end SunflowerReplacement
