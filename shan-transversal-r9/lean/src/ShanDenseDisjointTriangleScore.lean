import ShanDenseDisjointMoment

namespace ShanDenseSemantics
namespace ExactMoment

/-- Count each unordered disjoint triple by its unique increasing mask order.
    For a nodup F, this counts sets of three distinct hyperedges. -/
def pairwiseDisjointB (a b c : Mask) : Bool :=
  disjointB a b && disjointB a c && disjointB b c

def increasingTripleB (a b c : Mask) : Bool :=
  decide (a < b) && decide (b < c) && pairwiseDisjointB a b c

def unorderedDisjointTriples (F : List Mask) : List (Mask × Mask × Mask) :=
  F.flatMap fun a => F.flatMap fun b =>
    (F.filter (increasingTripleB a b)).map (fun c => (a,b,c))

theorem mem_unorderedDisjointTriples {F : List Mask} {a b c : Mask} :
    (a,b,c) ∈ unorderedDisjointTriples F ↔
      a ∈ F ∧ b ∈ F ∧ c ∈ F ∧ a < b ∧ b < c ∧
        disjoint a b ∧ disjoint a c ∧ disjoint b c := by
  unfold unorderedDisjointTriples
  constructor
  · intro h
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp h
    obtain ⟨y,hy,h⟩ := List.mem_flatMap.mp h
    obtain ⟨z,hz,he⟩ := List.mem_map.mp h
    rcases he with ⟨⟩
    obtain ⟨hz,hp⟩ := List.mem_filter.mp hz
    simp only [increasingTripleB,pairwiseDisjointB,Bool.and_eq_true,
      decide_eq_true_eq,disjointB_eq_true] at hp
    exact ⟨hx,hy,hz,hp.1.1,hp.1.2,hp.2.1.1,hp.2.1.2,hp.2.2⟩
  · rintro ⟨ha,hb,hc,hab,hbc,hdab,hdac,hdbc⟩
    apply List.mem_flatMap.mpr
    refine ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,List.mem_map.mpr ⟨c,?_,rfl⟩⟩⟩
    refine List.mem_filter.mpr ⟨hc,?_⟩
    simp [increasingTripleB,pairwiseDisjointB,hab,hbc,disjointB_eq_true,hdab,hdac,hdbc]

private theorem finite_fibers_nodup {α β : Type} {L : List α} {g : α → List β}
    (hN : L.Nodup) (hG : ∀ a ∈ L, (g a).Nodup)
    (hD : ∀ a ∈ L, ∀ b ∈ L, ∀ x ∈ g a, x ∈ g b → a = b) :
    (L.flatMap g).Nodup := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨hNot,hn⟩ := List.nodup_cons.mp hN
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨hG a List.mem_cons_self,ih hn (fun b hb => hG b (List.mem_cons_of_mem _ hb))
      (fun b hb c hc x hx hy => hD b (List.mem_cons_of_mem _ hb)
        c (List.mem_cons_of_mem _ hc) x hx hy),?_⟩
    intro x hx y hy he
    subst y
    obtain ⟨b,hb,hx'⟩ := List.mem_flatMap.mp hy
    have hab := hD a List.mem_cons_self b (List.mem_cons_of_mem _ hb) x hx hx'
    exact hNot (hab.symm ▸ hb)

theorem unorderedDisjointTriples_nodup {F : List Mask} (hN : F.Nodup) :
    (unorderedDisjointTriples F).Nodup := by
  unfold unorderedDisjointTriples
  apply finite_fibers_nodup hN
  · intro a ha
    apply finite_fibers_nodup hN
    · intro b hb
      have hf := hN.filter (increasingTripleB a b)
      apply List.pairwise_map.mpr
      exact hf.imp (fun hne he => hne (congrArg (fun p : Mask × Mask × Mask => p.2.2) he))
    · intro b hb c hc p hp hq
      obtain ⟨x,hx,he⟩ := List.mem_map.mp hp
      obtain ⟨y,hy,hf⟩ := List.mem_map.mp hq
      exact congrArg (fun p : Mask × Mask × Mask => p.2.1) (he.trans hf.symm)
  · intro a ha b hb p hp hq
    obtain ⟨x,hx,hp'⟩ := List.mem_flatMap.mp hp
    obtain ⟨y,hy,hq'⟩ := List.mem_flatMap.mp hq
    obtain ⟨c,hc,he⟩ := List.mem_map.mp hp'
    obtain ⟨d,hd,hf⟩ := List.mem_map.mp hq'
    exact congrArg (fun p : Mask × Mask × Mask => p.1) (he.trans hf.symm)

private theorem dB_comm (a b : Mask) : disjointB a b = disjointB b a := by
  simp [disjointB,Nat.and_comm]

private theorem d3_rotate (a b c : Mask) :
    pairwiseDisjointB c a b = pairwiseDisjointB a b c := by
  unfold pairwiseDisjointB
  rw [dB_comm c a,dB_comm c b]
  cases disjointB a b <;> cases disjointB a c <;> cases disjointB b c <;> rfl

private theorem d3_swap_last (a b c : Mask) :
    pairwiseDisjointB a c b = pairwiseDisjointB a b c := by
  unfold pairwiseDisjointB
  rw [dB_comm c b]
  cases disjointB a b <;> cases disjointB a c <;> cases disjointB b c <;> rfl

private def tripleSum (F : List Mask) (f : Mask → Mask → Mask → Nat) : Nat :=
  (F.map fun a => (F.map fun b => (F.map fun c => f a b c).sum).sum).sum

private theorem tripleSum_congr {F : List Mask} {f g : Mask → Mask → Mask → Nat}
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

private theorem tripleSum_add (F : List Mask) (f g : Mask → Mask → Mask → Nat) :
    tripleSum F (fun a b c => f a b c + g a b c) = tripleSum F f + tripleSum F g := by
  simp only [tripleSum,sum_map_add_nat_moment]

private theorem tripleSum_swap12 (F : List Mask) (f : Mask → Mask → Mask → Nat) :
    tripleSum F (fun a b c => f b a c) = tripleSum F f := by
  unfold tripleSum
  exact sum_map_transpose_nat_moment F F (fun a b => (F.map fun c => f b a c).sum)

private theorem tripleSum_swap23 (F : List Mask) (f : Mask → Mask → Mask → Nat) :
    tripleSum F (fun a b c => f a c b) = tripleSum F f := by
  unfold tripleSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  exact sum_map_transpose_nat_moment F F (fun b c => f a c b)

private theorem tripleSum_rotate (F : List Mask) (f : Mask → Mask → Mask → Nat) :
    tripleSum F (fun a b c => f c a b) = tripleSum F f :=
  (tripleSum_swap23 F (fun a b c => f b a c)).trans (tripleSum_swap12 F f)

private def sortedHit (a b c : Mask) : Nat :=
  if increasingTripleB a b c then 1 else 0

private def pairThirdHit (a b c : Mask) : Nat :=
  if decide (a < b) && disjointB a b then
    if disjointB a c && disjointB b c then 1 else 0
  else 0

private theorem pairThirdHit_eq (a b c : Mask) :
    pairThirdHit a b c = if decide (a < b) && pairwiseDisjointB a b c then 1 else 0 := by
  unfold pairThirdHit pairwiseDisjointB
  cases decide (a < b) <;>
    cases disjointB a b <;> cases disjointB a c <;> cases disjointB b c <;> rfl

private theorem pairThirdHit_split {a b c : Nat} (ha : a ≠ 0) (hb : b ≠ 0) :
    pairThirdHit a b c = sortedHit c a b + sortedHit a c b + sortedHit a b c := by
  rw [pairThirdHit_eq]
  simp only [sortedHit,increasingTripleB,d3_rotate a b c,d3_swap_last a b c]
  by_cases hp : pairwiseDisjointB a b c = true
  · have hpair : (disjointB a b && disjointB a c) = true ∧ disjointB b c = true :=
      Bool.and_eq_true_iff.mp hp
    have hac : disjoint a c := disjointB_eq_true.mp (Bool.and_eq_true_iff.mp hpair.1).2
    have hbc : disjoint b c := disjointB_eq_true.mp hpair.2
    have hnac : a ≠ c := by
      intro h; subst c; exact not_disjoint_self ha hac
    have hnbc : b ≠ c := by
      intro h; subst c; exact not_disjoint_self hb hbc
    by_cases hab : a < b
    · by_cases hca : c < a
      · have hcb : c < b := by omega
        have hac' : ¬ a < c := by omega
        have hbc' : ¬ b < c := by omega
        simp [hp,hab,hca,hcb,hac',hbc']
      · have hac' : a < c := by omega
        by_cases hcb : c < b
        · have hbc' : ¬ b < c := by omega
          simp [hp,hab,hca,hcb,hac',hbc']
        · have hbc' : b < c := by omega
          simp [hp,hab,hca,hcb,hac',hbc']
    · have h : ¬ (a < c ∧ c < b) := by omega
      by_cases hac' : a < c
      · have hcb : ¬ c < b := by omega
        simp [hp,hab,hac',hcb]
      · simp [hp,hab,hac']
  · have hp' : pairwiseDisjointB a b c = false := Bool.eq_false_iff.mpr hp
    simp [hp']

private theorem sum_zero_nat {α : Type} (L : List α) :
    (L.map (fun _ => (0 : Nat))).sum = 0 := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [ih]

private theorem sum_flatMap_nat {α : Type} (L : List α) (f : α → List Nat) :
    (L.flatMap f).sum = (L.map (fun x => (f x).sum)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [List.flatMap_cons,List.sum_append,ih]

private theorem pairResidueMass_eq_tripleSum (F : List Mask) :
    ((disjointPairs F).map (fun p => (residue F p.1 p.2).length)).sum =
      tripleSum F pairThirdHit := by
  unfold disjointPairs tripleSum
  rw [List.map_flatMap,sum_flatMap_nat]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  simp only [List.map_map,Function.comp_apply,sum_filter_if_nat_moment]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b hb
  cases h : decide (a < b) && disjointB a b with
  | false => simp [pairThirdHit,h,sum_zero_nat]
  | true =>
    simp only [pairThirdHit,h,ite_true,sum_weighted_bools,Nat.one_mul,residue,
      List.countP_eq_length_filter]

private theorem unorderedDisjointTriples_length_eq_tripleSum (F : List Mask) :
    (unorderedDisjointTriples F).length = tripleSum F sortedHit := by
  unfold unorderedDisjointTriples tripleSum
  simp only [List.length_flatMap,List.length_map,sortedHit,sum_weighted_bools,Nat.one_mul,
    List.countP_eq_length_filter]

theorem pairResidueMass_eq_three_disjointTriples (F : List Mask)
    (htr : ∀ t ∈ F, triple t) :
    ((disjointPairs F).map (fun p => (residue F p.1 p.2).length)).sum =
      3 * (unorderedDisjointTriples F).length := by
  rw [pairResidueMass_eq_tripleSum,unorderedDisjointTriples_length_eq_tripleSum]
  have hsplit : tripleSum F pairThirdHit =
      tripleSum F (fun a b c => sortedHit c a b + sortedHit a c b + sortedHit a b c) := by
    apply tripleSum_congr
    intro a ha b hb c hc
    exact pairThirdHit_split (triple_nonzero (htr a ha)) (triple_nonzero (htr b hb))
  rw [hsplit,tripleSum_add,tripleSum_add,tripleSum_rotate,tripleSum_swap23]
  omega

private theorem map_sum_nat_as_int {α : Type} (L : List α) (f : α → Nat) :
    (L.map (fun x => (f x : Int))).sum = ((L.map f).sum : Int) := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [ih,Int.natCast_add]

/-- First signed-counting bridge on the actual list of triples.
    The subtraction is in Int, not truncated natural subtraction. -/
theorem twice_remainderScore_eq_six_disjointTriangle_defect (F : List Mask)
    (htr : ∀ t ∈ F, triple t) :
    2 * remainderScore F =
       6 * ((unorderedDisjointTriples F).length - (disjointPairs F).length : Int) := by
  unfold remainderScore
  rw [map_sum_nat_as_int,pairResidueMass_eq_three_disjointTriples F htr]
  omega

#print axioms mem_unorderedDisjointTriples
#print axioms unorderedDisjointTriples_nodup
#print axioms pairResidueMass_eq_three_disjointTriples
#print axioms twice_remainderScore_eq_six_disjointTriangle_defect
end ExactMoment
end ShanDenseSemantics

