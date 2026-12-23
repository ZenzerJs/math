import Std

/-!
# Eventual exact affine periodicity of the Caro–Yuster extremum
Open Math Lab · private working proof · 16 December 2026
Run: lean --trust=0 CaroYusterExact.lean    (Lean 4.37.0, Std only)

Final theorem: CaroYuster.periodicity_with_slope. For all k ≥ r+1, r ≥ 2,
there are P,D,N with P,D positive and N ≥ r such that, for every n ≥ N,

    f (n+P) k r = f n k r + D.
 
The exact ratio z = (P−rD)/P is checked by rational lower cuts.

The proof formalizes bounded error, proxy recoloring, extension without
component mergers, integer plans, Dickson finiteness, a single denominator
and stabilization. It does not assume a profile, linear program, periodicity
theorem about coloring problems, or an external asymptotic estimate.
No assertion of priority or computable minimal period is made.
The embedded earlier bounded-error proof has its own standalone file.
-/
/-!
# Caro–Yuster: uniform two-sided bounded error
Open Math Lab · private working proof, 2026-12-16.

Run: lean --trust=0 CaroYusterBoundedError.lean
Tested with Lean 4.37.0. This file imports only Std.

For 2 ≤ r ≤ n and k ≥ r+1, the final theorem CaroYuster.bounded_error
formalizes the following inequalities by way of rational lower cuts:

    z ≤ r/(r+1),
    (1-z)n/r - k*2^k ≤ f(n,k,r) ≤ (1-z)n/r + B(k,k),

where B(k,k) = 1+k+...+k^k. These are intentionally not the sharp constants.
No real analysis or existing lower asymptotic is used in the proof.

Definitions and proof map:
  * Edge, Admissible, Active, Reach, Component: finite hypergraph semantics.
  * representatives, bounded_core, packing, recolor, upper: finite upper bound.
  * Achievable, Forced, f, q, z: extremal quantities; f_spec, q_spec, q_attained.
  * f_upper_per_order, f_upper: normalized upper bound.
  * round_types, Grid, grid_achievable, obstruction: cyclic block construction.
  * f_lower_per_order, f_lower: normalized lower bound.
  * q_gap, z_gap, bounded_error: nonvanishing leading coefficient and conclusion.

This is a formal correctness result, not an assessment of bibliographic priority.
-/
/-!
Bounded representatives and the Caro–Yuster upper bound.
Standalone Lean 4.37.0, no Mathlib. The constant used here is
1 + k + ... + k^k, not the sharper set-pairs constant.
-/
namespace CaroYuster
universe u v w
variable {V : Type u} {L : Type v} {C : Type w}

/-- Size bound for a branching construction with test length at most d. -/
def B (k : Nat) : Nat → Nat
  | 0 => 1
  | d+1 => 1 + k * B k d

def Miss (s y : List L) : Prop := ∀ x, x ∈ y → x ∉ s

theorem flat_bound (s : List L) (f : L → List V) (m : Nat)
    (h : ∀ x, (f x).length ≤ m) : (s.flatMap f).length ≤ s.length * m := by
  induction s with
  | nil => simp
  | cons a s ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add ih (h a)

/-- Every disjointness query of bounded length is answered inside a bounded list.
No finiteness, distinctness or intersection assumptions are needed. -/
theorem representatives (S : V → List L) (k : Nat) (rank : ∀ v, (S v).length ≤ k)
    (d : Nat) (good : V → Prop) :
    ∃ A : List V, A.length ≤ B k d ∧ (∀ v ∈ A, good v) ∧
      ∀ Y : List L, Y.length ≤ d → (∃ v, good v ∧ Miss (S v) Y) →
        ∃ v ∈ A, Miss (S v) Y := by
  classical
  induction d generalizing good with
  | zero =>
    by_cases h : ∃ v, good v
    · obtain ⟨v,hv⟩ := h
      refine ⟨[v], Nat.le_refl _, by simpa using hv, ?_⟩
      intro Y hy _
      have hnil : Y = [] := List.length_eq_zero_iff.mp (by omega)
      subst Y
      exact ⟨v,by simp,by simp [Miss]⟩
    · refine ⟨[], Nat.zero_le _, by simp, ?_⟩
      rintro Y _ ⟨v,hv,_⟩
      exact False.elim (h ⟨v,hv⟩)
  | succ d ih =>
    by_cases h : ∃ v, good v
    · obtain ⟨v,hv⟩ := h
      let P (x : L) (u : V) := good u ∧ x ∉ S u
      let f (x : L) := Classical.choose (ih (P x))
      have hf (x : L) := Classical.choose_spec (ih (P x))
      refine ⟨v :: (S v).flatMap f, ?_, ?_, ?_⟩
      · rw [List.length_cons, B, Nat.add_comm]
        exact Nat.add_le_add (Nat.le_refl _) (Nat.le_trans (flat_bound (S v) f (B k d)
          (fun x => (hf x).1)) (Nat.mul_le_mul_right _ (rank v)))
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hv
        · obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp hw
          exact ((hf x).2.1 w hx).1
      · rintro Y hy ⟨u,hu,mu⟩
        by_cases hit : ∃ x ∈ Y, x ∈ S v
        · obtain ⟨x,xy,xv⟩ := hit
          have ht : (Y.erase x).length ≤ d := by rw [List.length_erase_of_mem xy]; omega
          have m : Miss (S u) (Y.erase x) :=
            fun y hy' => mu y (List.mem_of_mem_erase hy')
          obtain ⟨w,hw,mw⟩ := (hf x).2.2 (Y.erase x) ht ⟨u,⟨hu,mu x xy⟩,m⟩
          refine ⟨w,List.mem_cons.mpr (.inr (List.mem_flatMap.mpr ⟨x,xv,hw⟩)),?_⟩
          intro y yy
          by_cases e : y = x
          · subst y; exact ((hf x).2.1 w hw).2
          · exact mw y ((List.mem_erase_of_ne e).mpr yy)
        · exact ⟨v, by simp, fun y yy yv => hit ⟨y,yy,yv⟩⟩
    · refine ⟨[], Nat.zero_le _, by simp, ?_⟩
      rintro Y _ ⟨v,hv,_⟩
      exact False.elim (h ⟨v,hv⟩)

def Shared (S : V → List L) (e : List V) (a : L) := ∀ v ∈ e, a ∈ S v

/-- For r ≥ 2, all r-wise intersections (repeats allowed) are hit by labels
from a boundedly small set of representatives. -/
theorem bounded_core (S : V → List L) (k r : Nat) (hr : 2 ≤ r)
    (rank : ∀ v, (S v).length ≤ k)
    (meet : ∀ e : List V, e.length = r → ∃ a, Shared S e a) :
    ∃ A : List V, A.length ≤ B k k ∧ ∀ e : List V, e.length = r →
      ∃ a ∈ A.flatMap S, Shared S e a := by
  classical
  obtain ⟨A,ha,_,rep⟩ := representatives S k rank k (fun _ => True)
  refine ⟨A,ha,?_⟩
  rintro (_ | ⟨v, _ | ⟨w,t⟩⟩) he
  · simp at he; omega
  · simp at he; omega
  let H := A.flatMap S
  let p : L → Bool := fun a => decide (a ∈ H ∧ Shared S (w::t) a)
  let Y := (S w).filter p
  have hy : Y.length ≤ k := Nat.le_trans (List.length_filter_le _ _) (rank w)
  apply Classical.byContradiction; intro bad
  have mv : Miss (S v) Y := by
    intro a ay av
    have ht : a ∈ H ∧ Shared S (w::t) a := of_decide_eq_true (List.mem_filter.mp ay).2
    apply bad
    refine ⟨a,ht.1,?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact av
    · exact ht.2 u hu
  obtain ⟨u,hu,mu⟩ := rep Y hy ⟨v,trivial,mv⟩
  obtain ⟨a,ha'⟩ := meet (u::w::t) he
  have au := ha' u (by simp)
  have aw := ha' w (by simp)
  have ah : a ∈ H := List.mem_flatMap.mpr ⟨u,hu,au⟩
  have atail : Shared S (w::t) a := fun b hb => ha' b (List.mem_cons.mpr (.inr hb))
  exact mu a (List.mem_filter.mpr ⟨aw,decide_eq_true ⟨ah,atail⟩⟩) au

#print axioms representatives
#print axioms bounded_core

/- Finite set operations, with list enumerations to stay within Std. -/
theorem subset_length {s t : List V} (nd : s.Nodup) (sub : s ⊆ t) :
    s.length ≤ t.length := by
  classical
  induction s generalizing t with
  | nil => exact Nat.zero_le _
  | cons x s ih =>
    have hx : x ∈ t := sub (by simp)
    obtain ⟨hn,hs⟩ := List.nodup_cons.mp nd
    have ht : s ⊆ t.erase x := by
      intro y hy
      have ne : y ≠ x := by intro h; subst y; exact hn hy
      exact (List.mem_erase_of_ne ne).mpr (sub (by simp [hy]))
    have hl := ih hs ht
    have hlen : 0 < t.length := List.length_pos_of_mem hx
    rw [List.length_erase_of_mem hx] at hl
    simp only [List.length_cons]; omega

theorem thin (s : List V) : ∃ t : List V, t.Nodup ∧ s ⊆ t ∧ t.length ≤ s.length := by
  classical
  induction s with
  | nil => exact ⟨[],by simp,List.Subset.refl _,Nat.le_refl _⟩
  | cons a s ih =>
    obtain ⟨t,nd,h,h'⟩ := ih
    by_cases ha : a ∈ t
    · refine ⟨t,nd,?_,by simp only [List.length_cons]; omega⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ha
      · exact h hv
    · refine ⟨a::t,List.nodup_cons.mpr ⟨ha,nd⟩,?_,Nat.succ_le_succ h'⟩
      intro v hv
      exact List.mem_cons.mpr ((List.mem_cons.mp hv).imp_right (fun hv' => h hv'))

/-- An edge is a list of r distinct vertices. Admissible colorings
are invariant under changing the order of this list. -/
abbrev Edge (V : Type u) (r : Nat) := {e : List V // e.length = r ∧ e.Nodup}
variable {r : Nat}
def Admissible (col : Edge V r → C) :=
  ∀ e f, (∀ v, v ∈ e.val ↔ v ∈ f.val) → col e = col f

theorem extend (vs : List V) (nd : vs.Nodup) (hn : r ≤ vs.length)
    (s : List V) (hs : s.length ≤ r) :
    ∃ e : Edge V r, s ⊆ e.val := by
  classical
  suffices aux : ∀ d : Nat, ∀ t : List V, t.Nodup → t.length + d = r →
      ∃ e : Edge V r, t ⊆ e.val by
    obtain ⟨t,ht,sub,le⟩ := thin s
    obtain ⟨e,he⟩ := aux (r - t.length) t ht (by omega)
    exact ⟨e,sub.trans he⟩
  intro d
  induction d with
  | zero =>
    intro t ht h
    exact ⟨⟨t,h,ht⟩,List.Subset.refl _⟩
  | succ d ih =>
    intro t ht h
    have fresh : ∃ x : V, x ∉ t := by
      apply Classical.byContradiction; intro bad
      have sub : vs ⊆ t := by
        intro x _
        exact Classical.byContradiction (fun hx => bad ⟨x,hx⟩)
      have := subset_length nd sub
      omega
    obtain ⟨x,hx⟩ := fresh
    obtain ⟨e,he⟩ := ih (x::t) (List.nodup_cons.mpr ⟨hx,ht⟩)
      (by simp only [List.length_cons]; omega)
    exact ⟨e,fun {_} hv => he (List.mem_cons.mpr (.inr hv))⟩

noncomputable def pick (vs : List V) (p : V → Prop) : List V := by
  classical
  exact vs.filter (fun v => decide (p v))

@[simp] theorem mem_pick {vs : List V} {p : V → Prop} {x : V} :
    x ∈ pick vs p ↔ x ∈ vs ∧ p x := by classical simp [pick]

noncomputable def mass (vs : List V) (p : V → Prop) := (pick vs p).length

theorem mass_le (vs : List V) (p : V → Prop) : mass vs p ≤ vs.length :=
  List.length_filter_le _ _

theorem mass_mono (vs : List V) {p q : V → Prop} (h : ∀ v, p v → q v) :
    mass vs p ≤ mass vs q := by
  classical
  induction vs with
  | nil => simp [mass,pick]
  | cons v vs ih =>
    by_cases hp : p v
    · simpa [mass,pick,hp,h v hp] using ih
    · by_cases hq : q v
      · simpa [mass,pick,hp,hq] using Nat.le_succ_of_le ih
      · simpa [mass,pick,hp,hq] using ih

theorem mass_add (vs : List V) (p q : V → Prop) (h : ∀ v, p v → q v → False) :
    mass vs (fun v => p v ∨ q v) = mass vs p + mass vs q := by
  classical
  induction vs with
  | nil => simp [mass,pick]
  | cons v vs ih =>
    by_cases hp : p v
    · have hq : ¬ q v := h v hp
      simp [mass,pick,hp,hq] at ih ⊢
      omega
    · by_cases hq : q v <;> simp [mass,pick,hp,hq] at ih ⊢ <;> omega

def covers (D : List (V → Prop)) (v : V) := ∃ p ∈ D, p v

theorem covers_cons (p : V → Prop) (D : List (V → Prop)) :
    covers (p::D) = fun v => p v ∨ covers D v := by
  funext v; simp [covers]

/-- Packing inequality: disjoint pieces of size at least r either consume a
representative or use r vertices outside T. The list A may contain duplicates. -/
theorem packing (vs A : List V) (T : V → Prop) (D : List (V → Prop))
    (nd : D.Nodup)
    (unique : ∀ p ∈ D, ∀ q ∈ D, ∀ v, p v → q v → p = q)
    (large : ∀ p ∈ D, r ≤ mass vs p)
    (hit : ∀ p ∈ D, ∀ v, p v → T v → ∃ a ∈ A, p a) :
    r * D.length + mass vs T ≤
      mass vs (fun v => T v ∨ covers D v) + r * mass A (covers D) := by
  classical
  induction D with
  | nil => simp [covers,mass,pick]
  | cons p D ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp nd
    have hp : p ∈ p::D := by simp
    have lift : ∀ q ∈ D, q ∈ p::D := fun q hq => List.mem_cons.mpr (.inr hq)
    have step := ih hd (fun q hq s hs => unique q (lift q hq) s (lift s hs))
      (fun q hq => large q (lift q hq)) (fun q hq => hit q (lift q hq))
    have disj : ∀ v, p v → covers D v → False := by
      rintro v pv ⟨q,hq,qv⟩
      exact hn ((unique p hp q (lift q hq) v pv qv).symm ▸ hq)
    rw [List.length_cons,Nat.mul_succ,covers_cons,mass_add A p (covers D) disj,Nat.mul_add]
    dsimp only
    by_cases h : ∃ a ∈ A, p a
    · obtain ⟨a,ha,pa⟩ := h
      have one : 1 ≤ mass A p := List.length_pos_of_mem (mem_pick.mpr ⟨ha,pa⟩)
      have mul : r ≤ r * mass A p := by simpa using Nat.mul_le_mul_left r one
      have le := mass_mono vs (p := fun v => T v ∨ covers D v)
        (q := fun v => T v ∨ p v ∨ covers D v)
        (fun _ hv => hv.imp_right (fun hh => .inr hh))
      omega
    · have miss : ∀ v, p v → (T v ∨ covers D v) → False := by
        intro v pv hv
        exact hv.elim (fun tv => h (hit p hp v pv tv)) (disj v pv)
      have eq : (fun v => T v ∨ p v ∨ covers D v) =
          (fun v => p v ∨ (T v ∨ covers D v)) := by
        funext v; exact propext (or_left_comm)
      rw [eq, mass_add _ _ _ miss]
      have := large p hp
      omega

/- Actual monochromatic hypergraph connectivity, excluding isolated vertices. -/
def Active (col : Edge V r → C) (c : C) (x : V) :=
  ∃ e, col e = c ∧ x ∈ e.val

inductive Reach (col : Edge V r → C) (c : C) : V → V → Prop
  | edge {x y : V} (e : Edge V r) (hc : col e = c)
      (hx : x ∈ e.val) (hy : y ∈ e.val) : Reach col c x y
  | trans {x y z : V} : Reach col c x y → Reach col c y z → Reach col c x z

def Component (col : Edge V r → C) (c : C) (p : V → Prop) :=
  ∃ x, Active col c x ∧ p = Reach col c x

variable {col : Edge V r → C} {c : C} {x y : V}

theorem Reach.symm (h : Reach col c x y) : Reach col c y x := by
  induction h with
  | edge e hc hx hy => exact .edge e hc hy hx
  | trans _ _ ih1 ih2 => exact .trans ih2 ih1

theorem Reach.equal (h : Reach col c x y) : Reach col c x = Reach col c y := by
  funext z; exact propext ⟨fun hx => .trans h.symm hx,fun hy => .trans h hy⟩

theorem component_eq {p : V → Prop} (hp : Component col c p) (hx : p x) :
    p = Reach col c x := by
  obtain ⟨v,_,rfl⟩ := hp
  exact Reach.equal hx

theorem component_large (vs : List V) (all : ∀ v, v ∈ vs)
    {p : V → Prop} (hp : Component col c p) : r ≤ mass vs p := by
  obtain ⟨v,⟨e,hc,hv⟩,rfl⟩ := hp
  have sub : e.val ⊆ pick vs (Reach col c v) := by
    intro u hu
    exact mem_pick.mpr ⟨all u,.edge e hc hv hu⟩
  exact Nat.le_trans (Nat.le_of_eq e.property.1.symm) (subset_length e.property.2 sub)

noncomputable def labels (col : Edge V r → C) (cs : List C) (v : V) :=
  (pick cs (fun c => Active col c v)).map (fun c => (c, Reach col c v))

theorem mem_labels {cs : List C} {v : V} {p : V → Prop} :
    (c,p) ∈ labels col cs v ↔ c ∈ cs ∧ Active col c v ∧ p = Reach col c v := by
  constructor
  · intro h
    obtain ⟨b,hb,h⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ⟨(mem_pick.mp hb).1,(mem_pick.mp hb).2,rfl⟩
  · rintro ⟨hc,hv,rfl⟩
    exact List.mem_map.mpr ⟨c,mem_pick.mpr ⟨hc,hv⟩,rfl⟩

theorem shared_labels (vs : List V) (nd : vs.Nodup) (hn : r ≤ vs.length)
    (hr : 2 ≤ r) (cs : List C) (palette : ∀ c, c ∈ cs) (col : Edge V r → C) :
    ∀ s : List V, s.length = r → ∃ a, Shared (labels col cs) s a := by
  intro s hs
  obtain ⟨e,sub⟩ := extend vs nd hn s (Nat.le_of_eq hs)
  cases s with
  | nil => simp at hs; omega
  | cons x s =>
    have hx := sub (by simp : x ∈ x::s)
    refine ⟨(col e,Reach col (col e) x),?_⟩
    intro v hv
    exact mem_labels.mpr ⟨palette _,⟨e,rfl,sub hv⟩,
      Reach.equal (.edge e rfl hx (sub hv))⟩

theorem choose_eq {p q : L → Prop} (hp : ∃ a, p a) (hq : ∃ a, q a)
    (e : ∀ a, p a ↔ q a) : Classical.choose hp = Classical.choose hq := by
  have eq : p = q := funext (fun a => propext (e a))
  subst q; rfl

/-- Recolor by a label in the core. A canonical choice for each set of
eligible labels ensures invariance under permutations of the vertices. -/
theorem recolor (vs : List V) (nd : vs.Nodup) (hn : r ≤ vs.length)
    (hr : 2 ≤ r) (cs : List C) (palette : ∀ c, c ∈ cs) (col : Edge V r → C) :
    ∃ A : List V, A.length ≤ B cs.length cs.length ∧
    ∃ g : Edge V r → C, Admissible g ∧
    ∀ c x, Active g c x → ∃ a ∈ A, Reach col c x a := by
  classical
  let S := labels col cs
  have rank : ∀ v, (S v).length ≤ cs.length := by
    intro v
    unfold S labels; rw [List.length_map]
    exact mass_le _ _
  obtain ⟨A,ha,h⟩ := bounded_core S cs.length r hr rank (shared_labels vs nd hn hr cs palette col)
  let pickLabel (e : Edge V r) := Classical.choose (h e.val e.property.1)
  have spec (e : Edge V r) : pickLabel e ∈ A.flatMap S ∧ Shared S e.val (pickLabel e) :=
    Classical.choose_spec (h e.val e.property.1)
  refine ⟨A,ha,fun e => (pickLabel e).1,?_,?_⟩
  · intro e f eq
    apply congrArg Prod.fst
    apply choose_eq
    intro a
    exact and_congr_right (fun _ => ⟨fun he v hv => he v ((eq v).mpr hv),
      fun hf v hv => hf v ((eq v).mp hv)⟩)
  · rintro c x ⟨e,rfl,hx⟩
    obtain ⟨a,ha',hlabel⟩ := List.mem_flatMap.mp (spec e).1
    have ex := (mem_labels.mp ((spec e).2 x hx)).2.2
    obtain ⟨⟨f,hf,hfa⟩,ea⟩ := (mem_labels.mp hlabel).2
    refine ⟨a,ha',?_⟩
    have eq : Reach col (pickLabel e).1 x = Reach col (pickLabel e).1 a := ex.symm.trans ea
    change Reach col (pickLabel e).1 x a
    rw [eq]
    exact .edge f hf hfa hfa

/-- Finite, integral Caro–Yuster upper bound. If every k-coloring of the
complete r-graph has a color meeting ≥q vertices, then in any given coloring
there is a color with at most (n-q)/r + B(k,k) nontrivial components.
D ranges over all lists of distinct components of that color. In particular
this applies to the full list; the result does not require finding an optimum. -/
theorem upper (vs : List V) (nd : vs.Nodup) (all : ∀ v, v ∈ vs)
    (hn : r ≤ vs.length) (hr : 2 ≤ r) (cs : List C) (palette : ∀ c, c ∈ cs)
    (q : Nat) (support : ∀ g : Edge V r → C, Admissible g → ∃ c, q ≤ mass vs (Active g c))
    (col : Edge V r → C) :
    ∃ c, ∀ D : List (V → Prop), D.Nodup → (∀ p ∈ D, Component col c p) →
      r * D.length + q ≤ vs.length + r * B cs.length cs.length := by
  obtain ⟨A,ha,g,ad,hit⟩ := recolor vs nd hn hr cs palette col
  obtain ⟨c,hc⟩ := support g ad
  refine ⟨c,?_⟩
  intro D hd comp
  have uniq : ∀ p ∈ D, ∀ q ∈ D, ∀ v, p v → q v → p = q :=
    fun p hp s hs _ pv sv => (component_eq (comp p hp) pv).trans (component_eq (comp s hs) sv).symm
  have sel : ∀ p ∈ D, ∀ v, p v → Active g c v → ∃ a ∈ A, p a := by
    intro p hp v pv av
    obtain ⟨a,ha',hva⟩ := hit c v av
    exact ⟨a,ha',(component_eq (comp p hp) pv).symm ▸ hva⟩
  have pk := packing (r := r) vs A (Active g c) D hd uniq
    (fun p hp => component_large vs all (comp p hp)) sel
  exact Nat.le_trans (Nat.add_le_add (Nat.le_refl _) hc) (Nat.le_trans pk
    (Nat.add_le_add (mass_le _ _) (Nat.mul_le_mul_left r (Nat.le_trans (mass_le _ _) ha))))

#print axioms packing
#print axioms recolor
#print axioms upper
end CaroYuster

/-!
Extremal form of the Caro–Yuster upper bound.  No use of real numbers
or asymptotic notation is needed. A real z ≥ 0 is specified by its
nonnegative rational lower bounds (including equality). The main theorem
is the exact cross-multiplied inequality for every such rational a/b.
-/

namespace CaroYuster
open List

theorem bounded_max (P : Nat → Prop) (base : P 0) (n : Nat) :
    ∃ m, m ≤ n ∧ P m ∧ ∀ t, t ≤ n → P t → t ≤ m := by
  classical
  induction n with
  | zero => exact ⟨0, Nat.le_refl _, base, fun _ h _ => h⟩
  | succ n ih =>
    by_cases h : P (n+1)
    · exact ⟨n+1,Nat.le_refl _,h,fun _ ht _ => ht⟩
    · obtain ⟨m,hm,hp,top⟩ := ih
      refine ⟨m, Nat.le_succ_of_le hm,hp,?_⟩
      intro t ht pt
      have ne : t ≠ n+1 := by intro e; subst t; exact h pt
      exact top t (by omega) pt

abbrev Coloring (n k r : Nat) := Edge (Fin n) r → Fin k

/-- The minimum number of nontrivial components can be made at least t. -/
def Achievable (n k r t : Nat) :=
  ∃ col : Coloring n k r, Admissible col ∧
    ∀ c, ∃ D : List (Fin n → Prop), D.Nodup ∧
      (∀ p ∈ D, Component col c p) ∧ t ≤ D.length

/-- Every coloring has a color incident with at least t vertices. -/
def Forced (n k r t : Nat) :=
  ∀ col : Coloring n k r, Admissible col →
    ∃ c, t ≤ mass (finRange n) (Active col c)

noncomputable def maxAtMost (n : Nat) (P : Nat → Prop) : Nat := by
  classical
  exact if base : P 0 then Classical.choose (bounded_max P base n) else 0

theorem max_spec {n : Nat} {P : Nat → Prop} (base : P 0) :
    maxAtMost n P ≤ n ∧ P (maxAtMost n P) ∧
    ∀ t, t ≤ n → P t → t ≤ maxAtMost n P := by
  classical
  unfold maxAtMost
  simp only [base, dite_true]
  exact Classical.choose_spec (bounded_max P base n)

/-- Maximum over colorings of the minimum number of components. -/
noncomputable def f (n k r : Nat) := maxAtMost n (Achievable n k r)

/-- Minimum over colorings of the largest single-color support size. -/
noncomputable def q (n k r : Nat) := maxAtMost n (Forced n k r)

/-- The closed lower rational cut of z_{k,r} = inf_{m ≥ r} q(m,k,r)/m.
The input (a,b) represents a/b, not necessarily in lowest terms. -/
def z (k r a b : Nat) := 0 < b ∧ ∀ m, r ≤ m → a * m ≤ b * q m k r

variable {n k r : Nat}

theorem constant_admissible (c : Fin k) :
    Admissible (fun _ : Edge (Fin n) r => c) := fun _ _ _ => rfl

theorem achievable_zero (hk : 0 < k) : Achievable n k r 0 := by
  refine ⟨fun _ => ⟨0,hk⟩, constant_admissible _, ?_⟩
  exact fun _ => ⟨[],by simp,by simp,Nat.zero_le _⟩

theorem forced_zero (hk : 0 < k) : Forced n k r 0 :=
  fun _ _ => ⟨⟨0,hk⟩,Nat.zero_le _⟩

theorem achievable_le_n (hk : 0 < k) (hr : 0 < r) {t : Nat}
    (h : Achievable n k r t) : t ≤ n := by
  obtain ⟨col,_,win⟩ := h
  obtain ⟨D,hd,comp,ht⟩ := win ⟨0,hk⟩
  have pk := packing (r := r) (finRange n) [] (fun _ => False) D hd
    (fun p hp s hs _ pv sv =>
      (component_eq (comp p hp) pv).trans (component_eq (comp s hs) sv).symm)
    (fun p hp => component_large (finRange n) mem_finRange (comp p hp))
    (fun _ _ _ _ bad => False.elim bad)
  have ub := mass_le (finRange n) (fun v => False ∨ covers D v)
  have mul : D.length ≤ r * D.length :=
    by simpa using Nat.mul_le_mul_right D.length hr
  have empty : mass [] (covers D) = 0 := rfl
  rw [empty,Nat.mul_zero] at pk
  rw [length_finRange] at ub
  omega

theorem forced_le_n (hk : 0 < k) {t : Nat} (h : Forced n k r t) : t ≤ n := by
  obtain ⟨c,hc⟩ := h (fun _ => ⟨0,hk⟩) (constant_admissible _)
  exact Nat.le_trans hc (Nat.le_trans (mass_le _ _) (Nat.le_of_eq length_finRange))

/-- f really is attained and bounds all achievable values, without any cap. -/
theorem f_spec (hk : 0 < k) (hr : 0 < r) :
    Achievable n k r (f n k r) ∧ ∀ t, Achievable n k r t → t ≤ f n k r := by
  have h := max_spec (n := n) (achievable_zero (n := n) (r := r) hk)
  exact ⟨h.2.1,fun t ht => h.2.2 t (achievable_le_n hk hr ht) ht⟩

/-- q is exactly the largest support size forced for some color. -/
theorem q_spec (hk : 0 < k) :
    Forced n k r (q n k r) ∧ ∀ t, Forced n k r t → t ≤ q n k r := by
  have h := max_spec (n := n) (forced_zero (n := n) (r := r) hk)
  exact ⟨h.2.1,fun t ht => h.2.2 t (forced_le_n hk ht) ht⟩

/-- A coloring attaining the minimum of the maximum support size exists. -/
theorem q_attained (hk : 0 < k) :
    ∃ col : Coloring n k r, Admissible col ∧
      ∀ c, mass (finRange n) (Active col c) ≤ q n k r := by
  classical
  apply Classical.byContradiction; intro bad
  have h : Forced n k r (q n k r + 1) := by
    intro col ad
    apply Classical.byContradiction; intro fail
    apply bad
    refine ⟨col, ad, ?_⟩
    intro c
    exact Nat.le_of_not_gt (fun hc => fail ⟨c,hc⟩)
  have := (q_spec hk).2 _ h
  omega

theorem f_upper_per_order (hk : 0 < k) (hr : 2 ≤ r) (hn : r ≤ n) :
    r * f n k r + q n k r ≤ n + r * B k k := by
  obtain ⟨col,_,good⟩ := (f_spec (n := n) hk (by omega : 0 < r)).1
  obtain ⟨c,bound⟩ := upper (finRange n) (nodup_finRange n) mem_finRange
    (by simpa using hn : r ≤ (finRange n).length) hr (finRange k) mem_finRange
    (q n k r) (q_spec hk).1 col
  obtain ⟨D,nd,comp,win⟩ := good c
  have ub := bound D nd comp
  simp only [length_finRange] at ub
  exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left r win) (Nat.le_refl _)) ub

/-- Cross-multiplied f(n,k,r) ≤ (1-z_{k,r})n/r + B(k,k),
asserted for every nonnegative rational a/b ≤ z_{k,r}. -/
theorem f_upper (hk : 0 < k) (hr : 2 ≤ r) (hn : r ≤ n) :
    ∀ a b, z k r a b → b * (r * f n k r) + a * n ≤ b * (n + r * B k k) := by
  intro a b hab
  have ub := Nat.mul_le_mul_left b (f_upper_per_order hk hr hn)
  rw [Nat.mul_add] at ub
  exact Nat.le_trans (Nat.add_le_add (Nat.le_refl _) (hab.2 n hn)) ub

#print axioms f_spec
#print axioms q_spec
#print axioms q_attained
#print axioms f_upper_per_order
#print axioms f_upper
end CaroYuster
namespace CaroYuster
open List
variable {V C X Y : Type} {m n k r b : Nat}

/- Simultaneously round down all support-type multiplicities in blocks.
Each split doubles the error allowance; the block count never exceeds capacity. -/
theorem mass_split (vs : List V) (p t : V → Prop) :
    mass (pick vs t) p + mass (pick vs (fun x => ¬ t x)) p = mass vs p := by
  classical
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    by_cases hp : p v <;> by_cases ht : t v <;>
      simp [mass,pick,hp,ht] at ih ⊢ <;> omega

theorem length_split (vs : List V) (t : V → Prop) :
    (pick vs t).length + (pick vs (fun x => ¬ t x)).length = vs.length := by
  have h (xs : List V) : mass xs (fun _ => True) = xs.length := by
    unfold mass pick; rw [List.filter_eq_self.mpr (by simp)]
  simpa only [h] using mass_split vs (fun _ => True) t

theorem mass_append (as bs : List V) (p : V → Prop) :
    mass (as ++ bs) p = mass as p + mass bs p := by simp [mass,pick]

theorem mass_map (as : List X) (f : X → Y) (p : Y → Prop) :
    mass (as.map f) p = mass as (fun x => p (f x)) := by
  classical
  simp [mass,pick,List.filter_map,Function.comp_def]

theorem finRange_get (as : List V) : (finRange as.length).map as.get = as := by
  apply List.ext_getElem (by simp)
  intro i hi h
  rw [List.getElem_map,List.getElem_finRange]
  rfl

theorem round_types (M N : Nat) (hm : 0 < M) (F : C → V → Prop)
    (cs : List C) (vs : List V)
    (split : ∀ c, c ∈ cs ∨ ∀ x ∈ vs, ∀ y ∈ vs, F c x → F c y) :
    ∃ as : List V, M * as.length ≤ N * vs.length ∧
      ∀ c, N * mass vs (F c) ≤ M * (mass as (F c) + 2^cs.length) := by
  classical
  induction cs generalizing vs with
  | nil =>
    cases vs with
    | nil => exact ⟨[],by simp,by simp [mass,pick]⟩
    | cons v vs =>
      let d := N * (v::vs).length / M
      refine ⟨replicate d v,by rw [length_replicate]; exact Nat.mul_div_le _ _,?_⟩
      intro c
      by_cases hv : F c v
      · have hv' : mass (replicate d v) (F c) = d := by simp [mass,pick,hv]
        rw [hv',length_nil,Nat.pow_zero]
        have bound : N * (v::vs).length < (d+1)*M :=
          Nat.lt_mul_of_div_lt (Nat.lt_succ_self d) hm
        rw [Nat.mul_comm (d+1)] at bound
        exact Nat.le_trans (Nat.mul_le_mul_left N (mass_le _ _)) (Nat.le_of_lt bound)
      · have none : ∀ x ∈ v::vs, ¬ F c x := by
          intro x hx fx
          exact hv (((split c).resolve_left (by simp)) x hx v (by simp) fx)
        have empty : pick (v::vs) (F c) = [] := by
          unfold pick; apply List.filter_eq_nil_iff.mpr
          intro x hx; simp [none x hx]
        simp [mass,empty]
  | cons c cs ih =>
    let left := pick vs (F c)
    let right := pick vs (fun v => ¬ F c v)
    have reduce : ∀ p : V → Prop, (∀ x ∈ pick vs p, ∀ y ∈ pick vs p, F c x → F c y) →
        ∀ a, a ∈ cs ∨ ∀ x ∈ pick vs p, ∀ y ∈ pick vs p, F a x → F a y := by
      intro p same a
      rcases split a with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inr same
        · exact .inl h
      · exact .inr (fun x hx y hy => h x (mem_pick.mp hx).1 y (mem_pick.mp hy).1)
    obtain ⟨as,ha,ra⟩ := ih left (reduce (F c) (fun _ _ _ hy _ => (mem_pick.mp hy).2))
    obtain ⟨bs,hb,rb⟩ := ih right (reduce (fun v => ¬ F c v)
      (fun _ hx _ _ fx => False.elim ((mem_pick.mp hx).2 fx)))
    refine ⟨as++bs,?_,?_⟩
    · have eq : left.length + right.length = vs.length := length_split vs (F c)
      rw [length_append,← eq,Nat.mul_add,Nat.mul_add]; exact Nat.add_le_add ha hb
    · intro a
      have eq : mass left (F a) + mass right (F a) = mass vs (F a) := mass_split vs _ (F c)
      rw [← eq,Nat.mul_add,mass_append,length_cons,Nat.pow_succ,Nat.mul_two]
      rw [show mass as (F a) + mass bs (F a) + (2^cs.length + 2^cs.length) =
        mass as (F a) + 2^cs.length + (mass bs (F a) + 2^cs.length) by omega, Nat.mul_add M]
      exact Nat.add_le_add (ra a) (rb a)

#print axioms round_types

/- Each block has k columns and r rows. Reserve one whole column,
except that row 0 is shifted by c modulo k. -/
theorem nodup_map_inj {as : List X} {f : X → Y} (nd : as.Nodup) (inj : Function.Injective f) :
    (as.map f).Nodup := by
  apply List.pairwise_map.mpr
  exact nd.imp (fun h e => h (inj e))

def idx (i : Fin b) (j : Fin k) : Fin (k*b) :=
  ⟨k*i.val + j.val,by
    have := Nat.mul_le_mul_left k i.isLt
    rw [Nat.mul_succ] at this
    omega⟩

theorem idx_inj {i u : Fin b} {j v : Fin k} (h : idx i j = idx u v) : i = u ∧ j = v := by
  have e := congrArg Fin.val h
  change k*i.val + j.val = k*u.val + v.val at e
  have hj := congrArg (fun x => x % k) e
  simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt,Nat.mod_eq_of_lt v.isLt] at hj
  have hi := congrArg (fun x => x / k) e
  have hk : 0 < k := Nat.zero_lt_of_lt j.isLt
  simp only [Nat.mul_add_div hk, Nat.div_eq_of_lt j.isLt, Nat.div_eq_of_lt v.isLt,
    Nat.add_zero] at hi
  exact ⟨Fin.ext hi,Fin.ext hj⟩

theorem add_cancel (x y z : Fin k) (e : x + z = y + z) : x = y := by
  have t (a b : Fin k) : (a + b).val = if a.val + b.val < k then a.val + b.val
      else a.val + b.val - k := by
    rw [Fin.add_def]; dsimp only
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  have h := congrArg Fin.val e
  rw [t,t] at h
  apply Fin.ext
  split at h <;> split at h <;> omega

structure Grid (n b k r : Nat) where
  cell : Fin b → Fin k → Fin r → Fin n
  inj : ∀ {i j t u v w}, cell i j t = cell u v w → i = u ∧ j = v ∧ t = w

theorem grid_exists (space : r * k * b ≤ n) : Nonempty (Grid n b k r) := by
  rw [Nat.mul_assoc] at space
  refine ⟨⟨fun i j t => ⟨(idx (idx i j) t).val, Nat.lt_of_lt_of_le
    (idx (idx i j) t).isLt space⟩,?_⟩⟩
  intro i j t u v w e
  have he : idx (idx i j) t = idx (idx u v) w := Fin.ext (congrArg (@Fin.val n) e)
  obtain ⟨e',rfl⟩ := idx_inj he
  obtain ⟨rfl,rfl⟩ := idx_inj e'
  exact ⟨rfl,rfl,rfl⟩

abbrev Slot (b k : Nat) := Fin b × Fin k

namespace Grid
variable (G : Grid n b k r)

def entry (s : Slot b k) (c : Fin k) (t : Fin r) :=
  G.cell s.1 (if t.val = 0 then s.2 + c else s.2) t

def line (s : Slot b k) (c : Fin k) (v : Fin n) : Prop := ∃ t, G.entry s c t = v

def Matches (s : Slot b k) (c : Fin k) (e : Edge (Fin n) r) :=
  ∀ v, v ∈ e.val ↔ G.line s c v

theorem edge_exists (s : Slot b k) (c : Fin k) : ∃ e, G.Matches s c e := by
  have inj : Function.Injective (G.entry s c) := fun _ _ h => (G.inj h).2.2
  refine ⟨⟨(finRange r).map (G.entry s c),by simp,nodup_map_inj (nodup_finRange _) inj⟩,?_⟩
  intro v
  simp [line]

theorem disjoint {s u : Slot b k} {c : Fin k} {v}
    (h : G.line s c v) (g : G.line u c v) : s = u := by
  obtain ⟨t,rfl⟩ := h
  obtain ⟨w,hw⟩ := g
  obtain ⟨hi,hj,ht⟩ := G.inj hw.symm
  apply Prod.ext hi
  change t = w at ht
  subst w
  split at hj
  · exact add_cancel _ _ _ hj
  · exact hj

theorem color_unique (hr : 2 ≤ r) {s u : Slot b k} {c d : Fin k}
    (h : ∀ v, G.line s c v → G.line u d v) : c = d := by
  have at_row (t : Fin r) :
      (if t.val = 0 then s.2 + c else s.2) = (if t.val = 0 then u.2 + d else u.2) := by
    obtain ⟨w,hw⟩ := h _ ⟨t,rfl⟩
    obtain ⟨_,hj,ht⟩ := G.inj hw.symm
    change t = w at ht
    subst w; exact hj
  have hj : s.2 = u.2 := by simpa using at_row ⟨1,by omega⟩
  have hx : s.2 + c = u.2 + d := by simpa using at_row ⟨0,by omega⟩
  have comm (x y : Fin k) : x + y = y + x := by
    apply Fin.ext; simp only [Fin.add_def,Nat.add_comm]
  rw [hj,comm u.2 c,comm u.2 d] at hx
  exact add_cancel _ _ _ hx

theorem owner_exists (rep : Fin b → Fin m) (hm : 0 < m) :
    ∃ owner : Fin n → Fin m, ∀ s c x, G.line s c x → owner x = rep s.1 := by
  classical
  let P (x : Fin n) (i : Fin b) := ∃ j t, G.cell i j t = x
  let owner (x : Fin n) := if h : ∃ i, P x i then rep (Classical.choose h) else ⟨0,hm⟩
  refine ⟨owner,?_⟩
  rintro s c _ ⟨t,rfl⟩
  have good : ∃ i, P (G.entry s c t) i := ⟨s.1,_,t,rfl⟩
  unfold owner
  rw [dite_eq_left good]
  obtain ⟨j,w,hw⟩ := Classical.choose_spec good
  exact congrArg rep (G.inj hw).1

#print axioms color_unique
#print axioms owner_exists

/- Reserve lines only for colors absent from the old support type;
on all other edges use some common color of the old supports. -/
variable (rep : Fin b → Fin m) (old : Coloring m k r) (owner : Fin n → Fin m)

def Reserved (e : Edge (Fin n) r) (c : Fin k) :=
  ∃ s : Slot b k, ¬ Active old c (rep s.1) ∧ G.Matches s c e

def CanUse (e : Edge (Fin n) r) (c : Fin k) :=
  G.Reserved rep old e c ∨
  ((¬ ∃ d, G.Reserved rep old e d) ∧ ∀ v ∈ e.val, Active old c (owner v))

theorem reserve_congr {e f : Edge (Fin n) r} (eq : ∀ v, v ∈ e.val ↔ v ∈ f.val)
    (c : Fin k) : G.Reserved rep old e c ↔ G.Reserved rep old f c := by
  constructor
  · rintro ⟨s,h,he⟩
    exact ⟨s,h,fun v => (eq v).symm.trans (he v)⟩
  · rintro ⟨s,h,hf⟩
    exact ⟨s,h,fun v => (eq v).trans (hf v)⟩

theorem coloring_exists (hm : r ≤ m) : ∃ col : Coloring n k r,
    Admissible col ∧ ∀ e, G.CanUse rep old owner e (col e) := by
  classical
  have ok (e : Edge (Fin n) r) : ∃ c, G.CanUse rep old owner e c := by
    by_cases h : ∃ d, G.Reserved rep old e d
    · obtain ⟨c,hc⟩ := h
      exact ⟨c,.inl hc⟩
    obtain ⟨f,sub⟩ := extend (finRange m) (nodup_finRange _)
      (by simpa using hm : r ≤ (finRange m).length)
      (e.val.map owner) (by simp [e.property.1])
    refine ⟨old f,.inr ⟨h,?_⟩⟩
    intro v hv
    exact ⟨f,rfl,sub (List.mem_map.mpr ⟨v,hv,rfl⟩)⟩
  refine ⟨fun e => Classical.choose (ok e),?_,fun e => Classical.choose_spec (ok e)⟩
  intro e f eq
  apply choose_eq
  intro c
  unfold CanUse
  exact or_congr (G.reserve_congr rep old eq c)
    (and_congr (not_congr (exists_congr (G.reserve_congr rep old eq)))
      (forall_congr' (fun v => imp_congr_left (eq v))))

variable {G rep old owner}
variable {col : Coloring n k r} {s : Slot b k} {c : Fin k}

theorem reserved_color (hr : 2 ≤ r)
    (valid : ∀ e, G.CanUse rep old owner e (col e))
    (absent : ¬ Active old c (rep s.1)) {e} (correct : G.Matches s c e) :
    col e = c := by
  rcases valid e with ⟨u,_,hu⟩ | ⟨bad,_⟩
  · exact G.color_unique hr (s := u) (u := s)
      (fun v hv => (correct v).mp ((hu v).mpr hv))
  · exact False.elim (bad ⟨c,s,absent,correct⟩)

theorem isolated (owns : ∀ s c x, G.line s c x → owner x = rep s.1)
    (valid : ∀ e, G.CanUse rep old owner e (col e))
    (absent : ¬ Active old c (rep s.1)) {x y} (path : Reach col c x y) :
    G.line s c x → G.line s c y := by
  induction path with
  | edge e hc hx hy =>
    intro lx
    have he := valid e
    rw [hc] at he
    rcases he with ⟨u,_,hu⟩ | ⟨_,fallback⟩
    · have eq := G.disjoint lx ((hu _).mp hx)
      rw [eq]; exact (hu _).mp hy
    · have act := fallback _ hx
      rw [owns _ _ _ lx] at act
      exact False.elim (absent act)
  | trans _ _ ih jh => exact fun lx => jh (ih lx)

theorem component_line (hr : 2 ≤ r)
    (owns : ∀ s c x, G.line s c x → owner x = rep s.1)
    (valid : ∀ e, G.CanUse rep old owner e (col e))
    (absent : ¬ Active old c (rep s.1)) : Component col c (G.line s c) := by
  obtain ⟨e,he⟩ := G.edge_exists s c
  have hc := reserved_color hr valid absent he
  let x := G.entry s c ⟨0,by omega⟩
  have lx : G.line s c x := ⟨_,rfl⟩
  have hx := (he x).mpr lx
  refine ⟨x,⟨e,hc,hx⟩,?_⟩
  funext y
  exact propext ⟨fun ly => .edge e hc hx ((he y).mpr ly),
    fun path => isolated owns valid absent path lx⟩

#print axioms coloring_exists
#print axioms component_line
end Grid

def pairs (xs : List X) (ys : List Y) :=
  xs.flatMap (fun x => ys.map (fun y => (x,y)))

theorem pair_mem {xs : List X} {ys : List Y} {s : X × Y} :
    s ∈ pairs xs ys ↔ s.1 ∈ xs ∧ s.2 ∈ ys := by
  cases s; simp [pairs]

theorem pair_length (xs : List X) (ys : List Y) :
    (pairs xs ys).length = ys.length * xs.length := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    unfold pairs at ih ⊢
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,
      Nat.mul_succ,Nat.add_comm]

theorem pair_nodup {xs : List X} {ys : List Y} (hx : xs.Nodup) (hy : ys.Nodup) :
    (pairs xs ys).Nodup := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hx
    unfold pairs
    rw [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨nodup_map_inj hy (fun _ _ e => (Prod.mk.inj e).2),
      ih hd,?_⟩
    rintro a ha d hd' rfl
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp ha
    exact hn (pair_mem.mp hd').1

theorem grid_achievable (old : Coloring m k r) (rep : Fin b → Fin m)
    (hr : 2 ≤ r) (hm : r ≤ m) (space : r * k * b ≤ n) (t : Nat)
    (enough : ∀ c, t ≤ k * mass (finRange b) (fun i => ¬ Active old c (rep i))) :
    Achievable n k r t := by
  classical
  obtain ⟨G⟩ := grid_exists space
  obtain ⟨owner,owns⟩ := G.owner_exists rep (by omega)
  obtain ⟨col,ad,valid⟩ := G.coloring_exists rep old owner hm
  refine ⟨col,ad,?_⟩
  intro c
  let blocks := pick (finRange b) (fun i => ¬ Active old c (rep i))
  let slots := pairs blocks (finRange k)
  let piece := fun s : Slot b k => G.line s c
  have inject : Function.Injective piece := by
    intro s u eq
    let v := G.entry s c ⟨0,by omega⟩
    have hv : piece s v := ⟨_,rfl⟩
    exact G.disjoint hv (show piece u v from eq ▸ hv)
  have nd : blocks.Nodup := List.filter_sublist.nodup (nodup_finRange _)
  refine ⟨slots.map piece,nodup_map_inj (pair_nodup nd (nodup_finRange _)) inject,?_,?_⟩
  · intro p hp
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hp
    exact Grid.component_line hr owns valid (mem_pick.mp (pair_mem.mp hs).1).2
  · unfold slots
    rw [length_map,pair_length,length_finRange]
    exact enough c

/-- At least one color has ≤ f reserved components. -/
theorem obstruction (hk : 0 < k) (hr : 2 ≤ r) (hm : r ≤ m)
    (old : Coloring m k r) (as : List (Fin m)) (space : r * k * as.length ≤ n) :
    ∃ c, k * mass as (fun v => ¬ Active old c v) ≤ f n k r := by
  classical
  apply Classical.byContradiction; intro bad
  have large : Achievable n k r (f n k r + 1) := by
    apply grid_achievable old as.get hr hm space
    intro c
    have h := mass_map (finRange as.length) as.get (fun v => ¬ Active old c v)
    rw [finRange_get] at h
    rw [← h]
    exact Nat.lt_of_not_ge (fun he => bad ⟨c,he⟩)
  have := (f_spec hk (by omega : 0 < r)).2 _ large
  omega

theorem mass_complement (vs : List V) (p : V → Prop) :
    mass vs p + mass vs (fun v => ¬ p v) = vs.length := length_split vs p

theorem f_lower_per_order (hk : 0 < k) (hr : 2 ≤ r) (hm : r ≤ m) (n : Nat) :
    n * m ≤ n * q m k r + m * (r * f n k r + r * k * 2^k) := by
  obtain ⟨old,_,optimal⟩ := q_attained (n := m) (r := r) hk
  let M := m * (r * k)
  have hM : 0 < M := Nat.mul_pos (by omega) (Nat.mul_pos (by omega) hk)
  let absent (c : Fin k) (v : Fin m) := ¬ Active old c v
  obtain ⟨as,size,round⟩ := round_types M n hM absent (finRange k) (finRange m)
    (fun c => .inl (mem_finRange c))
  have space : r * k * as.length ≤ n := by
    unfold M at size
    rw [length_finRange, Nat.mul_assoc m, Nat.mul_comm n m] at size
    exact Nat.le_of_mul_le_mul_left size (by omega)
  obtain ⟨c,hc⟩ := obstruction hk hr hm old as space
  have ha := round c
  unfold M at ha
  rw [length_finRange,Nat.mul_assoc m,Nat.mul_add (r*k),Nat.mul_assoc r k] at ha
  have hb := Nat.le_trans ha
    (Nat.mul_le_mul_left m (Nat.add_le_add (Nat.mul_le_mul_left r hc) (Nat.le_refl _)))
  have hs := mass_complement (finRange m) (Active old c)
  rw [length_finRange] at hs
  have eq : n * m = n * mass (finRange m) (Active old c) + n * mass (finRange m) (absent c) :=
    (congrArg (fun t => n * t) hs.symm).trans (Nat.mul_add _ _ _)
  rw [eq]
  exact Nat.add_le_add (Nat.mul_le_mul_left n (optimal c)) hb

/-- Rational-cut form of (1-z_{k,r})n ≤ r f(n,k,r) + r k 2^k.
The natural-number difference is truncated at zero, which only makes
the conclusion stronger when the displayed lower estimate is negative. -/
theorem f_lower (hk : 0 < k) (hr : 2 ≤ r) (hn : r ≤ n) :
    z k r (n - (r * f n k r + r * k * 2^k)) n := by
  refine ⟨by omega,?_⟩
  intro m hm
  rw [Nat.sub_mul,Nat.mul_comm (r * f n k r + r * k * 2^k) m]
  exact Nat.sub_le_iff_le_add.mpr (f_lower_per_order hk hr hm n)

#print axioms grid_achievable
#print axioms obstruction
#print axioms f_lower_per_order
#print axioms f_lower
end CaroYuster
namespace CaroYuster
open List
variable {n k r : Nat}

/-- On r+1 vertices one can label each r-edge by its omitted vertex.
This guarantees z < 1 without appealing to any literature result. -/
theorem q_gap (hk : r + 1 ≤ k) : q (r+1) k r ≤ r := by
  classical
  have misses (e : Edge (Fin (r+1)) r) : ∃ v, v ∉ e.val := by
    apply Classical.byContradiction; intro bad
    have sub : finRange (r+1) ⊆ e.val := by
      intro v _
      exact Classical.byContradiction (fun h => bad ⟨v,h⟩)
    have size := subset_length (nodup_finRange _) sub
    rw [length_finRange,e.property.1] at size
    omega
  let missing (e : Edge (Fin (r+1)) r) := Classical.choose (misses e)
  let mapColor (v : Fin (r+1)) : Fin k := ⟨v.val,Nat.lt_of_lt_of_le v.isLt hk⟩
  let col : Coloring (r+1) k r := fun e => mapColor (missing e)
  have ad : Admissible col := by
    intro e f eq
    exact congrArg mapColor (choose_eq (misses e) (misses f) (fun v => not_congr (eq v)))
  obtain ⟨c,hc⟩ := (q_spec (by omega : 0 < k)).1 col ad
  let x : Fin (r+1) := ⟨c.val % (r+1), Nat.mod_lt _ (by omega)⟩
  have quiet : ¬ Active col c x := by
    rintro ⟨e,hcol,hx⟩
    have he : (missing e).val = c.val := congrArg (@Fin.val k) hcol
    have hx' : x = missing e := by
      apply Fin.ext
      change c.val % (r+1) = (missing e).val
      rw [← he,Nat.mod_eq_of_lt (missing e).isLt]
    rw [hx'] at hx
    exact Classical.choose_spec (misses e) hx
  let support := pick (finRange (r+1)) (Active col c)
  have nd : support.Nodup := List.filter_sublist.nodup (nodup_finRange _)
  have nd' : (x::support).Nodup := List.nodup_cons.mpr
    ⟨fun h => quiet (mem_pick.mp h).2,nd⟩
  have len := subset_length nd' (t := finRange (r+1)) (fun {_} _ => mem_finRange _)
  rw [length_finRange,length_cons] at len
  exact Nat.le_trans hc (Nat.le_of_succ_le_succ len)

theorem z_gap (hk : r + 1 ≤ k) :
    ∀ a b, z k r a b → a * (r+1) ≤ b * r :=
  fun _ b hz => Nat.le_trans (hz.2 _ (Nat.le_succ _)) (Nat.mul_le_mul_left b (q_gap hk))

/-- Two-sided additive-error theorem and positive leading coefficient.
Here z k r a b means a/b ≤ z_{k,r} (with b>0). -/
theorem bounded_error (hk : r + 1 ≤ k) (hr : 2 ≤ r) (hn : r ≤ n) :
    (∀ a b, z k r a b → a * (r+1) ≤ b * r) ∧
    z k r (n - (r * f n k r + r * k * 2^k)) n ∧
    (∀ a b, z k r a b → b * (r * f n k r) + a * n ≤ b * (n + r * B k k)) :=
  ⟨z_gap hk,f_lower (by omega) hr hn,f_upper (by omega) hr hn⟩

#print axioms q_gap
#print axioms z_gap
#print axioms bounded_error
end CaroYuster

/-! Pumping lemma for Caro–Yuster colorings. No asymptotic or LP hypothesis
is hidden in this lemma: the profile is given as a list of representatives,
one old vertex per rk-block to add. -/
namespace CaroYuster
open List
variable {n k r b p : Nat} {V W : Type}

/-- A proxy coloring is allowed to change edge colors, but all vertices of
each proxy edge must lie in a single original component of its proxy color. -/
def Proxy (old g : Coloring n k r) :=
  ∀ e x y, x ∈ e.val → y ∈ e.val → Reach old (g e) x y

/-- Strengthened version of recolor, retaining the component membership. -/
theorem proxy_exists (hn : r ≤ n) (hr : 2 ≤ r) (old : Coloring n k r) :
    ∃ g : Coloring n k r, Admissible g ∧ Proxy old g ∧
    ∃ A : List (Fin n), A.length ≤ B k k ∧
      ∀ c x, Active g c x → ∃ a ∈ A, Reach old c x a := by
  classical
  let S := labels old (finRange k)
  have rank : ∀ v, (S v).length ≤ k := by
    intro v
    unfold S labels; rw [List.length_map]
    exact Nat.le_trans (mass_le _ _) (Nat.le_of_eq length_finRange)
  obtain ⟨A,ha,h⟩ := bounded_core S k r hr rank (shared_labels (finRange n)
    (nodup_finRange _) (by simpa using hn : r ≤ (finRange n).length)
    hr (finRange k) mem_finRange old)
  let tag (e : Edge (Fin n) r) := Classical.choose (h e.val e.property.1)
  have spec (e : Edge (Fin n) r) : tag e ∈ A.flatMap S ∧ Shared S e.val (tag e) :=
    Classical.choose_spec (h e.val e.property.1)
  have pair (e : Edge (Fin n) r) (x y : Fin n) (hx : tag e ∈ S x) (hy : tag e ∈ S y) :
      Reach old (tag e).1 x y := by
    have ex : (tag e).2 = Reach old (tag e).1 x := (mem_labels.mp hx).2.2
    have ey : (tag e).2 = Reach old (tag e).1 y := (mem_labels.mp hy).2.2
    obtain ⟨f,he,hf⟩ := (mem_labels.mp hy).2.1
    rw [← ex,ey]
    exact .edge f he hf hf
  refine ⟨fun e => (tag e).1,?_,?_,A,ha,?_⟩
  · intro e f eq
    apply congrArg Prod.fst
    apply choose_eq
    intro a
    exact and_congr_right (fun _ => ⟨fun he v hv => he v ((eq v).mpr hv),
      fun hf v hv => hf v ((eq v).mp hv)⟩)
  · exact fun e x y hx hy => pair e x y ((spec e).2 x hx) ((spec e).2 y hy)
  · rintro c x ⟨e,rfl,hx⟩
    obtain ⟨a,ha',hlabel⟩ := List.mem_flatMap.mp (spec e).1
    exact ⟨a,ha',pair e x a ((spec e).2 x hx) hlabel⟩

def oldV (p : Nat) (x : Fin n) : Fin (n+p) := ⟨x.val,by omega⟩
theorem old_inj (n p : Nat) : Function.Injective (@oldV n p) :=
  fun _ _ e => Fin.ext (congrArg (@Fin.val (n+p)) e)

def liftEdge (p : Nat) (e : Edge (Fin n) r) : Edge (Fin (n+p)) r :=
  ⟨e.val.map (oldV p),by simp [e.property.1],nodup_map_inj e.property.2 (old_inj _ _)⟩

theorem lift_mem (p : Nat) {x : Fin n} {e : Edge (Fin n) r}
    (h : x ∈ e.val) : oldV p x ∈ (liftEdge p e).val :=
  List.mem_map.mpr ⟨x,h,rfl⟩

def FromOld (e : Edge (Fin (n+p)) r) := ∀ x ∈ e.val, x.val < n

theorem lift_old (p : Nat) (e : Edge (Fin n) r) : FromOld (liftEdge p e) := by
  intro x hx
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
  exact v.isLt

theorem projection (hn : r ≤ n) (owner : Fin (n+p) → Fin n)
    (left : ∀ x, owner (oldV p x) = x) :
    ∃ proj : Edge (Fin (n+p)) r → Edge (Fin n) r,
      (∀ e x, x ∈ e.val → owner x ∈ (proj e).val) ∧
      (∀ e f, (∀ v, v ∈ e.val ↔ v ∈ f.val) → proj e = proj f) ∧
      (∀ e v, v ∈ (proj (liftEdge p e)).val ↔ v ∈ e.val) := by
  classical
  have ext (e : Edge (Fin (n+p)) r) :
      ∃ f : Edge (Fin n) r, ∀ x ∈ e.val, owner x ∈ f.val := by
    obtain ⟨f,hf⟩ := extend (finRange n) (nodup_finRange _)
      (by simpa using hn : r ≤ (finRange n).length) (e.val.map owner)
      (by simp [e.property.1])
    exact ⟨f,fun x hx => hf (List.mem_map.mpr ⟨x,hx,rfl⟩)⟩
  let proj := fun e => Classical.choose (ext e)
  have spec (e) : ∀ x ∈ e.val, owner x ∈ (proj e).val := Classical.choose_spec (ext e)
  refine ⟨proj,spec,?_,?_⟩
  · intro e f eq
    exact choose_eq (ext e) (ext f) (fun _ => forall_congr' (fun v => imp_congr_left (eq v)))
  · intro e v
    have sub : e.val ⊆ (proj (liftEdge p e)).val := by
      intro x hx
      rw [← left x]; exact spec _ _ (lift_mem p hx)
    refine ⟨?_,fun h => sub h⟩
    intro hv
    apply Classical.byContradiction; intro bad
    have nd := List.nodup_cons.mpr (And.intro bad e.property.2)
    have big : v::e.val ⊆ (proj (liftEdge p e)).val := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · exact hv
      · exact sub h
    have len := subset_length nd big
    rw [length_cons,e.property.1,(proj _).property.1] at len
    omega

theorem appended_grid (n b k r : Nat) : ∃ G : Grid (n+r*k*b) b k r,
    ∀ s c x, G.line s c x → n ≤ x.val := by
  obtain ⟨H⟩ := grid_exists (Nat.le_refl (r*k*b))
  let G : Grid (n+r*k*b) b k r :=
    { cell := fun i j t => ⟨n+(H.cell i j t).val, Nat.add_lt_add_left (H.cell i j t).isLt n⟩
      inj := by
        intro i j t u v w e
        exact H.inj (Fin.ext (Nat.add_left_cancel (congrArg (@Fin.val (n+r*k*b)) e))) }
  refine ⟨G,?_⟩
  rintro s c x ⟨t,rfl⟩
  exact Nat.le_add_right _ _

theorem append_owner (G : Grid (n+p) b k r) (fresh : ∀ s c x, G.line s c x → n ≤ x.val)
    (rep : Fin b → Fin n) (hn : 0 < n) :
    ∃ owner : Fin (n+p) → Fin n, (∀ x, owner (oldV p x) = x) ∧
      (∀ s c x, G.line s c x → owner x = rep s.1) := by
  obtain ⟨raw,hr⟩ := G.owner_exists rep hn
  refine ⟨fun x => if h : x.val < n then ⟨x.val,h⟩ else raw x,?_,?_⟩
  · intro x; simp [oldV]
  · intro s c x hx
    have h := fresh s c x hx
    simp [Nat.not_lt.mpr h,hr s c x hx]

namespace Grid
variable (G : Grid (n+p) b k r) (rep : Fin b → Fin n) (old g : Coloring n k r)
  (owner : Fin (n+p) → Fin n)

def Marked (c : Fin k) (x : Fin (n+p)) :=
  ∃ s, ¬ Active g c (rep s.1) ∧ G.line s c x

def Safe (c : Fin k) (x y : Fin (n+p)) :=
  (∃ s, ¬ Active g c (rep s.1) ∧ G.line s c x ∧ G.line s c y) ∨
  (¬ G.Marked rep g c x ∧ ¬ G.Marked rep g c y ∧ Reach old c (owner x) (owner y))

variable {G rep old g owner} {col : Coloring (n+p) k r}

theorem safe_paths (localSafe : ∀ e x y, x ∈ e.val → y ∈ e.val →
    G.Safe rep old g owner (col e) x y) {c x y} (h : Reach col c x y) :
    G.Safe rep old g owner c x y := by
  induction h with
  | edge e hc hx hy => rw [← hc]; exact localSafe e _ _ hx hy
  | trans _ _ ih jh =>
    rcases ih with ⟨s,ha,hs,ht⟩ | ⟨nx,ny,hxy⟩ <;>
      rcases jh with ⟨u,hb,hu,hv⟩ | ⟨ny',nz,hyz⟩
    · have eq := G.disjoint ht hu
      subst u; exact .inl ⟨s,ha,hs,hv⟩
    · exact False.elim (ny' ⟨s,ha,ht⟩)
    · exact False.elim (ny ⟨u,hb,hu⟩)
    · exact .inr ⟨nx,nz,.trans hxy hyz⟩

theorem pump_coloring (old g : Coloring n k r)
    (G : Grid (n+p) b k r) (rep : Fin b → Fin n)
    (hr : 2 ≤ r) (hn : r ≤ n) (ad : Admissible old) (proxy : Proxy old g)
    (fresh : ∀ s c x, G.line s c x → n ≤ x.val)
    (left : ∀ x, owner (oldV p x) = x)
    (owns : ∀ s c x, G.line s c x → owner x = rep s.1) :
    ∃ col : Coloring (n+p) k r, Admissible col ∧
      (∀ e, col (liftEdge p e) = old e) ∧
      (∀ c x y, Reach col c x y → G.Safe rep old g owner c x y) ∧
      (∀ s c, ¬ Active g c (rep s.1) → Component col c (G.line s c)) := by
  classical
  obtain ⟨proj,sub,inv,back⟩ := projection hn owner left
  let base := fun e => if FromOld e then old (proj e) else g (proj e)
  let OK (e : Edge (Fin (n+p)) r) (c : Fin k) :=
    G.Reserved rep g e c ∨ ((¬ ∃ d, G.Reserved rep g e d) ∧ c = base e)
  have existsOk (e) : ∃ c, OK e c := by
    by_cases h : ∃ d, G.Reserved rep g e d
    · obtain ⟨d,hd⟩ := h; exact ⟨d,.inl hd⟩
    · exact ⟨base e,.inr ⟨h,rfl⟩⟩
  let color := fun e => Classical.choose (existsOk e)
  have spec (e) : OK e (color e) := Classical.choose_spec (existsOk e)
  have localSafe : ∀ e x y, x ∈ e.val → y ∈ e.val →
      G.Safe rep old g owner (color e) x y := by
    intro e x y hx hy
    rcases spec e with ⟨s,ha,he⟩ | ⟨_,hc⟩
    · exact .inl ⟨s,ha,(he x).mp hx,(he y).mp hy⟩
    rw [hc]
    by_cases ho : FromOld e
    · have unmarked (v) (hv : v ∈ e.val) : ¬ G.Marked rep g (base e) v := by
        rintro ⟨s,_,hs⟩
        exact Nat.not_le_of_gt (ho v hv) (fresh _ _ _ hs)
      refine .inr ⟨unmarked x hx,unmarked y hy,?_⟩
      simp only [base,ho,ite_true]
      exact .edge (proj e) rfl (sub e x hx) (sub e y hy)
    · simp only [base,ho,ite_false]
      have unmarked (v) (hv : v ∈ e.val) : ¬ G.Marked rep g (g (proj e)) v := by
        rintro ⟨s,ha,hs⟩
        exact ha ⟨proj e,rfl,by rw [← owns _ _ _ hs]; exact sub e v hv⟩
      exact .inr ⟨unmarked x hx,unmarked y hy,
        proxy (proj e) _ _ (sub e x hx) (sub e y hy)⟩
  have safe := fun c x y (h : Reach color c x y) => safe_paths localSafe h
  refine ⟨color,?_,?_,safe,?_⟩
  · intro e f eq
    apply choose_eq
    intro c
    have orig : FromOld e ↔ FromOld f := forall_congr' (fun v => imp_congr_left (eq v))
    have eb : base e = base f := by unfold base; rw [orig, inv e f eq]
    unfold OK
    exact or_congr (G.reserve_congr rep g eq c)
      (and_congr (not_congr (exists_congr (G.reserve_congr rep g eq))) (by rw [eb]))
  · intro e
    rcases spec (liftEdge p e) with ⟨s,_,he⟩ | ⟨_,h⟩
    · let x := G.entry s (color (liftEdge p e)) ⟨0,by omega⟩
      have hx : G.line s (color (liftEdge p e)) x := ⟨_,rfl⟩
      exact False.elim ((Nat.not_le_of_gt (lift_old p e x ((he x).mpr hx))) (fresh _ _ _ hx))
    · rw [h]
      simp only [base,lift_old,ite_true]
      exact ad _ _ (back e)
  · intro s c ha
    obtain ⟨e,he⟩ := G.edge_exists s c
    have hc : color e = c := by
      rcases spec e with ⟨u,_,hu⟩ | ⟨bad,_⟩
      · exact G.color_unique hr (s := u) (u := s)
          (fun v hv => (he v).mp ((hu v).mpr hv))
      · exact False.elim (bad ⟨c,s,ha,he⟩)
    let x := G.entry s c ⟨0,by omega⟩
    have hx : G.line s c x := ⟨_,rfl⟩
    have mem := (he x).mpr hx
    refine ⟨x,⟨e,hc,mem⟩,?_⟩
    funext y
    apply propext
    refine ⟨fun hy => .edge e hc mem ((he y).mpr hy),?_⟩
    intro path
    rcases safe c x y path with ⟨u,_,hu,hv⟩ | ⟨bad,_⟩
    · rw [G.disjoint hx hu]; exact hv
    · exact False.elim (bad ⟨s,ha,hx⟩)
end Grid

variable {old : Coloring n k r} {col : Coloring (n+p) k r}

theorem keep_path (keep : ∀ e, col (liftEdge p e) = old e)
    {c x y} (h : Reach old c x y) : Reach col c (oldV p x) (oldV p y) := by
  induction h with
  | edge e hc hx hy => exact .edge (liftEdge p e) ((keep e).trans hc) (lift_mem p hx) (lift_mem p hy)
  | trans _ _ ih jh => exact .trans ih jh

theorem keep_graph (keep : ∀ e, col (liftEdge p e) = old e)
    {G : Grid (n+p) b k r} {rep : Fin b → Fin n} {g : Coloring n k r}
    {owner : Fin (n+p) → Fin n}
    (fresh : ∀ s c x, G.line s c x → n ≤ x.val)
    (left : ∀ x, owner (oldV p x) = x)
    (safe : ∀ c x y, Reach col c x y → G.Safe rep old g owner c x y) :
    ∀ c x y, Reach col c (oldV p x) (oldV p y) ↔ Reach old c x y := by
  intro c x y
  refine ⟨?_,keep_path keep⟩
  intro h
  rcases safe _ _ _ h with ⟨s,_,hx,_⟩ | ⟨_,_,path⟩
  · exact False.elim ((Nat.not_le_of_gt x.isLt) (fresh _ _ _ hx))
  · simpa only [left] using path

def expand (col : Coloring (n+p) k r) (c : Fin k) (P : Fin n → Prop) (y : Fin (n+p)) :=
  ∃ x, P x ∧ Reach col c (oldV p x) y

theorem expand_component (keep : ∀ e, col (liftEdge p e) = old e)
    {c P} (hp : Component old c P) :
    Component col c (expand col c P) ∧ ∃ v, expand col c P (oldV p v) := by
  obtain ⟨v,⟨e,hc,hv⟩,rfl⟩ := hp
  have base : Reach old c v v := .edge e hc hv hv
  refine ⟨⟨oldV p v,⟨liftEdge p e,(keep e).trans hc,lift_mem p hv⟩,?_⟩,
    v,v,base,keep_path keep base⟩
  funext y
  apply propext
  constructor
  · rintro ⟨x,hx,path⟩
    exact .trans (keep_path keep hx) path
  · exact fun h => ⟨v,base,h⟩

theorem expand_mem (keep : ∀ e, col (liftEdge p e) = old e)
    (back : ∀ c x y, Reach col c (oldV p x) (oldV p y) ↔ Reach old c x y)
    {c P} (hp : Component old c P) (v : Fin n) :
    expand col c P (oldV p v) ↔ P v := by
  obtain ⟨u,_,rfl⟩ := hp
  constructor
  · rintro ⟨x,hx,path⟩
    exact .trans hx ((back c x v).mp path)
  · intro h
    exact ⟨v,h,keep_path keep (.trans h.symm h)⟩

theorem restricted_map {xs : List V} {f : V → W} (nd : xs.Nodup)
    (inj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih hd (fun a ha b hb => inj a (by simp [ha]) b (by simp [hb]))⟩
    intro h
    obtain ⟨y,hy,he⟩ := List.mem_map.mp h
    have e := inj y (by simp [hy]) x (by simp) he
    subst y; exact hn hy

/-- The profile is a multiset of b old vertices. A block indexed by i contributes
k isolated components to each color absent at rep i in the proxy coloring. -/
def Profile (g : Coloring n k r) (rep : Fin b → Fin n) (d : Nat) :=
  ∀ c, d ≤ k * mass (finRange b) (fun i => ¬ Active g c (rep i))

/-- Uniform pumping: the proxy need not optimize q. The existing coloring
is entirely preserved, and old components do not merge. -/
theorem pump (hr : 2 ≤ r) (hn : r ≤ n) (old g : Coloring n k r)
    (ad : Admissible old) (proxy : Proxy old g)
    (rep : Fin b → Fin n) (d : Nat) (prof : Profile g rep d) :
    ∃ col : Coloring (n+r*k*b) k r, Admissible col ∧
      (∀ e, col (liftEdge (r*k*b) e) = old e) ∧
      (∀ c x y, Reach col c (oldV (r*k*b) x) (oldV (r*k*b) y) ↔ Reach old c x y) ∧
      ∀ c (D : List (Fin n → Prop)), D.Nodup → (∀ P ∈ D, Component old c P) →
        ∃ D' : List (Fin (n+r*k*b) → Prop), D'.Nodup ∧
          (∀ P ∈ D', Component col c P) ∧ D.length + d ≤ D'.length := by
  classical
  obtain ⟨G,fresh⟩ := appended_grid n b k r
  obtain ⟨owner,left,owns⟩ := append_owner G fresh rep (by omega)
  obtain ⟨col,ad',keep,safe,lines⟩ := Grid.pump_coloring old g G rep hr hn ad proxy fresh left owns
  have back := keep_graph keep fresh left safe
  refine ⟨col,ad',keep,back,?_⟩
  intro c D nd comp
  let blocks := pick (finRange b) (fun i => ¬ Active g c (rep i))
  let slots := pairs blocks (finRange k)
  let piece := fun s : Slot b k => G.line s c
  have inject : Function.Injective piece := by
    intro s u eq
    let v := G.entry s c ⟨0,by omega⟩
    have hv : piece s v := ⟨_,rfl⟩
    exact G.disjoint hv (show piece u v from eq ▸ hv)
  have ndb : blocks.Nodup := List.filter_sublist.nodup (nodup_finRange _)
  have nds := nodup_map_inj (pair_nodup ndb (nodup_finRange k)) inject
  have nde : (D.map (expand col c)).Nodup := by
    apply restricted_map nd
    intro P hP Q hQ eq
    funext v; apply propext
    rw [← expand_mem keep back (comp _ hP) v,← expand_mem keep back (comp _ hQ) v,eq]
  refine ⟨(D.map (expand col c)) ++ slots.map piece,?_,?_,?_⟩
  · refine List.nodup_append.mpr ⟨nde,nds,?_⟩
    intro P hP Q hQ eq
    obtain ⟨R,hR,rfl⟩ := List.mem_map.mp hP
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hQ
    obtain ⟨v,hv⟩ := (expand_component keep (comp R hR)).2
    rw [eq] at hv
    exact (Nat.not_le_of_gt v.isLt) (fresh _ _ _ hv)
  · intro P hP
    rcases List.mem_append.mp hP with h | h
    · obtain ⟨Q,hQ,rfl⟩ := List.mem_map.mp h
      exact (expand_component keep (comp Q hQ)).1
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
      exact lines s c (mem_pick.mp (pair_mem.mp hs).1).2
  · unfold slots
    rw [length_append,length_map,length_map,pair_length,length_finRange]
    exact Nat.add_le_add (Nat.le_refl _) (prof c)

def Optimal (old : Coloring n k r) :=
  Admissible old ∧ ∀ c, ∃ D : List (Fin n → Prop), D.Nodup ∧
    (∀ P ∈ D, Component old c P) ∧ f n k r ≤ D.length

theorem f_pump (hr : 2 ≤ r) (hn : r ≤ n) (hk : 0 < k)
    (old g : Coloring n k r) (opt : Optimal old) (proxy : Proxy old g)
    (rep : Fin b → Fin n) (d : Nat) (prof : Profile g rep d) :
    f n k r + d ≤ f (n+r*k*b) k r := by
  obtain ⟨col,ad,_,_,more⟩ := pump hr hn old g opt.1 proxy rep d prof
  apply (f_spec hk (by omega : 0 < r)).2
  refine ⟨col,ad,?_⟩
  intro c
  obtain ⟨D,nd,hD,len⟩ := opt.2 c
  obtain ⟨D',nd',hD',len'⟩ := more c D nd hD
  exact ⟨D',nd',hD',Nat.le_trans (Nat.add_le_add len (Nat.le_refl _)) len'⟩

#print axioms proxy_exists
#print axioms Grid.pump_coloring
#print axioms keep_graph
#print axioms pump
#print axioms f_pump

/-- Feasible proxies have near-optimal support simultaneously in all colors.
The additive error is independent of n. -/
theorem near_proxy (hr : 2 ≤ r) (hn : r ≤ n) (hk : 0 < k) :
    ∃ old g : Coloring n k r, Optimal old ∧ Admissible g ∧ Proxy old g ∧
       ∀ c, r * f n k r + mass (finRange n) (Active g c) ≤ n + r * B k k := by
  obtain ⟨old,ad,win⟩ := (f_spec hk (by omega : 0 < r) (n := n)).1
  obtain ⟨g,ag,proxy,A,ha,hit⟩ := proxy_exists hn hr old
  refine ⟨old,g,⟨ad,win⟩,ag,proxy,?_⟩
  intro c
  obtain ⟨D,hd,comp,good⟩ := win c
  have uniq : ∀ P ∈ D, ∀ Q ∈ D, ∀ v, P v → Q v → P = Q :=
    fun P hp Q hq _ pv qv => (component_eq (comp P hp) pv).trans (component_eq (comp Q hq) qv).symm
  have sel : ∀ P ∈ D, ∀ v, P v → Active g c v → ∃ a ∈ A, P a := by
    intro P hp v pv av
    obtain ⟨a,ha',hva⟩ := hit c v av
    exact ⟨a,ha',(component_eq (comp P hp) pv).symm ▸ hva⟩
  have pk := packing (r := r) (finRange n) A (Active g c) D hd uniq
    (fun P hp => component_large _ mem_finRange (comp P hp)) sel
  exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left r good) (Nat.le_refl _)) (Nat.le_trans pk
    (Nat.add_le_add (Nat.le_trans (mass_le _ _) (Nat.le_of_eq length_finRange))
      (Nat.mul_le_mul_left r (Nat.le_trans (mass_le _ _) ha))))

abbrev Mask (k : Nat) := Fin k → Prop
def occurs (g : Coloring n k r) (T : Mask k) := ∃ x, ∀ c, T c ↔ Active g c x

/-- Rational probability profile of denominator b. The b entries are a multiset
of masks from the specified family; each absent entry gives k extra components.
It is a hypothesis here, not a claim about rational LP attainment. -/
def RationalProfile {k : Nat} (F : Mask k → Prop) (b d : Nat) :=
  ∃ masks : Fin b → Mask k, (∀ i, F (masks i)) ∧
    ∀ c, d ≤ k * mass (finRange b) (fun i => ¬ masks i c)

theorem from_rational_profile (hr : 2 ≤ r) (hn : r ≤ n) (hk : 0 < k)
    (old g : Coloring n k r) (opt : Optimal old) (proxy : Proxy old g)
    (b d : Nat) (profile : RationalProfile (occurs g) b d) :
    f n k r + d ≤ f (n+r*k*b) k r := by
  obtain ⟨masks,realized,counts⟩ := profile
  let rep := fun i => Classical.choose (realized i)
  have spec (i : Fin b) (c : Fin k) : masks i c ↔ Active g c (rep i) :=
    Classical.choose_spec (realized i) c
  apply f_pump hr hn hk old g opt proxy rep d
  intro c
  have eq : (fun i => ¬ Active g c (rep i)) = (fun i => ¬ masks i c) :=
    funext (fun i => propext (not_congr (spec i c).symm))
  rw [eq]
  exact counts c

#print axioms near_proxy
#print axioms from_rational_profile
end CaroYuster

/-!
# Finite-coordinate Dickson lemma
Standalone Lean 4.37.0. Any infinite sequence of natural-valued vectors
on a finite list of coordinates has two vectors in coordinatewise order.
The proof repeatedly takes a subsequence of attained tail minima.
-/
namespace Dickson

private theorem least_value (a : Nat → Nat) : ∃ i, ∀ j, a i ≤ a j := by
  suffices step : ∀ b : Nat, (∃ n, a n ≤ b) → ∃ i, ∀ j, a i ≤ a j from
    step (a 0) ⟨0,Nat.le_refl _⟩
  intro b
  induction b with
  | zero =>
    rintro ⟨i,hi⟩
    exact ⟨i,fun j => by omega⟩
  | succ b ih =>
    intro ex
    by_cases small : ∃ i, a i ≤ b
    · exact ih small
    · obtain ⟨i,hi⟩ := ex
      refine ⟨i,fun j => ?_⟩
      have hj : ¬ a j ≤ b := fun h => small ⟨j,h⟩
      omega

private theorem tail_least (a : Nat → Nat) (b : Nat) :
    ∃ i, b ≤ i ∧ ∀ j, b ≤ j → a i ≤ a j := by
  obtain ⟨i,hi⟩ := least_value (fun j => a (b+j))
  refine ⟨b+i,by omega,fun j hj => ?_⟩
  have h := hi (j-b)
  simpa [show b+(j-b) = j by omega] using h

private theorem from_steps {p : Nat → Nat} (h : ∀ i, p i ≤ p (i+1)) :
    ∀ i j, i ≤ j → p i ≤ p j := by
  intro i j
  induction j with
  | zero => intro hi; rw [show i = 0 by omega]; exact Nat.le_refl _
  | succ j ih =>
    intro hij
    by_cases he : i = j+1
    · rw [he]; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (h j)

private theorem subseq (a : Nat → Nat) :
    ∃ q : Nat → Nat, (∀ i j, i < j → q i < q j) ∧
      (∀ i j, i ≤ j → a (q i) ≤ a (q j)) := by
  classical
  let next := fun b => Classical.choose (tail_least a b)
  have nxt (b : Nat) : b ≤ next b ∧ ∀ j, b ≤ j → a (next b) ≤ a j :=
    Classical.choose_spec (tail_least a b)
  let q : Nat → Nat := fun n => Nat.rec (next 0) (fun _ x => next (x+1)) n
  have eq (i : Nat) : q (i+1) = next (q i+1) := rfl
  have strictly (i : Nat) : q i < q (i+1) := by
    rw [eq]
    have := (nxt (q i+1)).1
    omega
  have step (i : Nat) : a (q i) ≤ a (q (i+1)) := by
    cases i with
    | zero => exact (nxt 0).2 (q 1) (Nat.zero_le _)
    | succ j =>
      rw [eq j]
      apply (nxt (q j+1)).2
      have := strictly j
      have := strictly (j+1)
      omega
  refine ⟨q,?_,from_steps (p:=fun i => a (q i)) step⟩
  intro i j hij
  exact Nat.lt_of_lt_of_le (strictly i)
    (from_steps (fun t => Nat.le_of_lt (strictly t)) (i+1) j (by omega))

/-- Dickson's lemma, allowing repeated coordinates in the list. -/
theorem dickson {X : Type} (coords : List X) (v : Nat → X → Nat) :
    ∃ i j : Nat, i < j ∧ ∀ x ∈ coords, v i x ≤ v j x := by
  induction coords generalizing v with
  | nil => exact ⟨0,1,by decide,by simp⟩
  | cons h t ih =>
    obtain ⟨q,hq,hv⟩ := subseq (fun n => v n h)
    obtain ⟨i,j,ij,ht⟩ := ih (fun n x => v (q n) x)
    refine ⟨q i,q j,hq i j ij,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with e|e
    · subst x; exact hv i j (Nat.le_of_lt ij)
    · exact ht x e

#print axioms dickson
end Dickson

/-!
# Elementary eventual stabilization
Standalone Lean 4.37.0. No Caro–Yuster-specific LP or extension is proved.
A bounded integer residual that never decreases over a fixed positive
step is eventually periodic. Thus an eventually monotone bounded affine
residual gives an exact eventual affine recurrence.
-/
namespace AffinePeriod

private theorem least_value (a : Nat → Nat) : ∃ n, ∀ m, a n ≤ a m := by
  suffices step : ∀ b : Nat, (∃ n, a n ≤ b) → ∃ n, ∀ m, a n ≤ a m from
    step (a 0) ⟨0,Nat.le_refl _⟩
  intro b
  induction b with
  | zero =>
    rintro ⟨n,h⟩
    exact ⟨n,fun m => by omega⟩
  | succ b ih =>
    intro ex
    by_cases small : ∃ n, a n ≤ b
    · exact ih small
    · obtain ⟨n,hn⟩ := ex
      refine ⟨n,fun m => ?_⟩
      have hm : ¬ a m ≤ b := fun h => small ⟨m,h⟩
      omega

private theorem mono_seq (f : Nat → Int) (hm : ∀ n, f n ≤ f (n+1)) :
    ∀ a b, a ≤ b → f a ≤ f b := by
  intro a b
  induction b with
  | zero => intro h; rw [show a = 0 by omega]; exact Int.le_refl _
  | succ b ih =>
    intro h
    by_cases e : a = b+1
    · subst a; exact Int.le_refl _
    · exact Int.le_trans (ih (by omega)) (hm b)

/-- An upper-bounded integer sequence that is nondecreasing is eventually constant. -/
theorem settles (f : Nat → Int) (C : Int) (hb : ∀ n, f n ≤ C)
    (hm : ∀ n, f n ≤ f (n+1)) : ∃ N, ∀ n, N ≤ n → f n = f N := by
  let gap := fun n => (C - f n).toNat
  obtain ⟨N,high⟩ := least_value gap
  refine ⟨N,fun n hn => ?_⟩
  have up := mono_seq f hm N n hn
  have down := high n
  have exact_gap (m : Nat) : (gap m : Int) = C - f m :=
    Int.toNat_of_nonneg (by have := hb m; omega)
  have cast : (gap N : Int) ≤ (gap n : Int) := by exact_mod_cast down
  rw [exact_gap N,exact_gap n] at cast
  omega

private theorem sum_bound (s : List Nat) (x : Nat) (hx : x ∈ s) : x ≤ s.sum := by
  induction s with
  | nil => simp at hx
  | cons y s ih =>
    rcases List.mem_cons.mp hx with rfl|hs
    · simp
    · have := ih hs
      simp; omega

/-- An eventually nondecreasing integer residual along a fixed positive step,
with an eventual uniform upper bound, is eventually periodic with that step. -/
theorem residual {P N0 : Nat} (hP : 0 < P) (g : Nat → Int) (C : Int)
    (hb : ∀ n, N0 ≤ n → g n ≤ C) (hm : ∀ n, N0 ≤ n → g n ≤ g (n+P)) :
    ∃ N, N0 ≤ N ∧ ∀ n, N ≤ n → g (n+P) = g n := by
  classical
  let u (a : Fin P) (t : Nat) := g (N0 + a.val + t*P)
  have all (a : Fin P) : ∃ T, ∀ t, T ≤ t → u a t = u a T := by
    apply settles _ C
    · intro t
      apply hb
      omega
    · intro t
      have h := hm (N0 + a.val + t*P) (by omega)
      simpa [u,Nat.add_mul,Nat.add_assoc] using h
  let t (a : Fin P) := Classical.choose (all a)
  let T := ((List.finRange P).map t).sum
  have hstep (a : Fin P) (j : Nat) (hj : T ≤ j) : u a (j+1) = u a j := by
    have b : t a ≤ T := sum_bound _ _ (List.mem_map.mpr ⟨a,List.mem_finRange a,rfl⟩)
    have known := Classical.choose_spec (all a)
    exact (known (j+1) (by change t a ≤ j+1; omega)).trans
      (known j (by change t a ≤ j; omega)).symm
  refine ⟨N0 + T*P,by omega,?_⟩
  intro n hn
  let a : Fin P := ⟨(n-N0) % P,Nat.mod_lt _ hP⟩
  let j := (n-N0) / P
  have jge : T ≤ j := (Nat.le_div_iff_mul_le hP).mpr (by omega)
  have eq : n = N0 + a.val + j*P := by
    have h := Nat.mod_add_div (n-N0) P
    rw [Nat.mul_comm P] at h
    change n = N0 + (n-N0)%P + (n-N0)/P*P
    omega
  calc
    g (n+P) = u a (j+1) := by rw [eq]; simp [u,Nat.add_mul,Nat.add_assoc]
    _ = u a j := hstep a j jge
    _ = g n := congrArg g eq.symm

#print axioms settles
#print axioms residual

/-- If adding P vertices eventually raises f by at least the integer D, and
the scaled residual P*f(n) - D*n is bounded above, the rise is exactly D
for every sufficiently large n. -/
theorem affine {P N0 : Nat} (hP : 0 < P) (f : Nat → Int) (D C : Int)
    (hb : ∀ n, N0 ≤ n → (P : Int) * f n - D * (n : Int) ≤ C)
    (hm : ∀ n, N0 ≤ n → f n + D ≤ f (n+P)) :
    ∃ N, N0 ≤ N ∧ ∀ n, N ≤ n → f (n+P) = f n + D := by
  let g (n : Nat) := (P : Int) * f n - D * (n : Int)
  have eq (n : Nat) : g (n+P) - g n = (P : Int) * (f (n+P) - f n - D) := by
    unfold g
    push_cast
    grind only
  have hp : (0 : Int) < (P : Int) := by omega
  have mono (n : Nat) (hn : N0 ≤ n) : g n ≤ g (n+P) := by
    have ge : 0 ≤ f (n+P) - f n - D := by have := hm n hn; omega
    have mul := Int.mul_nonneg (Int.le_of_lt hp) ge
    have he := eq n
    omega
  obtain ⟨N,hN,h⟩ := residual hP g C hb mono
  refine ⟨N,hN,fun n hn => ?_⟩
  have e := eq n
  rw [h n hn,Int.sub_self] at e
  rcases Int.mul_eq_zero.mp e.symm with e' | e'
  · omega
  · omega

#print axioms affine
end AffinePeriod

/-!
# Natural-number wrapper for affine stabilization

Sufficiently far out, the slope-candidate d from the one-step estimate
has to be D: any positive integral shortfall eventually exceeds the
uniform error. After this point use the integer residual theorem.
-/
namespace AffinePeriod

theorem affine_nat (f : Nat → Nat) (N0 P D B : Nat) (hp : 0 < P)
    (lo : ∀ n, (n/P)*D ≤ f n)
    (step : ∀ n, N0 ≤ n → ∃ d, d ≤ D ∧ P*(f n-B) ≤ d*n ∧ f n+d ≤ f (n+P)) :
    ∃ N, N0 ≤ N ∧ ∀ n, N ≤ n → f (n+P) = f n+D := by
  let N1 := N0 + P*(B+D) + 1
  have n0 : N0 ≤ N1 := by omega
  have upper (n d : Nat) (he : P*(f n-B) ≤ d*n) :
      P*f n ≤ d*n + P*B := by
    have h := Nat.mul_le_mul_left P (show f n ≤ (f n-B)+B by omega)
    rw [Nat.mul_add] at h
    omega
  have lower (n : Nat) : n*D ≤ P*f n + P*D := by
    have h := Nat.mul_le_mul_left P (lo n)
    rw [← Nat.mul_assoc] at h
    have m := Nat.mul_le_mul_right D (Nat.le_of_lt (Nat.mod_lt n hp))
    have e := congrArg (fun z : Nat => z*D) (Nat.mod_add_div n P)
    rw [Nat.add_mul] at e
    omega
  have all (n : Nat) (hn : N1 ≤ n) : P*f n ≤ D*n + P*B ∧ f n+D ≤ f (n+P) := by
    obtain ⟨d,dd,ub,inc⟩ := step n (Nat.le_trans n0 hn)
    have big := upper n d ub
    have small := lower n
    have eq : d = D := by
      by_cases e : d = D
      · exact e
      have split : n*D = n*d+n*(D-d) := by
        rw [← Nat.mul_add,show d+(D-d)=D by omega]
      have sl := Nat.mul_le_mul_left n (show 1 ≤ D-d by omega)
      rw [Nat.mul_one] at sl
      unfold N1 at hn
      rw [Nat.mul_add] at hn
      rw [Nat.mul_comm d n] at big
      omega
    subst d
    exact ⟨big,inc⟩
  have u (n : Nat) (hn : N1 ≤ n) :
      (P : Int)*(f n : Int)-(D : Int)*(n : Int) ≤ (P : Int)*(B : Int) := by
    have e : ((P*f n : Nat) : Int) ≤ ((D*n+P*B : Nat) : Int) :=
      Int.ofNat_le.mpr (all n hn).1
    push_cast at e
    omega
  have inc (n : Nat) (hn : N1 ≤ n) : (f n : Int)+(D : Int) ≤ (f (n+P) : Int) := by
    exact_mod_cast (all n hn).2
  obtain ⟨N,hN,h⟩ := affine (P:=P) (N0:=N1) hp (fun n => (f n : Int))
    (D : Int) ((P : Int)*(B : Int)) u inc
  refine ⟨N,Nat.le_trans n0 hN,fun n hn => ?_⟩
  exact_mod_cast h n hn

#print axioms affine_nat
end AffinePeriod
namespace CaroYuster
open List
variable {V : Type} {k r n : Nat}

/-- Enumerate all subsets, including the empty set, of a given list. -/
def sublists : List V → List (List V)
  | [] => [[]]
  | a::xs => sublists xs ++ (sublists xs).map (List.cons a)

theorem pick_mem (xs : List V) (p : V → Prop) : pick xs p ∈ sublists xs := by
  classical
  induction xs with
  | nil => simp [pick,sublists]
  | cons x xs ih =>
    rw [sublists,List.mem_append]
    by_cases hx : p x
    · right
      exact List.mem_map.mpr ⟨_,ih,by simp [pick,hx]⟩
    · left
      simpa [pick,hx] using ih

noncomputable def masks (k : Nat) : List (Mask k) :=
  (sublists (finRange k)).map (fun l => fun c => c ∈ l)

theorem mem_masks (T : Mask k) : T ∈ masks k := by
  apply List.mem_map.mpr
  refine ⟨_,pick_mem (finRange k) T,?_⟩
  funext c
  simp

theorem mass_cons (x : V) (xs : List V) (p : V → Prop) :
    mass (x::xs) p = mass [x] p + mass xs p := by
  exact mass_append [x] xs p

theorem mass_all (xs : List V) : mass xs (fun _ => True) = xs.length := by
  unfold mass pick; rw [List.filter_eq_self.mpr (by simp)]

theorem mass_coord_sub (xs ys : List V)
    (le : ∀ x, mass xs (Eq x) ≤ mass ys (Eq x)) :
    ∃ zs : List V, zs ⊆ ys ∧ xs ⊆ ys ∧ ∀ p, mass ys p = mass xs p + mass zs p := by
  classical
  induction xs generalizing ys with
  | nil => exact ⟨ys,List.Subset.refl _,by simp,fun p => by simp [mass,pick]⟩
  | cons x xs ih =>
    have hx : x ∈ ys := by
      apply Classical.byContradiction; intro bad
      have h := le x
      have empty : pick ys (Eq x) = [] := by
        unfold pick; apply List.filter_eq_nil_iff.mpr
        intro v hv
        have ne : x ≠ v := by intro e; subst v; exact bad hv
        simp [ne]
      rw [mass_cons] at h
      have z : mass ys (Eq x) = 0 := by rw [mass,empty]; rfl
      rw [z] at h; simp [mass,pick] at h
    obtain ⟨l,s,rfl⟩ := List.append_of_mem hx
    have eq (p : V → Prop) :
        mass (l ++ x::s) p = mass [x] p + mass (l ++ s) p := by
      rw [mass_append,mass_cons,mass_append]; omega
    have sub : l ++ s ⊆ l ++ x::s := by
      intro y hy
      simp only [mem_append,mem_cons] at hy ⊢
      exact hy.imp_right (fun hh => .inr hh)
    have hle (y) : mass xs (Eq y) ≤ mass (l++s) (Eq y) := by
      have h := le y
      rw [mass_cons,eq] at h
      omega
    obtain ⟨zs,hz,hs,em⟩ := ih (l++s) hle
    refine ⟨zs,hz.trans sub,?_,fun p => ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|h
      · simp
      · exact sub (hs h)
    · rw [eq,mass_cons x xs,em]; omega

def absent (c : Fin k) (T : Mask k) := ¬ T c

def Plan (r : Nat) (xs : List (Mask k)) (t : Nat) : Prop :=
  0 < xs.length ∧ ∀ c : Fin k, r*t ≤ mass xs (absent c)

def Atom (r : Nat) (xs : List (Mask k)) (t : Nat) : Prop :=
  Plan r xs t ∧ ¬ ∃ ys zs : List (Mask k), ∃ u v : Nat,
    ys ⊆ xs ∧ zs ⊆ xs ∧ Plan r ys u ∧ Plan r zs v ∧
    ys.length + zs.length = xs.length ∧ u + v = t

abbrev Coord (k : Nat) := Sum (Mask k) (Option (Fin k))
noncomputable def coords (k : Nat) : List (Coord k) :=
  (masks k).map Sum.inl ++ Sum.inr none :: (finRange k).map (fun c => .inr (some c))

theorem mem_coords (x : Coord k) : x ∈ coords k := by
  rcases x with T | (_ | c) <;> simp [coords,mem_masks]

noncomputable def vector (r : Nat) (xs : List (Mask k)) (t : Nat) : Coord k → Nat
  | .inl T => mass xs (Eq T)
  | .inr none => t
  | .inr (some c) => mass xs (absent c) - r*t

theorem atom_antichain {xs ys : List (Mask k)} {t u : Nat}
    (a : Atom r xs t) (b : Atom r ys u) (len : xs.length < ys.length)
    (h : ∀ x, vector r xs t x ≤ vector r ys u x) : False := by
  obtain ⟨zs,hz,hx,eq⟩ := mass_coord_sub xs ys (fun T => h (.inl T))
  have size := eq (fun _ => True)
  simp only [mass_all] at size
  have tu : t ≤ u := h (.inr none)
  apply b.2
  refine ⟨xs,zs,t,u-t,hx,hz,a.1,⟨by omega,?_⟩,size.symm,by omega⟩
  intro c
  have hs : mass xs (absent c) - r*t ≤ mass ys (absent c) - r*u := h (.inr (some c))
  have h1 := a.1.2 c
  have h2 := b.1.2 c
  rw [eq] at hs h2
  rw [Nat.mul_sub]
  omega

def DicksonProperty := ∀ {X : Type} (coords : List X) (v : Nat → X → Nat),
  ∃ i j : Nat, i < j ∧ ∀ x ∈ coords, v i x ≤ v j x

theorem atom_bound (dic : DicksonProperty) (k r : Nat) :
    ∃ L, ∀ xs : List (Mask k), ∀ t, Atom r xs t → xs.length ≤ L := by
  classical
  apply Classical.byContradiction; intro bad
  let W := {z : List (Mask k) × Nat // Atom r z.1 z.2}
  have big (L : Nat) : ∃ w : W, L < w.val.1.length := by
    apply Classical.byContradiction; intro small
    apply bad
    exact ⟨L,fun xs t h => Nat.le_of_not_gt (fun e => small ⟨⟨(xs,t),h⟩,e⟩)⟩
  let seq : Nat → W := Nat.rec (motive := fun _ => W) (Classical.choose (big 0))
    (fun _ w => Classical.choose (big w.val.1.length))
  have inc (i : Nat) : (seq i).val.1.length < (seq (i+1)).val.1.length :=
    Classical.choose_spec (big (seq i).val.1.length)
  have mono (i j : Nat) (lt : i < j) : (seq i).val.1.length < (seq j).val.1.length := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases e : i = j
      · subst j; exact inc i
      · exact Nat.lt_trans (ih (by omega)) (inc j)
  obtain ⟨i,j,hij,le⟩ := dic (coords k) (fun i => vector r (seq i).val.1 (seq i).val.2)
  exact atom_antichain (seq i).property (seq j).property (mono i j hij)
    (fun x => le x (mem_coords x))

#print axioms atom_bound

/-- Simultaneous denominator, using a factorial without external libraries. -/
theorem common_denominator (L : Nat) :
    ∃ b, 0 < b ∧ ∀ x, 0 < x → x ≤ L → ∃ m, b = m*x := by
  induction L with
  | zero => exact ⟨1,by omega,by intros; omega⟩
  | succ L ih =>
    obtain ⟨b,hb,h⟩ := ih
    refine ⟨b*(L+1),Nat.mul_pos hb (by omega),?_⟩
    intro x hx hL
    by_cases e : x = L+1
    · exact ⟨b,by rw [e]⟩
    obtain ⟨m,hm⟩ := h x hx (by omega)
    exact ⟨m*(L+1),by rw [hm,Nat.mul_right_comm]⟩

def copies (xs : List V) : Nat → List V
  | 0 => []
  | m+1 => xs ++ copies xs m

theorem copy_length (xs : List V) (m : Nat) :
    (copies xs m).length = m*xs.length := by
  induction m with
  | zero => simp [copies]
  | succ m ih => rw [copies,length_append,ih,Nat.succ_mul,Nat.add_comm]

theorem copy_subset (xs : List V) (m : Nat) : copies xs m ⊆ xs := by
  induction m with
  | zero => simp [copies]
  | succ m ih =>
    intro x hx
    exact (List.mem_append.mp hx).elim id (fun hh => ih hh)

theorem copy_mass (xs : List V) (m : Nat) (p : V → Prop) :
    mass (copies xs m) p = m*mass xs p := by
  induction m with
  | zero => simp [copies,mass,pick]
  | succ m ih => rw [copies,mass_append,ih,Nat.succ_mul,Nat.add_comm]

theorem to_profile {F : Mask k → Prop} {xs : List (Mask k)} {d b : Nat}
    (len : xs.length = b) (hs : ∀ T ∈ xs, F T)
    (counts : ∀ c, d ≤ k*mass xs (absent c)) :
    RationalProfile F b d := by
  subst b
  refine ⟨xs.get,fun i => hs _ (xs.get_mem i),?_⟩
  intro c
  have eq := mass_map (finRange xs.length) xs.get (absent c)
  rw [finRange_get] at eq
  change d ≤ k * mass (finRange xs.length) (fun i => absent c (xs.get i))
  rw [← eq]
  exact counts c

theorem atom_estimate {L b D : Nat}
    (bound : ∀ xs : List (Mask k), ∀ t, Atom r xs t → xs.length ≤ L)
    (den : ∀ x, 0 < x → x ≤ L → ∃ m, b = m*x)
    {F : Mask k → Prop} (maxD : ∀ d, RationalProfile F b d → d ≤ D)
    {xs : List (Mask k)} {t : Nat} (hs : ∀ T ∈ xs, F T) (plan : Plan r xs t) :
    r*k*b*t ≤ D*xs.length := by
  classical
  suffices aux : ∀ n, ∀ ys : List (Mask k), ys.length = n → ∀ u,
      (∀ T ∈ ys, F T) → Plan r ys u → r*k*b*u ≤ D*ys.length from
    aux _ xs rfl t hs plan
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro ys hy u hF hp
    by_cases ha : Atom r ys u
    · obtain ⟨m,hm⟩ := den _ hp.1 (bound _ _ ha)
      have profile : RationalProfile F b (r*k*m*u) := by
        apply to_profile (xs := copies ys m) ((copy_length _ _).trans hm.symm)
          (fun T hT => hF T (copy_subset ys m hT))
        intro c
        rw [copy_mass]
        have h := Nat.mul_le_mul_left k (Nat.mul_le_mul_left m (hp.2 c))
        simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h
      have h := Nat.mul_le_mul_right ys.length (maxD _ profile)
      rw [hm]
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h
    · have split : ∃ as bs : List (Mask k), ∃ v w : Nat,
          as ⊆ ys ∧ bs ⊆ ys ∧ Plan r as v ∧ Plan r bs w ∧
          as.length + bs.length = ys.length ∧ v + w = u :=
        Classical.byContradiction (fun bad => ha ⟨hp,bad⟩)
      obtain ⟨as,bs,v,w,sa,sb,pa,pb,len,eq⟩ := split
      have posA := pa.1
      have posB := pb.1
      have left := ih as.length (by omega) as rfl v (fun T hT => hF T (sa hT)) pa
      have right := ih bs.length (by omega) bs rfl w (fun T hT => hF T (sb hT)) pb
      rw [← eq,← len,Nat.mul_add,Nat.mul_add]
      exact Nat.add_le_add left right

#print axioms atom_estimate

theorem proxy_plan (g : Coloring n k r) (hn : 0 < n)
    (bound : ∀ c, r * f n k r + mass (finRange n) (Active g c) ≤ n + r * B k k) :
    ∃ xs : List (Mask k), xs.length = n ∧ (∀ T ∈ xs, occurs g T) ∧
      Plan r xs (f n k r - B k k) := by
  let tag := fun x c => Active g c x
  let xs := (finRange n).map tag
  have len : xs.length = n := by simp [xs]
  refine ⟨xs,len,?_,⟨by omega,?_⟩⟩
  · intro T hT
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hT
    exact ⟨v,fun _ => Iff.rfl⟩
  · intro c
    have h := bound c
    have m := mass_complement (finRange n) (Active g c)
    rw [length_finRange] at m
    unfold xs
    rw [mass_map,Nat.mul_sub]
    change _ ≤ mass (finRange n) (fun v => ¬ Active g c v)
    omega

theorem profile_max {F : Mask k → Prop} (hf : ∃ T, F T) (hk : 0 < k) (b : Nat) :
    ∃ D, RationalProfile F b D ∧ ∀ d, RationalProfile F b d → d ≤ D := by
  obtain ⟨T,hT⟩ := hf
  have zero : RationalProfile F b 0 := ⟨fun _ => T,fun _ => hT,fun _ => Nat.zero_le _⟩
  obtain ⟨D,_,best,top⟩ := bounded_max (RationalProfile F b) zero (k*b)
  refine ⟨D,best,?_⟩
  intro d p
  apply top d _ p
  obtain ⟨mask,_,counts⟩ := p
  exact Nat.le_trans (counts ⟨0,hk⟩) (Nat.mul_le_mul_left k
    (Nat.le_trans (mass_le _ _) (Nat.le_of_eq length_finRange)))

/-- A globally admissible increment is witnessed by one coloring of
some order, not assumed optimal. -/
def Possible (k r b d : Nat) :=
  ∃ m, r ≤ m ∧ ∃ g : Coloring m k r, Admissible g ∧ RationalProfile (occurs g) b d

theorem global_max (hk : 0 < k) (hr : 0 < r) (b : Nat) :
    ∃ D, Possible k r b D ∧ ∀ d, Possible k r b d → d ≤ D := by
  let g : Coloring r k r := fun _ => ⟨0,hk⟩
  have zero : Possible k r b 0 :=
    ⟨r,Nat.le_refl _,g,constant_admissible _,
     fun _ c => Active g c ⟨0,hr⟩,fun _ => ⟨⟨0,hr⟩,fun _ => Iff.rfl⟩,
     fun _ => Nat.zero_le _⟩
  obtain ⟨D,_,best,top⟩ := bounded_max (Possible k r b) zero (k*b)
  refine ⟨D,best,?_⟩
  intro d p
  apply top d _ p
  obtain ⟨m,_,g,_,mask,_,counts⟩ := p
  exact Nat.le_trans (counts ⟨0,hk⟩) (Nat.mul_le_mul_left k
    (Nat.le_trans (mass_le _ _) (Nat.le_of_eq length_finRange)))

theorem universal_lower (hk : 0 < k) (hr : 2 ≤ r) {b D : Nat}
    (best : Possible k r b D) (n : Nat) :
    n / (r*k*b) * D ≤ f n k r := by
  obtain ⟨m,hm,g,_,mask,hmask,counts⟩ := best
  let rep := fun i => Classical.choose (hmask i)
  have spec (i : Fin b) (c : Fin k) : mask i c ↔ Active g c (rep i) :=
    Classical.choose_spec (hmask i) c
  let L := n/(r*k*b)
  let xs := copies ((finRange b).map rep) L
  have size : r*k*xs.length ≤ n := by
    unfold xs
    rw [copy_length,length_map,length_finRange,Nat.mul_left_comm]
    exact Nat.div_mul_le_self n (r*k*b)
  obtain ⟨c,ub⟩ := obstruction hk hr hm g xs size
  unfold xs at ub
  rw [copy_mass,mass_map,Nat.mul_left_comm k L] at ub
  have eq : (fun i => ¬ Active g c (rep i)) = (fun i => ¬ mask i c) :=
    funext (fun i => propext (not_congr (spec i c).symm))
  rw [eq] at ub
  exact Nat.le_trans (Nat.mul_le_mul_left L (counts c)) ub

theorem uniform_step (dic : DicksonProperty) (hk : 0 < k) (hr : 2 ≤ r) :
    ∃ P D : Nat, 0 < P ∧ (∀ n, (n/P)*D ≤ f n k r) ∧
      ∀ n, r ≤ n → ∃ d, d ≤ D ∧ P*(f n k r - B k k) ≤ d*n ∧
        f n k r + d ≤ f (n+P) k r := by
  obtain ⟨L,bound⟩ := atom_bound dic k r
  obtain ⟨b,hb,den⟩ := common_denominator L
  obtain ⟨D,best,top⟩ := global_max hk (by omega : 0 < r) b
  refine ⟨r*k*b,D,Nat.mul_pos (Nat.mul_pos (by omega) hk) hb,
    universal_lower hk hr best,?_⟩
  intro n hn
  obtain ⟨old,g,opt,ad,proxy,near⟩ := near_proxy hr hn hk
  have occ : ∃ T, occurs g T :=
    ⟨fun c => Active g c ⟨0,by omega⟩,⟨0,by omega⟩,fun _ => Iff.rfl⟩
  obtain ⟨d,hd,localMax⟩ := profile_max occ hk b
  obtain ⟨xs,len,supp,plan⟩ := proxy_plan g (by omega) near
  have h := atom_estimate bound den localMax supp plan
  rw [len] at h
  exact ⟨d,top _ ⟨n,hn,g,ad,hd⟩, h, from_rational_profile hr hn hk old g opt proxy b d hd⟩

#print axioms proxy_plan
#print axioms universal_lower
#print axioms uniform_step
end CaroYuster
namespace CaroYuster
variable {k r : Nat}

theorem grows (hk : r+1 ≤ k) (hr : 2 ≤ r) (M : Nat) :
    ∃ n, r ≤ n ∧ M < f n k r := by
  let n := r+1+(r+1)*(r*M+r*k*2^k)
  have hn : r ≤ n := by unfold n; omega
  refine ⟨n,hn,?_⟩
  have lo := f_lower_per_order (by omega : 0 < k) hr (by omega : r ≤ r+1) n
  have gap := Nat.mul_le_mul_left n (q_gap hk)
  rw [Nat.mul_succ] at lo
  apply Nat.lt_of_not_ge
  intro bad
  have h := Nat.mul_le_mul_left (r+1) (Nat.add_le_add (Nat.mul_le_mul_left r bad)
    (Nat.le_refl (r*k*2^k)))
  have contradiction : n ≤ (r+1)*(r*M+r*k*2^k) := by omega
  unfold n at contradiction
  omega

/-- Exact eventual affine periodicity for the Caro–Yuster extremum. -/
theorem periodicity (hk : r+1 ≤ k) (hr : 2 ≤ r) :
    ∃ P D N : Nat, 0 < P ∧ 0 < D ∧ r ≤ N ∧
      ∀ n, N ≤ n → f (n+P) k r = f n k r + D := by
  obtain ⟨P,D,hp,lo,step⟩ := uniform_step (@Dickson.dickson) (by omega : 0 < k) hr
  obtain ⟨N,hN,stable⟩ := AffinePeriod.affine_nat (fun n => f n k r) r P D (B k k) hp lo step
  obtain ⟨n,hn,hf⟩ := grows hk hr (B k k)
  obtain ⟨d,hd,big,_⟩ := step n hn
  have pos := Nat.mul_pos hp (show 0 < f n k r - B k k by omega)
  have pd : 0 < D := by
    by_cases e : d = 0
    · rw [e,Nat.zero_mul] at big; omega
    · omega
  exact ⟨P,D,N,hp,pd,hN,stable⟩

#print axioms grows
#print axioms periodicity
end CaroYuster
namespace CaroYuster
variable {k r P D N : Nat}

theorem eventual_le {x y C : Nat} (h : ∀ t, t*x ≤ t*y+C) : x ≤ y := by
  apply Nat.le_of_not_gt; intro gt
  have large := Nat.mul_le_mul_left (C+1) (show y+1 ≤ x from gt)
  rw [Nat.mul_succ] at large
  have small := h (C+1)
  omega

theorem iteration (period : ∀ n, N ≤ n → f (n+P) k r = f n k r + D)
    (t : Nat) : f (N+t*P) k r = f N k r + t*D := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul,← Nat.add_assoc,period _ (Nat.le_add_right _ _),ih,
      Nat.succ_mul,Nat.add_assoc]

theorem upper_slope (hk : 0 < k) (hr : 2 ≤ r) (hn : r ≤ N)
    (period : ∀ n, N ≤ n → f (n+P) k r = f n k r + D)
    {a b : Nat} (hz : z k r a b) : a*P + b*(r*D) ≤ b*P := by
  apply eventual_le (C := b*N+b*(r*B k k))
  intro t
  have ub := f_upper hk hr (Nat.le_trans hn (Nat.le_add_right N (t*P))) a b hz
  rw [iteration period t] at ub
  simp only [Nat.mul_add] at ub ⊢
  rw [Nat.mul_left_comm a t,Nat.mul_left_comm r t,Nat.mul_left_comm b t,
    Nat.mul_left_comm b t P] at ub
  omega

theorem lower_slope (hk : 0 < k) (hr : 2 ≤ r)
    (period : ∀ n, N ≤ n → f (n+P) k r = f n k r + D)
    (m : Nat) (hm : r ≤ m) : (P-r*D)*m ≤ P*q m k r := by
  rw [Nat.sub_mul]
  apply Nat.sub_le_iff_le_add.mpr
  apply eventual_le (C := N*q m k r + m*(r*f N k r) + m*(r*k*2^k))
  intro t
  have lo := f_lower_per_order hk hr hm (N+t*P)
  rw [iteration period t] at lo
  simp only [Nat.mul_add,Nat.add_mul] at lo ⊢
  rw [Nat.mul_assoc t P m,Nat.mul_assoc t P (q m k r),Nat.mul_left_comm r t,
    Nat.mul_left_comm m t,Nat.mul_comm m (r*D)] at lo
  omega

/-- Exact rational value of z from any eventual affine recurrence. -/
theorem exact_slope (hk : 0 < k) (hr : 2 ≤ r) (hn : r ≤ N) (hp : 0 < P)
    (period : ∀ n, N ≤ n → f (n+P) k r = f n k r + D) :
    r*D ≤ P ∧ ∀ a b, z k r a b ↔ 0 < b ∧ a*P ≤ b*(P-r*D) := by
  have hzero : z k r 0 1 := ⟨by decide,by intro m _; simp⟩
  have nonneg := upper_slope hk hr hn period hzero
  simp only [Nat.zero_mul,Nat.zero_add,Nat.one_mul] at nonneg
  refine ⟨nonneg,?_⟩
  intro a b
  constructor
  · intro hz
    have h := upper_slope hk hr hn period hz
    exact ⟨hz.1,by rw [Nat.mul_sub]; omega⟩
  · rintro ⟨hb,hab⟩
    refine ⟨hb,?_⟩
    intro m hm
    have e := Nat.mul_le_mul_right m hab
    have g := Nat.mul_le_mul_left b (lower_slope hk hr period m hm)
    apply Nat.le_of_mul_le_mul_left (c := P) _ hp
    rw [Nat.mul_comm a P,Nat.mul_assoc P a m,Nat.mul_assoc b _ m] at e
    rw [Nat.mul_left_comm b P] at g
    exact Nat.le_trans e g

/-- End-to-end exact periodicity and its exact rational slope. -/
theorem periodicity_with_slope (hk : r+1 ≤ k) (hr : 2 ≤ r) :
    ∃ P D N : Nat, 0 < P ∧ 0 < D ∧ r ≤ N ∧
      (∀ n, N ≤ n → f (n+P) k r = f n k r + D) ∧
      r*D ≤ P ∧ (∀ a b, z k r a b ↔ 0 < b ∧ a*P ≤ b*(P-r*D)) := by
  obtain ⟨P,D,N,hp,hd,hn,period⟩ := periodicity hk hr
  exact ⟨P,D,N,hp,hd,hn,period,exact_slope (by omega) hr hn hp period⟩

#print axioms exact_slope
#print axioms periodicity_with_slope
end CaroYuster
