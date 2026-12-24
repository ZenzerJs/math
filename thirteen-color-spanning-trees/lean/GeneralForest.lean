import Std
namespace GeneralForest
variable {N K : Nat}
local notation "V" => Fin N
local notation "C" => Fin K
local notation "Rel" => V → V → Prop
inductive Path (R : Rel) : V → V → Nat → Prop
  | nil (v : V) : Path R v v 0
  | cons {v w z : V} {n : Nat} : R v w → Path R w z n → Path R v z (n+1)
def Reach (R : Rel) (v w : V) : Prop := ∃ n, Path R v w n
theorem path_append {R : Rel} {v w z : V} {n m : Nat}
    (h : Path R v w n) (h' : Path R w z m) : Path R v z (n+m) := by
  induction h with
  | nil => simpa using h'
  | @cons v w x n e tail ih =>
    have h'' := Path.cons e (ih h')
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h''
theorem path_reverse {R : Rel} (hs : ∀ v w, R v w → R w v)
    {v w : V} {n : Nat} (h : Path R v w n) : Path R w v n := by
  induction h with
  | nil => exact Path.nil _
  | @cons v w z n e tail ih =>
    exact path_append ih (Path.cons (hs _ _ e) (Path.nil _))
theorem reach_refl (R : Rel) (v : V) : Reach R v v := ⟨0, Path.nil _⟩
theorem reach_edge {R : Rel} {v w : V} (h : R v w) : Reach R v w :=
  ⟨1, Path.cons h (Path.nil _)⟩
theorem reach_trans {R : Rel} {v w z : V} (h : Reach R v w) (h' : Reach R w z) :
    Reach R v z := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := h'
  exact ⟨n+m, path_append hn hm⟩
theorem reach_symm {R : Rel} (hs : ∀ v w, R v w → R w v)
    {v w : V} (h : Reach R v w) : Reach R w v := by
  obtain ⟨n, hp⟩ := h
  exact ⟨n, path_reverse hs hp⟩
theorem least_exists (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  classical
  obtain ⟨n,hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hsmall : ∃ m, m < n ∧ P m
    · obtain ⟨m, hm, hpm⟩ := hsmall
      exact ih m hm hpm
    · refine ⟨n, hn, ?_⟩
      intro m hm
      by_cases hlt : m < n
      · exact False.elim (hsmall ⟨m,hlt,hm⟩)
      · omega
theorem exists_root (R : Rel) (v : V) :
    ∃ r : V, Reach R v r ∧ ∀ w : V, Reach R v w → r.val ≤ w.val := by
  have h := least_exists (fun n => ∃ w : V, w.val = n ∧ Reach R v w)
    ⟨v.val, v, rfl, reach_refl R v⟩
  obtain ⟨n, ⟨r, hr, hre⟩, hmin⟩ := h
  refine ⟨r, hre, ?_⟩
  intro w hw
  rw [hr]
  exact hmin w.val ⟨w,rfl,hw⟩
noncomputable def root (R : Rel) (v : V) : V := Classical.choose (exists_root R v)
theorem root_reachable (R : Rel) (v : V) : Reach R v (root R v) :=
  (Classical.choose_spec (exists_root R v)).1
theorem root_min (R : Rel) (v w : V) (hw : Reach R v w) : (root R v).val ≤ w.val :=
  (Classical.choose_spec (exists_root R v)).2 w hw
theorem root_eq_of_reach {R : Rel} (hs : ∀ v w, R v w → R w v)
    {v w : V} (h : Reach R v w) : root R v = root R w := by
  have h1 := root_min R v (root R w) (reach_trans h (root_reachable R w))
  have h2 := root_min R w (root R v) (reach_trans (reach_symm hs h) (root_reachable R v))
  exact Fin.ext (by omega)
theorem reach_of_root_eq {R : Rel} (hs : ∀ v w, R v w → R w v)
    {v w : V} (h : root R v = root R w) : Reach R v w := by
  have hv := root_reachable R v
  rw [h] at hv
  exact reach_trans hv (reach_symm hs (root_reachable R w))
theorem root_idem {R : Rel} (hs : ∀ v w, R v w → R w v) (v : V) :
    root R (root R v) = root R v :=
  (root_eq_of_reach hs (root_reachable R v)).symm
theorem dist_exists (R : Rel) (v : V) :
    ∃ n, Path R v (root R v) n ∧ ∀ m, Path R v (root R v) m → n ≤ m :=
  least_exists _ (root_reachable R v)
noncomputable def dist (R : Rel) (v : V) : Nat := Classical.choose (dist_exists R v)
theorem dist_path (R : Rel) (v : V) : Path R v (root R v) (dist R v) :=
  (Classical.choose_spec (dist_exists R v)).1
theorem dist_min (R : Rel) (v : V) (m : Nat) (h : Path R v (root R v) m) :
    dist R v ≤ m := (Classical.choose_spec (dist_exists R v)).2 m h
theorem dist_zero_of_root {R : Rel} {v : V} (h : root R v = v) : dist R v = 0 := by
  have hp : Path R v (root R v) 0 := Eq.mpr (congrArg (fun w => Path R v w 0) h) (Path.nil v)
  have hmin := dist_min R v 0 hp
  omega
theorem root_of_path_zero {R : Rel} {v w : V} (h : Path R v w 0) : v = w := by
  cases h
  rfl
theorem path_succ_decomp {R : Rel} {v r : V} {n : Nat} (h : Path R v r (n+1)) :
    ∃ w, R v w ∧ Path R w r n := by
  cases h with
  | cons e tail => exact ⟨_,e,tail⟩
theorem next_exists {R : Rel} (hs : ∀ v w, R v w → R w v) (v : V)
    (hv : v ≠ root R v) : ∃ w, R v w ∧ dist R w < dist R v := by
  have hp := dist_path R v
  cases hd : dist R v with
  | zero =>
    rw [hd] at hp
    exact False.elim (hv (root_of_path_zero hp))
  | succ n =>
    rw [hd] at hp
    obtain ⟨w,e,tail⟩ := path_succ_decomp hp
    have hr := root_eq_of_reach hs (reach_edge e)
    rw [hr] at tail
    exact ⟨w, e, by have hh := dist_min R w n tail; omega⟩
noncomputable def parent (R : Rel) (hs : ∀ v w, R v w → R w v) (v : V) : Option V :=
  if h : v = root R v then none else some (Classical.choose (next_exists hs v h))
theorem parent_none_iff {R : Rel} (hs : ∀ v w, R v w → R w v) (v : V) :
    parent R hs v = none ↔ v = root R v := by
  unfold parent
  split
  · rename_i h
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rename_i h
    constructor
    · intro hf
      contradiction
    · intro hf
      exact False.elim (h hf)
theorem parent_sound {R : Rel} (hs : ∀ v w, R v w → R w v) {v w : V}
    (hp : parent R hs v = some w) : R v w ∧ dist R w < dist R v := by
  unfold parent at hp
  split at hp
  · contradiction
  · rename_i hv
    have h := Classical.choose_spec (next_exists hs v hv)
    have heq := Option.some.inj hp
    rw [heq] at h
    exact h
def bucket (f : V → V) (l : V) : List V :=
  (List.finRange N).filter (fun v => f v == l)
def componentCount (f : V → V) : Nat :=
  (((List.finRange N).map (fun l => (bucket f l).length)).filter (fun n => 0 < n)).length
def colourRel (colour : V → V → C) (c : C) : Rel := fun v w => colour v w = c
theorem colourRel_symm (colour : V → V → C) (hs : ∀ v w, colour v w = colour w v) (c : C) :
    ∀ v w, colourRel colour c v w → colourRel colour c w v := by
  intro v w he
  unfold colourRel at he ⊢
  exact (hs w v).trans he
noncomputable def components (colour : V → V → C) (c : C) : V → V :=
  root (colourRel colour c)
theorem components_consistent (colour : V → V → C) (hs : ∀ v w, colour v w = colour w v) :
    ∀ v w, components colour (colour v w) v = components colour (colour v w) w := by
  intro v w
  exact root_eq_of_reach (colourRel_symm colour hs _) (reach_edge (R := colourRel colour (colour v w)) rfl)
theorem bucket_root_iff (colour : V → V → C) (hs : ∀ v w, colour v w = colour w v)
    (c : C) (l : V) :
    0 < (bucket (components colour c) l).length ↔
    l = root (colourRel colour c) l := by
  rw [List.length_pos_iff]
  constructor
  · intro h
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ h
    have he := (List.mem_filter.mp hv).2
    have he' : root (colourRel colour c) v = l := by
      simpa [components] using he
    have hi := root_idem (colourRel_symm colour hs c) v
    rw [he'] at hi
    exact hi.symm
  · intro h
    apply List.ne_nil_of_mem (a := l)
    exact List.mem_filter.mpr ⟨List.mem_finRange _, by simpa [components] using h.symm⟩
theorem none_pred {α : Type} (p : Option α) : (!p.isSome) = true ↔ p = none := by
  cases p <;> simp
theorem partition_count {α : Type} (p : α → Bool) (vs : List α) :
    (vs.filter p).length + (vs.filter (fun v => !p v)).length = vs.length := by
  induction vs with
  | nil => rfl
  | cons a vs ih =>
    cases hp : p a <;> simp [hp] <;> omega
theorem forest_count_exact (colour : V → V → C) (hs : ∀ v w, colour v w = colour w v) (c : C) :
    ((List.finRange N).filter (fun v => (parent (colourRel colour c) (colourRel_symm colour hs c) v).isSome)).length =
      N - componentCount (components colour c) := by
  let p := parent (colourRel colour c) (colourRel_symm colour hs c)
  have hp : componentCount (components colour c) =
      ((List.finRange N).filter (fun v => !(p v).isSome)).length := by
    unfold componentCount
    rw [List.filter_map, List.length_map]
    have hf : ((List.finRange N).filter ((fun n : Nat => decide (0 < n)) ∘
         (fun l => (bucket (components colour c) l).length))) =
        (List.finRange N).filter (fun v => !(p v).isSome) := by
      apply List.filter_congr
      intro l _
      apply Bool.eq_iff_iff.mpr
      rw [Function.comp_apply, decide_eq_true_eq, bucket_root_iff colour hs,
        none_pred, parent_none_iff]
    exact congrArg List.length hf
  have ht := partition_count (fun v => (p v).isSome) (List.finRange N)
  rw [List.length_finRange, ← hp] at ht
  change ((List.finRange N).filter (fun v => (p v).isSome)).length = N - componentCount (components colour c)
  omega
variable [NeZero N]
noncomputable def anchor (R : Rel) : V := root R 0
noncomputable def extendParent (R : Rel) (hs : ∀ v w, R v w → R w v) (v : V) : Option V :=
  match parent R hs v with
  | some w => some w
  | none => if v = anchor R then none else some (anchor R)
noncomputable def extendHeight (R : Rel) (v : V) : Nat :=
  if v = anchor R then 0 else dist R v + 1
theorem anchor_none (R : Rel) (hs : ∀ v w, R v w → R w v) :
    parent R hs (anchor R) = none := by
  apply (parent_none_iff hs _).mpr
  exact (root_idem hs 0).symm
theorem extend_preserves {R : Rel} (hs : ∀ v w, R v w → R w v) {v w : V}
    (hp : parent R hs v = some w) : extendParent R hs v = some w := by
  simp [extendParent, hp]
theorem extend_one_root {R : Rel} (hs : ∀ v w, R v w → R w v) (v : V) :
    extendParent R hs v = none ↔ v = anchor R := by
  constructor
  · intro hp
    unfold extendParent at hp
    split at hp
    · contradiction
    · split at hp
      · assumption
      · contradiction
  · intro hv
    subst v
    simp [extendParent, anchor_none _ hs]
theorem extend_decreases {R : Rel} (hs : ∀ v w, R v w → R w v) {v w : V}
    (hp : extendParent R hs v = some w) : extendHeight R w < extendHeight R v := by
  have hv : v ≠ anchor R := by
    intro h
    have hn := (extend_one_root hs v).mpr h
    rw [hn] at hp
    contradiction
  unfold extendParent at hp
  split at hp
  · rename_i w' hpar
    have hd := (parent_sound hs hpar).2
    have he := Option.some.inj hp
    subst w
    by_cases hw : w' = anchor R
    · simp [extendHeight, hv, hw]
    · simp [extendHeight, hv, hw]
      omega
  · split at hp
    · contradiction
    · have hw := Option.some.inj hp
      subst w
      simp [extendHeight, hv]
def chosenColour (colour : V → V → C) (c : C) (p : V → Option V) (v : V) : Bool :=
  match p v with
  | none => false
  | some w => decide (colour v w = c)
theorem filter_length_mono {α : Type} (vs : List α) (p q : α → Bool)
    (h : ∀ v, p v = true → q v = true) : (vs.filter p).length ≤ (vs.filter q).length := by
  induction vs with
  | nil => simp
  | cons a vs ih =>
    cases hp : p a
    · cases hq : q a <;> simp [hp,hq] <;> omega
    · have hq := h a hp
      simp [hp,hq]
      exact ih
theorem extension_keeps_colour (colour : V → V → C) (hs : ∀ v w, colour v w = colour w v)
    (c : C) :
    ((List.finRange N).filter (fun v => (parent (colourRel colour c) (colourRel_symm colour hs c) v).isSome)).length ≤
      ((List.finRange N).filter (chosenColour colour c
        (extendParent (colourRel colour c) (colourRel_symm colour hs c)))).length := by
  apply filter_length_mono
  intro v hv
  cases hp : parent (colourRel colour c) (colourRel_symm colour hs c) v with
  | none => simp [hp] at hv
  | some w =>
    have he := extend_preserves (colourRel_symm colour hs c) hp
    have hc := (parent_sound (colourRel_symm colour hs c) hp).1
    simp [chosenColour, he, colourRel] at hc ⊢
    exact hc

/-- For every given colour, exact component rank is realized or exceeded
by a rooted spanning parent tree of the complete graph. -/
theorem monochromatic_tree_lower (colour : V → V → C)
    (hs : ∀ v w, colour v w = colour w v) (c : C) :
    ∃ p : V → Option V, ∃ height : V → Nat, ∃ r : V,
      (∀ v, p v = none ↔ v = r) ∧
      (∀ v w, p v = some w → height w < height v) ∧
      N - componentCount (components colour c) ≤
        ((List.finRange N).filter (chosenColour colour c p)).length := by
  refine ⟨extendParent (colourRel colour c) (colourRel_symm colour hs c),
    extendHeight (colourRel colour c), anchor (colourRel colour c), ?_, ?_, ?_⟩
  · exact extend_one_root _
  · intro v w hp
    exact extend_decreases _ hp
  · have hkeep := extension_keeps_colour colour hs c
    rw [forest_count_exact colour hs c] at hkeep
    exact hkeep
def restrictParent (colour : V → V → C) (c : C) (p : V → Option V) (v : V) : Option V :=
  match p v with
  | none => none
  | some w => if colour v w = c then some w else none
omit [NeZero N] in theorem restriction_sound (colour : V → V → C) (c : C) (p : V → Option V) {v w : V}
    (he : restrictParent colour c p v = some w) : p v = some w ∧ colour v w = c := by
  cases hp : p v with
  | none => simp [restrictParent,hp] at he
  | some u =>
    by_cases hh : colour v u = c
    · simp [restrictParent,hp,hh] at he
      subst w
      exact ⟨rfl,hh⟩
    · simp [restrictParent,hp,hh] at he
omit [NeZero N] in theorem restriction_pred (colour : V → V → C) (c : C) (p : V → Option V) (v : V) :
    (restrictParent colour c p v).isSome = chosenColour colour c p v := by
  cases hp : p v with
  | none => simp [restrictParent,chosenColour,hp]
  | some w =>
    by_cases hh : colour v w = c <;> simp [restrictParent,chosenColour,hp,hh]
omit [NeZero N] in theorem parent_reaches_root_label (colour : V → V → C)
    (hs : ∀ v w, colour v w = colour w v) (c : C) (p : V → Option V) (ht : V → Nat)
    (h : ∀ v w, p v = some w → ht w < ht v ∧ colour v w = c)
    (v : V) : ∃ w : V, p w = none ∧ components colour c w = components colour c v := by
  induction hn : ht v using Nat.strongRecOn generalizing v with
  | ind n ih =>
    cases he : p v with
    | none => exact ⟨v,he,rfl⟩
    | some w =>
      have hh := h v w he
      obtain ⟨u,hu,hcomp⟩ := ih (ht w) (by omega) w rfl
      have hr := root_eq_of_reach (colourRel_symm colour hs c) (reach_edge (R := colourRel colour c) hh.2)
      exact ⟨u,hu,hcomp.trans hr.symm⟩
noncomputable def rootList (colour : V → V → C) (c : C) : List V :=
  (List.finRange N).filter (fun v => v == components colour c v)
omit [NeZero N] in theorem rootList_count (colour : V → V → C) (hs : ∀ v w, colour v w = colour w v) (c : C) :
    (rootList colour c).length = componentCount (components colour c) := by
  unfold rootList componentCount
  rw [List.filter_map,List.length_map]
  have h : (List.finRange N).filter (fun v => v == components colour c v) =
      (List.finRange N).filter ((fun n : Nat => decide (0 < n)) ∘ (fun l => (bucket (components colour c) l).length)) := by
    apply List.filter_congr
    intro v _
    apply Bool.eq_iff_iff.mpr
    rw [Function.comp_apply,decide_eq_true_eq,bucket_root_iff colour hs]
    simp [components]
  exact congrArg List.length h
omit [NeZero N] in theorem mono_parent_upper (colour : V → V → C) (hs : ∀ v w, colour v w = colour w v)
    (c : C) (p : V → Option V) (ht : V → Nat)
    (h : ∀ v w, p v = some w → ht w < ht v ∧ colour v w = c) :
    ((List.finRange N).filter (fun v => (p v).isSome)).length ≤ N - componentCount (components colour c) := by
  classical
  let f (v : V) := Classical.choose (parent_reaches_root_label colour hs c p ht h v)
  have hf (v : V) : p (f v) = none ∧ components colour c (f v) = components colour c v :=
    Classical.choose_spec (parent_reaches_root_label colour hs c p ht h v)
  have hnd : ((rootList colour c).map f).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    have hroots : ∀ v ∈ rootList colour c, v = components colour c v := by
      intro v hv
      exact of_decide_eq_true (List.mem_filter.mp hv).2
    have hdn : (rootList colour c).Nodup := List.filter_sublist.nodup (List.nodup_finRange N)
    exact hdn.imp_of_mem (fun ha hb hne heq => hne ((hroots _ ha).trans
      ((hf _).2.symm.trans ((congrArg (components colour c) heq).trans ((hf _).2.trans (hroots _ hb).symm)))))
  have hsub : ((rootList colour c).map f) ⊆ (List.finRange N).filter (fun v => !(p v).isSome) := by
    intro v hv
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hv
    exact List.mem_filter.mpr ⟨List.mem_finRange _,by simp [(hf w).1]⟩
  have hle := hnd.length_le_of_subset hsub
  rw [List.length_map,rootList_count colour hs] at hle
  have htotal := partition_count (fun v => (p v).isSome) (List.finRange N)
  rw [List.length_finRange] at htotal
  omega
omit [NeZero N] in theorem monochromatic_tree_upper (colour : V → V → C) (hs : ∀ v w, colour v w = colour w v)
    (c : C) (p : V → Option V) (ht : V → Nat)
    (h : ∀ v w, p v = some w → ht w < ht v) :
    ((List.finRange N).filter (chosenColour colour c p)).length ≤ N - componentCount (components colour c) := by
  have hu := mono_parent_upper colour hs c (restrictParent colour c p) ht (fun v w he => by
    obtain ⟨hp,hc⟩ := restriction_sound colour c p he
    exact ⟨h v w hp,hc⟩)
  have he : (List.finRange N).filter (fun v => (restrictParent colour c p v).isSome) =
      (List.finRange N).filter (chosenColour colour c p) :=
    List.filter_congr (fun v _ => restriction_pred colour c p v)
  rwa [he] at hu
/-- For any finite nonempty vertex set and any colour, maximum monochromatic
edge count in rooted spanning trees is exactly n minus component count. -/
theorem monochromatic_tree_exact (colour : V → V → C)
    (hs : ∀ v w, colour v w = colour w v) (c : C) :
    (∀ (p : V → Option V) (ht : V → Nat), (∀ v w, p v = some w → ht w < ht v) →
      ((List.finRange N).filter (chosenColour colour c p)).length ≤ N - componentCount (components colour c)) ∧
    (∃ p : V → Option V, ∃ ht : V → Nat, ∃ root : V,
      (∀ v, p v = none ↔ v = root) ∧ (∀ v w, p v = some w → ht w < ht v) ∧
      ((List.finRange N).filter (chosenColour colour c p)).length = N - componentCount (components colour c)) := by
  refine ⟨monochromatic_tree_upper colour hs c, ?_⟩
  obtain ⟨p,ht,r,hr,hh,hlo⟩ := monochromatic_tree_lower colour hs c
  have hu := monochromatic_tree_upper colour hs c p ht hh
  exact ⟨p,ht,r,hr,hh,by omega⟩
#print axioms monochromatic_tree_exact
#print axioms monochromatic_tree_lower
end GeneralForest
