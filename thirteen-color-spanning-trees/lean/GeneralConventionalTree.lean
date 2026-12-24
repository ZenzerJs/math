import GeneralForestSignatureBridge
namespace GeneralForest.Tree
variable {N K : Nat}
local notation "V" => Fin N
local notation "C" => Fin K
local notation "Rel" => V → V → Prop
abbrev Colouring (N K : Nat) := Fin N → Fin N → Fin K
local notation "Col" => Colouring N K
def SymmetricColouring (colour : Col) : Prop := ∀ v w, colour v w = colour w v
open GeneralForest
/-- A rooted spanning tree presentation on the full N-vertex set.
Each vertex except r has exactly one parent, and height strictly decreases
along parent edges. Hence following parents from any vertex terminates at r,
no edge cycle occurs, and all vertices lie in the same tree. -/
def ParentTree (p : V → Option V) (height : V → Nat) (r : V) : Prop :=
  (∀ v, p v = none ↔ v = r) ∧ (∀ v w, p v = some w → height w < height v)
theorem no_parent_loop {p : V → Option V} {height : V → Nat} {r v : V}
    (ht : ParentTree p height r) : p v ≠ some v := by
  intro h
  have hh := ht.2 v v h
  omega
theorem parent_no_reverse {p : V → Option V} {height : V → Nat} {r v w : V}
    (ht : ParentTree p height r) (h : p v = some w) : p w ≠ some v := by
  intro he
  have h1 := ht.2 v w h
  have h2 := ht.2 w v he
  omega
theorem follows_root {p : V → Option V} {height : V → Nat} {r : V}
    (ht : ParentTree p height r) (v : V) :
    GeneralForest.Reach (fun a b => p a = some b) v r := by
  induction hn : height v using Nat.strongRecOn generalizing v with
  | ind n ih =>
    cases hp : p v with
    | none =>
      have hv := (ht.1 v).mp hp
      subst v
      exact GeneralForest.reach_refl _ _
    | some w =>
      have he := ht.2 v w hp
      exact GeneralForest.reach_trans (GeneralForest.reach_edge hp) (ih (height w) (by omega) w rfl)
def UndirectedEdge (p : V → Option V) : Rel :=
  fun v w => p v = some w ∨ p w = some v
theorem parent_path_is_undirected {p : V → Option V} {v w : V} {n : Nat}
    (h : GeneralForest.Path (fun a b => p a = some b) v w n) :
    GeneralForest.Path (UndirectedEdge p) v w n := by
  induction h with
  | nil => exact GeneralForest.Path.nil _
  | cons e _ ih => exact GeneralForest.Path.cons (Or.inl e) ih
theorem parent_connected {p : V → Option V} {height : V → Nat} {r : V}
    (ht : ParentTree p height r) (v w : V) :
    GeneralForest.Reach (UndirectedEdge p) v w := by
  obtain ⟨n,hv⟩ := follows_root ht v
  obtain ⟨m,hw⟩ := follows_root ht w
  have hs : ∀ a b, UndirectedEdge p a b → UndirectedEdge p b a := by
    intro a b h
    exact h.symm
  exact GeneralForest.reach_trans ⟨n,parent_path_is_undirected hv⟩
    (GeneralForest.reach_symm hs ⟨m,parent_path_is_undirected hw⟩)
theorem finite_height_max (height : V → Nat) (l : List V) (hl : l ≠ []) :
    ∃ v ∈ l, ∀ w ∈ l, height w ≤ height v := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    by_cases h : l = []
    · subst l
      exact ⟨a, by simp, by simp⟩
    · obtain ⟨v,hv,hmax⟩ := ih h
      by_cases ha : height a ≤ height v
      · refine ⟨v, by simp [hv], ?_⟩
        intro w hw
        rcases List.mem_cons.mp hw with h | h
        · simpa [h] using ha
        · exact hmax w h
      · refine ⟨a, by simp, ?_⟩
        intro w hw
        rcases List.mem_cons.mp hw with h | h
        · simp [h]
        · have hh := hmax w h
          omega
/-- A parent tree has no nonempty finite subgraph all of whose vertices
have two distinct neighbours inside it. In particular no simple cycle
of the associated undirected edges can exist. -/
theorem parent_acyclic {p : V → Option V} {height : V → Nat} {r : V}
    (ht : ParentTree p height r) (l : List V) (hl : l ≠ []) :
    ¬ (∀ v ∈ l, ∃ a ∈ l, ∃ b ∈ l,
      a ≠ b ∧ UndirectedEdge p v a ∧ UndirectedEdge p v b) := by
  intro hc
  obtain ⟨v,hv,hmax⟩ := finite_height_max height l hl
  obtain ⟨a,ha,b,hb,hab,he1,he2⟩ := hc v hv
  have h1 := hmax a ha
  have h2 := hmax b hb
  have hp1 : p v = some a := by
    rcases he1 with h | h
    · exact h
    · have hh := ht.2 a v h
      omega
  have hp2 : p v = some b := by
    rcases he2 with h | h
    · exact h
    · have hh := ht.2 b v h
      omega
  exact hab (Option.some.inj (hp1.symm.trans hp2))
def colourEdges (colour : Col) (c : C) (p : V → Option V) : Nat :=
  ((List.finRange N).filter (GeneralForest.chosenColour colour c p)).length
local notation "E" => V × V
local notation "vertices" => List.finRange N
def canon (v w : V) : E := if v ≤ w then (v,w) else (w,v)
theorem canon_symm (v w : V) : canon v w = canon w v := by
  unfold canon
  by_cases h : v = w
  · subst w
    rfl
  · by_cases hlt : v < w
    · have h1 : v ≤ w := Fin.le_of_lt hlt
      have h2 : ¬ w ≤ v := by simp_all [Fin.le_def, Fin.lt_def, Fin.ext_iff] <;> omega
      simp [h1, h2]
    · have h1 : ¬ v ≤ w := by simp_all [Fin.le_def, Fin.lt_def, Fin.ext_iff] <;> omega
      have h2 : w ≤ v := by simp_all [Fin.le_def, Fin.lt_def, Fin.ext_iff] <;> omega
      simp [h1,h2]
def pairs : List V → List E
  | [] => []
  | v::vs => vs.map (canon v) ++ pairs vs
theorem pairs_mem {vs : List V} {v w : V} (hv : v ∈ vs) (hw : w ∈ vs) (hne : v ≠ w) :
    canon v w ∈ pairs vs := by
  induction vs with
  | nil => simp at hv
  | cons a vs ih =>
    simp only [pairs, List.mem_append, List.mem_map]
    rcases List.mem_cons.mp hv with hv | hv
    · subst v
      rcases List.mem_cons.mp hw with hw | hw
      · exact False.elim (hne hw.symm)
      · exact Or.inl ⟨w, hw, rfl⟩
    · rcases List.mem_cons.mp hw with hw | hw
      · subst w
        exact Or.inl ⟨v, hv, canon_symm _ _⟩
      · exact Or.inr (ih hv hw)
theorem pairs_repr {vs : List V} {e : E} (he : e ∈ pairs vs) :
    ∃ v ∈ vs, ∃ w ∈ vs, e = canon v w := by
  induction vs with
  | nil => simp [pairs] at he
  | cons v vs ih =>
    simp only [pairs, List.mem_append, List.mem_map] at he
    rcases he with ⟨w, hw, h⟩ | he
    · exact ⟨v, by simp, w, by simp [hw], h.symm⟩
    · obtain ⟨a, ha, b, hb, h⟩ := ih he
      exact ⟨a, by simp [ha], b, by simp [hb], h⟩
theorem canon_injective (a x y : V) (h : canon a x = canon a y) : x = y := by
  unfold canon at h
  split at h <;> split at h
  · exact congrArg Prod.snd h
  · exact (congrArg Prod.snd h).trans (congrArg Prod.fst h)
  · exact (congrArg Prod.fst h).trans (congrArg Prod.snd h)
  · exact congrArg Prod.fst h
theorem canon_has_a (a x : V) : (canon a x).1 = a ∨ (canon a x).2 = a := by
  unfold canon
  split <;> simp
theorem endpoint_mem (u v a : V) (h : (canon u v).1 = a ∨ (canon u v).2 = a) :
    a = u ∨ a = v := by
  unfold canon at h
  split at h
  · rcases h with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · rcases h with h | h
    · exact Or.inr h.symm
    · exact Or.inl h.symm
theorem pairs_nodup (vs : List V) (h : vs.Nodup) : (pairs vs).Nodup := by
  induction vs with
  | nil => simp [pairs]
  | cons a vs ih =>
    obtain ⟨ha, hvs⟩ := List.nodup_cons.mp h
    simp only [pairs, List.nodup_append]
    refine ⟨?_, ih hvs, ?_⟩
    · rw [List.Nodup, List.pairwise_map]
      exact hvs.imp (fun hne heq => hne (canon_injective a _ _ heq))
    · intro e he e' he' heq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp he
      obtain ⟨u, hu, v, hv, rfl⟩ := pairs_repr he'
      have h := canon_has_a a w
      rw [heq] at h
      rcases endpoint_mem u v a h with h | h
      · exact ha (h ▸ hu)
      · exact ha (h ▸ hv)
theorem no_loop_general (vs : List V) (h : vs.Nodup) (v : V) : canon v v ∉ pairs vs := by
  induction vs with
  | nil => simp [pairs]
  | cons a vs ih =>
    obtain ⟨ha, hvs⟩ := List.nodup_cons.mp h
    intro hm
    simp only [pairs, List.mem_append, List.mem_map] at hm
    rcases hm with ⟨w, hw, heq⟩ | hm
    · have heq' : canon a w = (v,v) := by simpa [canon] using heq
      unfold canon at heq'
      split at heq'
      · have h1 : a = v := congrArg Prod.fst heq'
        have h2 : w = v := congrArg Prod.snd heq'
        exact ha (h1.trans h2.symm ▸ hw)
      · have h1 : w = v := congrArg Prod.fst heq'
        have h2 : a = v := congrArg Prod.snd heq'
        exact ha (h2.trans h1.symm ▸ hw)
    · exact ih hvs hm
theorem pairs_no_loop : ∀ v : V, canon v v ∉ pairs vertices :=
  no_loop_general vertices (List.nodup_finRange N)


theorem allPairs_nodup : (pairs vertices).Nodup := pairs_nodup vertices (List.nodup_finRange N)
/-- A simple path lists distinct vertices; the first and last vertices
are its two indicated endpoints. -/
inductive SimplePath (R : Rel) : V → V → List V → Prop
  | nil (v : V) : SimplePath R v v [v]
  | cons {v w z : V} {l : List V} :
      R v w → SimplePath R w z l → v ∉ l → SimplePath R v z (v::l)
theorem simple_nonempty {R : Rel} {v w : V} {l : List V}
    (hp : SimplePath R v w l) : l ≠ [] := by
  cases hp <;> simp
theorem simple_first {R : Rel} {v w : V} {l : List V}
    (hp : SimplePath R v w l) : v ∈ l := by
  cases hp <;> simp
theorem simple_last {R : Rel} {v w : V} {l : List V}
    (hp : SimplePath R v w l) : w ∈ l := by
  induction hp with
  | nil => simp
  | cons _ _ _ ih => simp [ih]
theorem simple_nodup {R : Rel} {v w : V} {l : List V}
    (hp : SimplePath R v w l) : l.Nodup := by
  induction hp with
  | nil => simp
  | cons _ _ hn ih => exact List.nodup_cons.mpr ⟨hn,ih⟩
theorem simple_suffix {R : Rel} {v w x : V} {l : List V}
    (hp : SimplePath R v w l) (hx : x ∈ l) : ∃ l', SimplePath R x w l' := by
  induction hp with
  | nil =>
    have h := List.mem_singleton.mp hx
    subst x
    exact ⟨_,SimplePath.nil _⟩
  | @cons v u w l he hp hn ih =>
    rcases List.mem_cons.mp hx with h | h
    · subst x
      exact ⟨_, SimplePath.cons he hp hn⟩
    · exact ih h
theorem simple_of_path {R : Rel} {v w : V} {n : Nat}
    (hp : Path R v w n) : ∃ l, SimplePath R v w l := by
  induction hp with
  | nil => exact ⟨_, SimplePath.nil _⟩
  | @cons v u w n he hp ih =>
    obtain ⟨l,hl⟩ := ih
    by_cases h : v ∈ l
    · exact simple_suffix hl h
    · exact ⟨_,SimplePath.cons he hl h⟩
theorem simple_mono {R S : Rel} (h : ∀ v w, R v w → S v w)
    {v w : V} {l : List V} (hp : SimplePath R v w l) : SimplePath S v w l := by
  induction hp with
  | nil => exact SimplePath.nil _
  | cons he _ hn ih => exact SimplePath.cons (h _ _ he) ih hn
theorem simple_long {R : Rel} {v w : V} {l : List V}
    (hp : SimplePath R v w l) (hne : v ≠ w) (he : ¬ R v w) : 3 ≤ l.length := by
  cases hp with
  | nil => contradiction
  | @cons v u w l hh ht hn =>
    cases ht with
    | nil => contradiction
    | @cons u a w l hh ht hn =>
      have hlen := List.length_pos_iff.mpr (simple_nonempty ht)
      simp only [List.length_cons]
      omega
/-- A simple cycle consists of a simple path through at least three
distinct vertices with an additional edge from its last vertex to its first. -/
def HasCycle (R : Rel) : Prop :=
  ∃ v w l, SimplePath R v w l ∧ 3 ≤ l.length ∧ R w v
theorem simple_next {R : Rel} {v w : V} {l : List V}
    (hp : SimplePath R v w l) (hne : v ≠ w) : ∃ a ∈ l, R v a := by
  cases hp with
  | nil => contradiction
  | @cons v a w l he hp hn =>
    exact ⟨a,List.mem_cons_of_mem _ (simple_first hp),he⟩
theorem simple_prev {R : Rel} (hs : ∀ a b, R a b → R b a)
    {v w : V} {l : List V} (hp : SimplePath R v w l) (hne : v ≠ w) :
    ∃ a ∈ l, R w a := by
  induction hp with
  | nil => contradiction
  | @cons v u w l he hp hn ih =>
    by_cases huw : u = w
    · subst u
      exact ⟨v,by simp,hs _ _ he⟩
    · obtain ⟨a,ha,hadj⟩ := ih huw
      exact ⟨a,List.mem_cons_of_mem _ ha,hadj⟩
theorem simple_internal {R : Rel} (hs : ∀ a b, R a b → R b a)
    {v w x : V} {l : List V} (hp : SimplePath R v w l)
    (hx : x ∈ l) (hv : x ≠ v) (hw : x ≠ w) :
    ∃ a ∈ l, ∃ b ∈ l, a ≠ b ∧ R x a ∧ R x b := by
  induction hp with
  | nil => exact False.elim (hv (List.mem_singleton.mp hx))
  | @cons v u w l he hp hn ih =>
    have htail : x ∈ l := by
      rcases List.mem_cons.mp hx with hx | hx
      · contradiction
      · exact hx
    by_cases hu : x = u
    · subst x
      obtain ⟨b,hb,hbe⟩ := simple_next hp hw
      exact ⟨v,by simp,b,List.mem_cons_of_mem _ hb,fun h => hn (h ▸ hb),hs _ _ he,hbe⟩
    · obtain ⟨a,ha,b,hb,hab,he1,he2⟩ := ih htail hu hw
      exact ⟨a,List.mem_cons_of_mem _ ha,b,List.mem_cons_of_mem _ hb,hab,he1,he2⟩
theorem simple_end_ne {R : Rel} {v w : V} {l : List V}
    (hp : SimplePath R v w l) (hlen : 3 ≤ l.length) : v ≠ w := by
  cases hp with
  | nil => simp at hlen
  | cons _ ht hn =>
    intro h
    exact hn (h ▸ simple_last ht)
theorem simple_next_ne_end {R : Rel} {v w : V} {l : List V}
    (hp : SimplePath R v w l) (hlen : 3 ≤ l.length) :
    ∃ a ∈ l, a ≠ w ∧ R v a := by
  cases hp with
  | nil => simp at hlen
  | @cons v u w l he hp hn =>
    refine ⟨u,List.mem_cons_of_mem _ (simple_first hp),?_,he⟩
    cases hp with
    | nil => simp at hlen
    | cons _ ht hnot =>
      intro h
      exact hnot (h ▸ simple_last ht)
theorem simple_prev_ne_start {R : Rel} (hs : ∀ a b, R a b → R b a)
    {v w : V} {l : List V} (hp : SimplePath R v w l) (hlen : 3 ≤ l.length) :
    ∃ a ∈ l, a ≠ v ∧ R w a := by
  cases hp with
  | nil => simp at hlen
  | @cons v u w l he hp hn =>
    have hne : u ≠ w := by
      cases hp with
      | nil => simp at hlen
      | cons _ ht hnot =>
        intro h
        exact hnot (h ▸ simple_last ht)
    obtain ⟨a,ha,he⟩ := simple_prev hs hp hne
    exact ⟨a,List.mem_cons_of_mem _ ha,fun h => hn (h ▸ ha),he⟩
theorem cycle_min_degree {R : Rel} (hs : ∀ a b, R a b → R b a)
    {v w : V} {l : List V} (hp : SimplePath R v w l) (hlen : 3 ≤ l.length)
    (hc : R w v) :
    ∀ x ∈ l, ∃ a ∈ l, ∃ b ∈ l, a ≠ b ∧ R x a ∧ R x b := by
  intro x hx
  by_cases hv : x = v
  · subst x
    obtain ⟨a,ha,hane,he⟩ := simple_next_ne_end hp hlen
    exact ⟨a,ha,w,simple_last hp,hane,he,hs _ _ hc⟩
  · by_cases hw : x = w
    · subst x
      obtain ⟨a,ha,hane,he⟩ := simple_prev_ne_start hs hp hlen
      exact ⟨a,ha,v,simple_first hp,hane,he,hc⟩
    · exact simple_internal hs hp hx hv hw
def GraphTree (R : Rel) : Prop :=
  (∀ v w, R v w → R w v) ∧ (∀ v, ¬R v v) ∧
  (∀ v w, Reach R v w) ∧ ¬ HasCycle R
theorem parent_subset (R : Rel) (hs : ∀ v w, R v w → R w v) :
    ∀ v w, UndirectedEdge (parent R hs) v w → R v w := by
  intro v w h
  rcases h with h | h
  · exact (parent_sound hs h).1
  · exact hs w v (parent_sound hs h).1
/-- Root and orient a conventional connected simple acyclic graph. Shortest
paths to its least vertex give the candidate parent subgraph. If any original
edge is missing, the connected parent subgraph supplies a simple path between
its endpoints; loop erasure above gives distinct vertices. The omitted edge
would close a simple cycle of length at least three, a contradiction. -/
theorem graph_tree_rooted [NeZero N] (R : Rel) (ht : GraphTree R) :
    ∃ p : V → Option V, ∃ h : V → Nat, ∃ r : V,
      ParentTree p h r ∧ ∀ v w, R v w ↔ UndirectedEdge p v w := by
  obtain ⟨hs,hl,hconn,hacyc⟩ := ht
  let p := parent R hs
  let r := root R 0
  have hpt : ParentTree p (dist R) r := by
    constructor
    · intro v
      have hr := root_eq_of_reach hs (hconn v 0)
      change parent R hs v = none ↔ v = r
      rw [parent_none_iff hs v, hr]
    · intro v w hp
      exact (parent_sound hs hp).2
  refine ⟨p,dist R,r,hpt,?_⟩
  intro v w
  constructor
  · intro he
    by_cases h : UndirectedEdge p v w
    · exact h
    · exfalso
      obtain ⟨n,hp⟩ := parent_connected hpt v w
      obtain ⟨l,hlp⟩ := simple_of_path hp
      have hne : v ≠ w := fun h' => hl v (h' ▸ he)
      have hlong := simple_long hlp hne h
      exact hacyc ⟨v,w,l,simple_mono (parent_subset R hs) hlp,hlong,hs _ _ he⟩
  · exact parent_subset R hs _ _
theorem rooted_graph_tree {p : V → Option V} {h : V → Nat} {r : V}
    (ht : ParentTree p h r) : GraphTree (UndirectedEdge p) := by
  have hs : ∀ v w, UndirectedEdge p v w → UndirectedEdge p w v := fun _ _ h => h.symm
  refine ⟨hs, ?_, parent_connected ht, ?_⟩
  · intro v hv
    exact no_parent_loop ht (hv.elim id id)
  · intro hh
    obtain ⟨v,w,l,hp,hlen,hc⟩ := hh
    exact parent_acyclic ht l (simple_nonempty hp) (cycle_min_degree hs hp hlen hc)
theorem graph_tree_iff_rooted [NeZero N] (R : Rel) : GraphTree R ↔
    ∃ p : V → Option V, ∃ h : V → Nat, ∃ r : V,
      ParentTree p h r ∧ ∀ v w, R v w ↔ UndirectedEdge p v w := by
  constructor
  · exact graph_tree_rooted R
  · intro he
    obtain ⟨p,h,r,ht,he⟩ := he
    have heq : R = UndirectedEdge p := by
      funext v w
      exact propext (he v w)
    rw [heq]
    exact rooted_graph_tree ht
theorem canon_eq_cases (v w x y : V) (he : canon v w = canon x y) :
    (v = x ∧ w = y) ∨ (v = y ∧ w = x) := by
  unfold canon at he
  split at he <;> split at he
  · exact Or.inl ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩
  · exact Or.inr ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩
  · exact Or.inr ⟨congrArg Prod.snd he,congrArg Prod.fst he⟩
  · exact Or.inl ⟨congrArg Prod.snd he,congrArg Prod.fst he⟩
theorem canon_idem (v w : V) : canon (canon v w).1 (canon v w).2 = canon v w := by
  unfold canon
  split
  · rename_i h
    simp
  · rename_i h
    have hh : w ≤ v := by simp_all [Fin.le_def]; omega
    simp [hh]
def selectedEdge (colour : Col) (c : C) (p : V → Option V) (v : V) : Option E :=
  match p v with
  | none => none
  | some w => if colour v w = c then some (canon v w) else none
def selectedList (colour : Col) (c : C) (p : V → Option V) : List E :=
  (List.finRange N).filterMap (selectedEdge colour c p)
noncomputable def graphList (colour : Col) (c : C) (R : Rel) : List E := by
  classical
  exact (pairs vertices).filter
    (fun e => decide (R e.1 e.2 ∧ colour e.1 e.2 = c))
noncomputable def graphColourEdges (colour : Col) (c : C) (R : Rel) : Nat :=
  (graphList colour c R).length
theorem selected_iff (colour : Col) (c : C) (p : V → Option V) (v : V) (e : E) :
    selectedEdge colour c p v = some e ↔ ∃ w, p v = some w ∧ colour v w = c ∧ e = canon v w := by
  cases hp : p v with
  | none => simp [selectedEdge,hp]
  | some w =>
    by_cases h : colour v w = c
    · simp [selectedEdge,hp,h,eq_comm]
    · simp [selectedEdge,hp,h]
theorem filterMap_length {α β : Type} (l : List α) (f : α → Option β) :
    (l.filterMap f).length = (l.filter (fun v => (f v).isSome)).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : f a <;> simp [h,ih]
theorem selected_isSome (colour : Col) (c : C) (p : V → Option V) (v : V) :
    (selectedEdge colour c p v).isSome = GeneralForest.chosenColour colour c p v := by
  cases hp : p v with
  | none => simp [selectedEdge,GeneralForest.chosenColour,hp]
  | some w =>
    by_cases h : colour v w = c <;> simp [selectedEdge,GeneralForest.chosenColour,hp,h]
theorem selected_length (colour : Col) (c : C) (p : V → Option V) :
    (selectedList colour c p).length = colourEdges colour c p := by
  unfold selectedList colourEdges
  rw [filterMap_length]
  exact congrArg List.length (List.filter_congr (fun v _ => selected_isSome colour c p v))
theorem selected_nodup (colour : Col) (c : C) {p : V → Option V} {ht : V → Nat} {r : V}
    (hp : ParentTree p ht r) : (selectedList colour c p).Nodup := by
  unfold selectedList List.Nodup
  apply List.Pairwise.filterMap _ _ (List.nodup_finRange N)
  intro v x hne e he e' he' heq
  subst e'
  obtain ⟨w,hw,_,he⟩ := (selected_iff colour c p v e).mp he
  obtain ⟨y,hy,_,he'⟩ := (selected_iff colour c p x e).mp he'
  rcases canon_eq_cases v w x y (he.symm.trans he') with h | h
  · exact hne h.1
  · obtain ⟨hvy,hwx⟩ := h
    subst y
    subst x
    exact parent_no_reverse hp hw hy
theorem graphList_mem (colour : Col) (c : C) (R : Rel) (e : E) :
    e ∈ graphList colour c R ↔
      e ∈ pairs vertices ∧ R e.1 e.2 ∧ colour e.1 e.2 = c := by
  classical
  unfold graphList
  rw [List.mem_filter, decide_eq_true_eq]
theorem graph_nodup (colour : Col) (c : C) (R : Rel) :
    (graphList colour c R).Nodup := by
  classical
  unfold graphList
  exact List.filter_sublist.nodup allPairs_nodup
theorem graph_count_eq_parent (colour : Col) (hc : SymmetricColouring colour)
    (c : C) (R : Rel) (hs : ∀ v w, R v w → R w v)
    {p : V → Option V} {ht : V → Nat} {r : V}
    (hp : ParentTree p ht r) (heq : ∀ v w, R v w ↔ UndirectedEdge p v w) :
    graphColourEdges colour c R = colourEdges colour c p := by
  have hsub1 : selectedList colour c p ⊆ graphList colour c R := by
    intro e he
    obtain ⟨v,_,hv⟩ := List.mem_filterMap.mp he
    obtain ⟨w,hw,hc',rfl⟩ := (selected_iff colour c p v e).mp hv
    have hne : v ≠ w := fun h => no_parent_loop hp (h ▸ hw)
    have hm := pairs_mem (List.mem_finRange v) (List.mem_finRange w) hne
    have hR := (heq v w).mpr (Or.inl hw)
    apply (graphList_mem colour c R _).mpr
    refine ⟨hm, ?_⟩
    unfold canon
    split
    · exact ⟨hR,hc'⟩
    · exact ⟨hs _ _ hR,(hc w v).trans hc'⟩
  have hsub2 : graphList colour c R ⊆ selectedList colour c p := by
    intro e he
    obtain ⟨hm,hR,hc'⟩ := (graphList_mem colour c R e).mp he
    obtain ⟨v,_,w,_,hcanon⟩ := pairs_repr hm
    have hi : canon e.1 e.2 = e := by
      rw [hcanon]
      exact canon_idem _ _
    rcases (heq e.1 e.2).mp hR with h | h
    · exact List.mem_filterMap.mpr ⟨e.1,List.mem_finRange _,
        (selected_iff colour c p e.1 e).mpr ⟨e.2,h,hc',hi.symm⟩⟩
    · exact List.mem_filterMap.mpr ⟨e.2,List.mem_finRange _,
        (selected_iff colour c p e.2 e).mpr
          ⟨e.1,h,(hc _ _).trans hc',hi.symm.trans (canon_symm _ _)⟩⟩
  have h1 := (selected_nodup colour c hp).length_le_of_subset hsub1
  have h2 := (graph_nodup colour c R).length_le_of_subset hsub2
  unfold graphColourEdges
  rw [← selected_length]
  omega

variable [NeZero N]
theorem monochromatic_tree_exact_conventional (colour : Col) (hs : SymmetricColouring colour) (c : C) :
    (∀ R : Rel, GraphTree R → graphColourEdges colour c R ≤
      N - GraphSignature.distinctCount (GraphSignature.vertexList N) (GraphSignature.componentNat colour c)) ∧
    (∃ R : Rel, GraphTree R ∧ graphColourEdges colour c R =
      N - GraphSignature.distinctCount (GraphSignature.vertexList N) (GraphSignature.componentNat colour c)) := by
  have he := SignatureBridge.monochromatic_tree_exact_signature colour hs c
  constructor
  · intro R ht
    obtain ⟨p,h,r,hp,hr⟩ := graph_tree_rooted R ht
    rw [graph_count_eq_parent colour hs c R ht.1 hp hr]
    exact he.1 p h hp.2
  · obtain ⟨p,h,r,hr,hdec,hh⟩ := he.2
    have hp : ParentTree p h r := ⟨hr,hdec⟩
    have ht := rooted_graph_tree hp
    refine ⟨UndirectedEdge p,ht,?_⟩
    rw [graph_count_eq_parent colour hs c _ ht.1 hp (fun _ _ => Iff.rfl)]
    exact hh
#print axioms graph_tree_iff_rooted
#print axioms monochromatic_tree_exact_conventional
end GeneralForest.Tree
