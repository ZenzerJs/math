import SunflowerReplacement
namespace GraphSignature
open SunflowerReplacement
abbrev Vertex (n : Nat) := Fin n
abbrev Colour (r : Nat) := Fin r
abbrev Label (r : Nat) (L : Type) := Colour r × L

def vertexList (n : Nat) := List.finRange n

def sigOf {n r : Nat} {L : Type} (component : Colour r → Vertex n → L)
    (v : Vertex n) : List (Label r L) :=
  (List.finRange r).map (fun c => (c, component c v))

def sigsOf {n r : Nat} {L : Type} (component : Colour r → Vertex n → L) :=
  (vertexList n).map (sigOf component)

def covers {n r : Nat} (colour : Vertex n → Vertex n → Colour r)
    {L : Type} (component : Colour r → Vertex n → L) :=
  ∀ v w, component (colour v w) v = component (colour v w) w

def onePerColour {r : Nat} {L : Type} (s : List (Label r L)) :=
  ∀ c a b, (c,a) ∈ s → (c,b) ∈ s → a=b

theorem sigOf_mem {n r : Nat} {L : Type} {c : Colour r} {l : L}
    {component : Colour r → Vertex n → L} {v : Vertex n} :
    (c,l) ∈ sigOf component v ↔ l = component c v := by
  constructor
  · intro h
    obtain ⟨d, _, he⟩ := List.mem_map.mp h
    have hc := congrArg Prod.fst he
    change d = c at hc
    subst d
    exact (congrArg Prod.snd he).symm
  · intro h
    subst l
    exact List.mem_map.mpr ⟨c,List.mem_finRange _,rfl⟩

theorem forward {n r : Nat} {L : Type}
    (colour : Vertex n → Vertex n → Colour r)
    (component : Colour r → Vertex n → L)
    (h : covers colour component) (hr : 0 < r) :
    (∀ s ∈ sigsOf component, 0 < s.length ∧ s.length ≤ r ∧ s.Nodup ∧ onePerColour s) ∧
    (∀ s ∈ sigsOf component, ∀ t ∈ sigsOf component, intersection s t) := by
  constructor
  · intro s hs
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hs
    refine ⟨by simp [sigOf,hr], by simp [sigOf], ?_, ?_⟩
    · unfold sigOf
      rw [List.Nodup,List.pairwise_map]
      exact (List.nodup_finRange r).imp (fun ne he => ne (congrArg Prod.fst he))
    · intro c a b ha hb
      exact (sigOf_mem.mp ha).trans (sigOf_mem.mp hb).symm
  · intro s hs t ht
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hs
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp ht
    exact ⟨(colour v w,component (colour v w) v),sigOf_mem.mpr rfl,
      sigOf_mem.mpr (h v w)⟩

/-- Reverse construction from vertex-indexed signatures. Non-present
color entries are separate singleton components (Sum.inr v). -/
noncomputable def componentOf {n r : Nat} {L : Type} (sig : Vertex n → List (Label r L))
    (c : Colour r) (v : Vertex n) : L ⊕ Vertex n := by
  classical
  exact if h : ∃ l, (c,l) ∈ sig v then Sum.inl (Classical.choose h) else Sum.inr v

theorem componentOf_inl_iff {n r : Nat} {L : Type}
    (sig : Vertex n → List (Label r L))
    (hone : ∀ v, onePerColour (sig v))
    (c : Colour r) (v : Vertex n) (l : L) :
    componentOf sig c v = Sum.inl l ↔ (c,l) ∈ sig v := by
  classical
  unfold componentOf
  split
  · rename_i h
    constructor
    · intro hh
      obtain hh := Sum.inl.inj hh
      rw [←hh]
      exact Classical.choose_spec h
    · intro hm
      exact congrArg Sum.inl (hone v c (Classical.choose h) l (Classical.choose_spec h) hm)
  · rename_i h
    constructor
    · intro hh; cases hh
    · intro hm; exact False.elim (h ⟨l,hm⟩)

theorem componentOf_inr_eq {n r : Nat} {L : Type}
    (sig : Vertex n → List (Label r L))
    (c : Colour r) (v w : Vertex n) :
    componentOf sig c v = Sum.inr w → v=w := by
  classical
  unfold componentOf
  split
  · intro h; cases h
  · intro h; exact Sum.inr.inj h

noncomputable def colourOf {n r : Nat} {L : Type}
    (sig : Vertex n → List (Label r L))
    (hpair : ∀ v w, intersection (sig v) (sig w))
    (v w : Vertex n) : Colour r :=
  (Classical.choose (hpair v w)).1

theorem reverse_covers_ordered {n r : Nat} {L : Type}
    (sig : Vertex n → List (Label r L)) (hone : ∀ v, onePerColour (sig v))
    (hpair : ∀ v w, intersection (sig v) (sig w)) :
    covers (colourOf sig hpair) (componentOf sig) := by
  intro v w
  let l := Classical.choose (hpair v w)
  have hh := Classical.choose_spec (hpair v w)
  change componentOf sig l.1 v = componentOf sig l.1 w
  exact ((componentOf_inl_iff sig hone l.1 v l.2).mpr hh.1).trans
    ((componentOf_inl_iff sig hone l.1 w l.2).mpr hh.2).symm

/-- Symmetrize on canonical vertex order to obtain undirected colors. -/
noncomputable def symColour {n r : Nat} {L : Type}
    (sig : Vertex n → List (Label r L))
    (hpair : ∀ v w, intersection (sig v) (sig w))
    (v w : Vertex n) : Colour r :=
  if v ≤ w then colourOf sig hpair v w else colourOf sig hpair w v

theorem symColour_symmetric {n r : Nat} {L : Type}
    (sig : Vertex n → List (Label r L))
    (hpair : ∀ v w, intersection (sig v) (sig w)) :
    ∀ v w, symColour sig hpair v w = symColour sig hpair w v := by
  intro v w
  unfold symColour
  by_cases he : v=w
  · subst w; rfl
  · have hlt : v<w ∨ w<v := by
      simp only [Fin.lt_def]
      have hh : v.val ≠ w.val := fun h => he (Fin.ext h)
      omega
    rcases hlt with hlt|hlt
    · have hnv : ¬ w ≤ v := by simp_all [Fin.lt_def,Fin.le_def] <;> omega
      simp [Fin.le_of_lt hlt,hnv]
    · have hnv : ¬ v ≤ w := by simp_all [Fin.lt_def,Fin.le_def] <;> omega
      simp [Fin.le_of_lt hlt,hnv]

theorem reverse_covers {n r : Nat} {L : Type}
    (sig : Vertex n → List (Label r L)) (hone : ∀ v, onePerColour (sig v))
    (hpair : ∀ v w, intersection (sig v) (sig w)) :
    covers (symColour sig hpair) (componentOf sig) := by
  intro v w
  unfold symColour
  split
  · exact reverse_covers_ordered sig hone hpair v w
  · exact (reverse_covers_ordered sig hone hpair w v).symm

private theorem incidence_map_congr {V A B : Type} [DecidableEq A] [DecidableEq B]
    (vs : List V) (f : V → List A) (g : V → List B) (a : A) (b : B)
    (h : ∀ v ∈ vs, a ∈ f v ↔ b ∈ g v) :
    incidence a (vs.map f) = incidence b (vs.map g) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have hv := h v (by simp)
    have htail := ih (fun u hu => h u (by simp [hu]))
    simp only [List.map_cons,incidence,htail]
    by_cases hm : a ∈ f v
    · have hn := hv.mp hm
      simp [hm,hn]
    · have hn : b ∉ g v := fun z => hm (hv.mpr z)
      simp [hm,hn]

def bucketCount {V L : Type} [DecidableEq L] (vs : List V)
    (component : V → L) (l : L) : Nat :=
  (vs.filter (fun v => decide (component v = l))).length

theorem forward_incidence {n r : Nat} {L : Type} [DecidableEq L]
    (component : Colour r → Vertex n → L)
    (c : Colour r) (l : L) :
    incidence (c,l) (sigsOf component) =
      bucketCount (vertexList n) (component c) l := by
  unfold sigsOf bucketCount
  generalize vertexList n = vs
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons,incidence,ih,List.filter_cons]
    have hm : (c,l) ∈ sigOf component v ↔ component c v = l :=
      ⟨fun h => (sigOf_mem.mp h).symm, fun h => sigOf_mem.mpr h.symm⟩
    by_cases he : component c v = l <;> simp [he,hm,Nat.add_comm]

theorem reverse_incidence_inl {n r : Nat} {L : Type} [DecidableEq L]
    (sig : Vertex n → List (Label r L)) (hone : ∀ v, onePerColour (sig v))
    (c : Colour r) (l : L) :
    incidence (c,Sum.inl l) (sigsOf (componentOf sig)) =
      incidence (c,l) ((vertexList n).map sig) := by
  classical
  unfold sigsOf
  apply incidence_map_congr
  intro v hv
  rw [sigOf_mem,eq_comm]
  exact componentOf_inl_iff sig hone c v l

private theorem singleton_capacity {V A : Type} [DecidableEq A] [DecidableEq V]
    (vs : List V) (hnd : vs.Nodup) (f : V → List A) (a : A) (w : V)
    (h : ∀ v ∈ vs, a ∈ f v → v=w) :
    incidence a (vs.map f) ≤ 1 := by
  induction vs with
  | nil => exact Nat.zero_le _
  | cons v vs ih =>
    have hd := List.nodup_cons.mp hnd
    have ht := ih hd.2 (fun u hu => h u (by simp [hu]))
    change (if a∈f v then 1 else 0) + incidence a (vs.map f) ≤ 1
    split
    · rename_i hm
      have hv := h v (by simp) hm
      have hz : ∀ u ∈ vs, a ∉ f u := by
        intro u hu ha
        have he := h u (by simp [hu]) ha
        have he' : v=u := hv.trans he.symm
        exact hd.1 (he' ▸ hu)
      have eqzero : incidence a (vs.map f) = 0 := by
        clear ih ht hd hnd h hv hm
        induction vs with
        | nil => rfl
        | cons u us ihu =>
          have hu := hz u (by simp)
          have htail := ihu (fun t ht => hz t (by simp [ht]))
          simp [incidence,hu,htail]
      omega
    · omega

theorem reverse_incidence_inr {n r : Nat} {L : Type} [DecidableEq L]
    (sig : Vertex n → List (Label r L)) (c : Colour r) (w : Vertex n) :
    incidence (c,Sum.inr w) (sigsOf (componentOf sig)) ≤ 1 := by
  classical
  unfold sigsOf
  apply singleton_capacity _ (List.nodup_finRange n) _ _ w
  intro v hv hm
  exact componentOf_inr_eq sig c v w (sigOf_mem.mp hm).symm

private theorem rankSum_append {A : Type} [DecidableEq A]
    (a b : List A) (s : List (List A)) :
    rankSum (a++b) s = rankSum a s + rankSum b s := by
  induction a with
  | nil => simp [rankSum]
  | cons x xs ih => simp [rankSum,ih,Nat.add_assoc]

/-- The reverse construction has exactly the template clique-layer
cost when one includes each missing color entry as its own singleton. -/
theorem reverse_rank_equal {n r : Nat} {L : Type} [DecidableEq L]
    (sig : Vertex n → List (Label r L)) (hone : ∀ v, onePerColour (sig v))
    (c : Colour r) (labels : List L) :
    rankSum ((labels.map (fun l => (c,Sum.inl l))) ++
      ((vertexList n).map (fun v => (c,Sum.inr v)))) (sigsOf (componentOf sig)) =
      rankSum (labels.map (fun l => (c,l))) ((vertexList n).map sig) := by
  rw [rankSum_append]
  have hnew :
      rankSum (labels.map (fun l => (c,Sum.inl l))) (sigsOf (componentOf sig)) =
        rankSum (labels.map (fun l => (c,l))) ((vertexList n).map sig) := by
    induction labels with
    | nil => rfl
    | cons l ls ih =>
      simp only [List.map_cons,rankSum,ih,reverse_incidence_inl sig hone]
  have hzero :
      rankSum ((vertexList n).map (fun v => (c,Sum.inr v))) (sigsOf (componentOf sig)) = 0 := by
    generalize vertexList n = vs
    induction vs with
    | nil => rfl
    | cons v rest ih =>
      simp only [List.map_cons,rankSum,ih]
      have hh := reverse_incidence_inr sig c v
      omega
  rw [hnew,hzero,Nat.add_zero]

#print axioms forward
#print axioms forward_incidence
#print axioms symColour_symmetric
#print axioms reverse_covers
#print axioms reverse_rank_equal

/-- Reachability in one monochromatic graph. Self edges do not change
this equivalence; the coloring represents unordered complete-graph
edges by its symmetric value. -/
inductive Connected {n r : Nat}
    (colour : Vertex n → Vertex n → Colour r) (c : Colour r) :
    Vertex n → Vertex n → Prop
  | refl (v) : Connected colour c v v
  | step {v w z} : colour v w = c → Connected colour c w z →
      Connected colour c v z

theorem connected_respects {n r : Nat} {L : Type}
    {colour : Vertex n → Vertex n → Colour r}
    {component : Colour r → Vertex n → L}
    (h : covers colour component) {c : Colour r} {v w : Vertex n}
    (hc : Connected colour c v w) : component c v = component c w := by
  induction hc with
  | refl => rfl
  | @step v w z he _ ih =>
    have hh := h v w
    rw [he] at hh
    exact hh.trans ih

/-- If a fine name map denotes the actual monochromatic components,
it refines every edge-respecting layer name map. -/
theorem actual_refines {n r : Nat} {A B : Type}
    {colour : Vertex n → Vertex n → Colour r}
    {coarse : Colour r → Vertex n → B} {fine : Colour r → Vertex n → A}
    (hcover : covers colour coarse)
    (hfine : ∀ c v w, fine c v = fine c w → Connected colour c v w) :
    ∀ c v w, fine c v = fine c w → coarse c v = coarse c w := by
  intro c v w h
  exact connected_respects hcover (hfine c v w h)

def uniqueList {A : Type} [DecidableEq A] : List A → List A
  | [] => []
  | a::rest => if a ∈ rest then uniqueList rest else a :: uniqueList rest

theorem mem_uniqueList {A : Type} [DecidableEq A] (xs : List A) (a : A) :
    a ∈ uniqueList xs ↔ a∈xs := by
  induction xs with
  | nil => rfl
  | cons b rest ih =>
    unfold uniqueList
    split
    · rename_i hb
      simp only [ih,List.mem_cons]
      exact ⟨Or.inr,fun h => h.elim (fun he => he ▸ hb) id⟩
    · simp [ih]

theorem uniqueList_nodup {A : Type} [DecidableEq A] (xs : List A) :
    (uniqueList xs).Nodup := by
  induction xs with
  | nil => simp [uniqueList]
  | cons a rest ih =>
    unfold uniqueList
    split
    · exact ih
    · rename_i h
      exact List.nodup_cons.mpr ⟨fun hm => h ((mem_uniqueList rest a).mp hm),ih⟩

def distinctCount {V A : Type} [DecidableEq A] (vs : List V) (f : V → A) : Nat :=
  (uniqueList (vs.map f)).length

/-- A refinement has at least as many distinct component names. -/
theorem distinctCount_mono {V A B : Type} [DecidableEq A] [DecidableEq B]
    (vs : List V) (fine : V → A) (coarse : V → B)
    (href : ∀ v w, fine v = fine w → coarse v = coarse w) :
    distinctCount vs coarse ≤ distinctCount vs fine := by
  classical
  let bs := uniqueList (vs.map coarse)
  let as := uniqueList (vs.map fine)
  have ex : ∀ b : B, b ∈ bs → ∃ v ∈ vs, coarse v=b := by
    intro b hb
    exact List.mem_map.mp ((mem_uniqueList _ _).mp hb)
  let choose (b : B) (hb : b∈bs) := Classical.choose (ex b hb)
  let f (b : B) : Option A := if hb : b∈bs then some (fine (choose b hb)) else none
  have hmem (b : B) (hb : b∈bs) : ∃ a, f b=some a ∧ a∈as := by
    refine ⟨fine (choose b hb),?_,?_⟩
    · simp [f,hb]
    · have hv := (Classical.choose_spec (ex b hb)).1
      exact (mem_uniqueList _ _).mpr (List.mem_map.mpr ⟨choose b hb,hv,rfl⟩)
  have hnodup : (bs.map f).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    have hn := uniqueList_nodup (vs.map coarse)
    apply List.Pairwise.imp_of_mem _ hn
    intro b b' hb hb' hne he
    change b ∈ bs at hb
    change b' ∈ bs at hb'
    have hbb := (Classical.choose_spec (ex b hb)).2
    have hbb' := (Classical.choose_spec (ex b' hb')).2
    apply hne
    have hh : fine (choose b hb) = fine (choose b' hb') := by
      simpa [f,hb,hb'] using he
    exact hbb.symm.trans ((href _ _ hh).trans hbb')
  have hs : bs.map f ⊆ as.map some := by
    intro o ho
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ho
    obtain ⟨a,he,ha⟩ := hmem b hb
    rw [he]
    exact List.mem_map.mpr ⟨a,ha,rfl⟩
  have hh := hnodup.length_le_of_subset hs
  simpa [distinctCount,bs,as] using hh

theorem componentRank_le {n r : Nat} {A B : Type} [DecidableEq A] [DecidableEq B]
    {colour : Vertex n → Vertex n → Colour r}
    {coarse : Colour r → Vertex n → B} {fine : Colour r → Vertex n → A}
    (hcover : covers colour coarse)
    (hfine : ∀ c v w, fine c v = fine c w → Connected colour c v w)
    (c : Colour r) :
    n - distinctCount (vertexList n) (fine c) ≤
      n - distinctCount (vertexList n) (coarse c) := by
  have h := distinctCount_mono (vertexList n) (fine c) (coarse c)
    (actual_refines hcover hfine c)
  omega

#print axioms connected_respects
#print axioms distinctCount_mono
#print axioms componentRank_le

private theorem sum_map_add {A : Type} (xs : List A) (f g : A → Nat) :
    (xs.map (fun a => f a + g a)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem sum_indicators {A : Type} [DecidableEq A] (xs : List A) (a : A) :
    (xs.map (fun b => if b=a then 1 else 0)).sum = xs.count a := by
  induction xs with
  | nil => rfl
  | cons b rest ih =>
    by_cases he : b=a <;> simp [he,ih,Nat.add_comm]

private theorem total_buckets {V A : Type} [DecidableEq A]
    (vs : List V) (f : V → A) (labels : List A) (hd : labels.Nodup)
    (hcomplete : ∀ v∈vs, f v∈labels) :
    (labels.map (bucketCount vs f)).sum = vs.length := by
  induction vs with
  | nil =>
    clear hd hcomplete
    induction labels with
    | nil => rfl
    | cons l ls ih => simp [bucketCount,ih]
  | cons v rest ih =>
    have heq : labels.map (bucketCount (v::rest) f) =
        labels.map (fun l => bucketCount rest f l + if l=f v then 1 else 0) := by
      apply List.map_congr_left
      intro l hl
      by_cases h : f v = l
      · simp [bucketCount,h]
      · have hs : l ≠ f v := Ne.symm h
        simp [bucketCount,h,hs]
    rw [heq,sum_map_add,ih (fun u hu => hcomplete u (by simp [hu])),
      sum_indicators,List.Nodup.count hd]
    simp [hcomplete v (by simp)]

private theorem bucket_positive {V A : Type} [DecidableEq A]
    (vs : List V) (f : V → A) (l : A) :
    0 < bucketCount vs f l ↔ l ∈ vs.map f := by
  unfold bucketCount
  constructor
  · intro h
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp h)
    obtain ⟨hmem,heq⟩ := List.mem_filter.mp hv
    exact List.mem_map.mpr ⟨v,hmem,of_decide_eq_true heq⟩
  · intro h
    obtain ⟨v,hv,heq⟩ := List.mem_map.mp h
    apply List.length_pos_iff.mpr
    intro hn
    have hmem : v ∈ vs.filter (fun v => decide (f v=l)) := List.mem_filter.mpr ⟨hv,decide_eq_true heq⟩
    rw [hn] at hmem
    exact List.not_mem_nil hmem

private theorem size_rank_identity (sizes : List Nat) :
    (sizes.map (fun n => n-1)).sum + (sizes.filter (fun n => 0<n)).length = sizes.sum := by
  induction sizes with
  | nil => rfl
  | cons a rest ih =>
    by_cases h : 0<a
    · simp only [List.map_cons,List.sum_cons,List.filter_cons,decide_eq_true h,ite_true,List.length_cons]
      omega
    · have h0 : a=0 := by omega
      subst a
      simp at *
      omega

private theorem positives_count {V A : Type} [DecidableEq A]
    (vs : List V) (f : V → A) (labels : List A) (hd : labels.Nodup)
    (hcomplete : ∀ v∈vs, f v∈labels) :
    ((labels.map (bucketCount vs f)).filter (fun n => 0<n)).length =
      distinctCount vs f := by
  let active := labels.filter (fun a => decide (0<bucketCount vs f a))
  have heq : ((labels.map (bucketCount vs f)).filter (fun n => 0<n)).length = active.length := by
    rw [List.filter_map,List.length_map]
    rfl
  rw [heq]
  have hsub : active ⊆ uniqueList (vs.map f) := by
    intro l hl
    exact (mem_uniqueList _ _).mpr ((bucket_positive vs f l).mp (of_decide_eq_true (List.mem_filter.mp hl).2))
  have hsub' : uniqueList (vs.map f) ⊆ active := by
    intro l hl
    have hm := (mem_uniqueList _ _).mp hl
    obtain ⟨v,hv,he⟩ := List.mem_map.mp hm
    exact List.mem_filter.mpr ⟨he ▸ hcomplete v hv,decide_eq_true ((bucket_positive vs f l).mpr hm)⟩
  have hnd : active.Nodup := hd.sublist List.filter_sublist
  exact Nat.le_antisymm (hnd.length_le_of_subset hsub)
    ((uniqueList_nodup _).length_le_of_subset hsub')

theorem layer_rank_identity {n r : Nat} {L : Type} [DecidableEq L]
    (component : Colour r → Vertex n → L) (c : Colour r)
    (labels : List L) (hd : labels.Nodup)
    (hcomplete : ∀ v, component c v ∈ labels) :
    rankSum (labels.map (fun l => (c,l))) (sigsOf component) =
      n - distinctCount (vertexList n) (component c) := by
  have hcost : rankSum (labels.map (fun l => (c,l))) (sigsOf component) =
      ((labels.map (bucketCount (vertexList n) (component c))).map (fun n => n-1)).sum := by
    clear hd hcomplete
    induction labels with
    | nil => rfl
    | cons l ls ih =>
      simp only [List.map_cons,List.sum_cons,rankSum,forward_incidence,ih]
  rw [hcost]
  have hsum := total_buckets (vertexList n) (component c) labels hd (fun v _ => hcomplete v)
  have hpos := positives_count (vertexList n) (component c) labels hd (fun v _ => hcomplete v)
  have hid := size_rank_identity (labels.map (bucketCount (vertexList n) (component c)))
  have hlen : (vertexList n).length = n := by simp [vertexList]
  omega

#print axioms layer_rank_identity

theorem connected_trans {n r : Nat} {colour : Vertex n → Vertex n → Colour r}
    {c : Colour r} {v w z : Vertex n}
    (h : Connected colour c v w) (h' : Connected colour c w z) :
    Connected colour c v z := by
  induction h with
  | refl => exact h'
  | step he _ ih => exact Connected.step he (ih h')

theorem connected_symm {n r : Nat} {colour : Vertex n → Vertex n → Colour r}
    (hs : ∀ v w, colour v w=colour w v)
    {c : Colour r} {v w : Vertex n} (h : Connected colour c v w) :
    Connected colour c w v := by
  induction h with
  | refl => exact Connected.refl _
  | @step v w z he _ ih =>
    exact connected_trans ih (Connected.step ((hs w v).trans he) (Connected.refl _))

/-- A name is the actual component's reachable-vertex characteristic
predicate. As a finite graph this is just an equivalence class; no
computational decidability of the encoding is required. -/
def actualComponent {n r : Nat}
    (colour : Vertex n → Vertex n → Colour r) (c : Colour r) (v : Vertex n) :
    Vertex n → Prop := fun w => Connected colour c v w

theorem actualComponent_exact {n r : Nat}
    {colour : Vertex n → Vertex n → Colour r}
    (hs : ∀ v w, colour v w=colour w v) (c : Colour r) (v w : Vertex n) :
    actualComponent colour c v = actualComponent colour c w ↔ Connected colour c v w := by
  constructor
  · intro h
    have hh := congrFun h w
    exact hh.mpr (Connected.refl w)
  · intro h
    funext z
    apply propext
    constructor
    · intro hv
      exact connected_trans (connected_symm hs h) hv
    · intro hw
      exact connected_trans h hw

theorem actualComponent_covers {n r : Nat}
    {colour : Vertex n → Vertex n → Colour r}
    (hs : ∀ v w, colour v w=colour w v) :
    covers colour (actualComponent colour) := by
  intro v w
  exact (actualComponent_exact hs _ _ _).mpr (Connected.step rfl (Connected.refl _))

/-- One reverse theorem exposing the exact unrestricted mathematical
endpoint: actual connected-component names of the reconstructed
symmetric coloring, refine clique layers and have component rank
at most the original signature costs per color. -/
theorem reverse_actual_rank_bound {n r : Nat} {L : Type} [DecidableEq L]
    (sig : Vertex n → List (Label r L)) (hone : ∀ v, onePerColour (sig v))
    (hpair : ∀ v w, intersection (sig v) (sig w))
    (c : Colour r) (labels : List L) (hd : labels.Nodup)
    (hcomplete : ∀ v l, (c,l) ∈ sig v → l ∈ labels) :
    let colour := symColour sig hpair
    letI : DecidableEq (Vertex n → Prop) := Classical.typeDecidableEq _
    n - distinctCount (vertexList n) (actualComponent colour c) ≤
      rankSum (labels.map (fun l => (c,l))) ((vertexList n).map sig) := by
  classical
  dsimp only
  let colour := symColour sig hpair
  let names : List (L ⊕ Vertex n) := labels.map Sum.inl ++ (vertexList n).map Sum.inr
  have hn : names.Nodup := by
    unfold names
    rw [List.nodup_append]
    refine ⟨?_,?_,?_⟩
    · rw [List.Nodup,List.pairwise_map]
      exact hd.imp (fun hh he => hh (Sum.inl.inj he))
    · rw [List.Nodup,List.pairwise_map]
      exact (List.nodup_finRange n).imp (fun hh he => hh (Sum.inr.inj he))
    · intro a ha b hb he
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
      cases he
  have hcomp : ∀ v, componentOf sig c v ∈ names := by
    intro v
    unfold componentOf
    split
    · rename_i h
      apply List.mem_append.mpr
      exact Or.inl (List.mem_map.mpr ⟨Classical.choose h,hcomplete v _ (Classical.choose_spec h),rfl⟩)
    · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨v,List.mem_finRange _,rfl⟩))
  have hR := layer_rank_identity (componentOf sig) c names hn hcomp
  unfold names at hR
  rw [List.map_append,List.map_map,List.map_map] at hR
  change rankSum ((labels.map (fun l => (c,Sum.inl l))) ++
      ((vertexList n).map (fun v => (c,Sum.inr v)))) (sigsOf (componentOf sig)) = _ at hR
  rw [reverse_rank_equal sig hone] at hR
  have hle := componentRank_le (reverse_covers sig hone hpair)
    (fun c v w h => (actualComponent_exact (symColour_symmetric sig hpair) c v w).mp h) c
  rw [←hR] at hle
  exact hle

#print axioms actualComponent_exact
#print axioms actualComponent_covers
#print axioms reverse_actual_rank_bound

/-- Canonical numerical component labels: choose a vertex from each
nonempty reachable-vertex predicate. Equal predicates choose the
same vertex. Convert that vertex's index to Nat. -/
noncomputable def representative {n : Nat} (p : Vertex n → Prop) : Nat := by
  classical
  exact if h : ∃ v, p v then (Classical.choose h).val else 0

noncomputable def componentNat {n r : Nat}
    (colour : Vertex n → Vertex n → Colour r) (c : Colour r) (v : Vertex n) : Nat :=
  representative (actualComponent colour c v)

theorem componentNat_exact {n r : Nat}
    {colour : Vertex n → Vertex n → Colour r}
    (hs : ∀ v w, colour v w=colour w v) (c : Colour r) (v w : Vertex n) :
    componentNat colour c v = componentNat colour c w ↔ Connected colour c v w := by
  classical
  constructor
  · intro h
    unfold componentNat representative at h
    have hv : ∃ z, actualComponent colour c v z := ⟨v,Connected.refl v⟩
    have hw : ∃ z, actualComponent colour c w z := ⟨w,Connected.refl w⟩
    rw [dite_eq_left hv,dite_eq_left hw] at h
    have he : Classical.choose hv = Classical.choose hw := Fin.ext h
    have hcv : Connected colour c v (Classical.choose hv) := Classical.choose_spec hv
    have hcw : Connected colour c w (Classical.choose hw) := Classical.choose_spec hw
    rw [he] at hcv
    exact connected_trans hcv (connected_symm hs hcw)
  · intro h
    exact congrArg representative ((actualComponent_exact hs c v w).mpr h)

theorem componentNat_covers {n r : Nat}
    {colour : Vertex n → Vertex n → Colour r}
    (hs : ∀ v w, colour v w=colour w v) :
    covers colour (componentNat colour) := by
  intro v w
  exact (componentNat_exact hs _ _ _).mpr (Connected.step rfl (Connected.refl _))

theorem componentNat_lt {n r : Nat}
    (colour : Vertex n → Vertex n → Colour r) (c : Colour r) (v : Vertex n) :
    componentNat colour c v < n := by
  classical
  unfold componentNat representative
  have hv : ∃ z, actualComponent colour c v z := ⟨v,Connected.refl v⟩
  rw [dite_eq_left hv]
  exact (Classical.choose hv).isLt

/-- An actual graph coloring gives a finite signature system of
natural-number labels less than n, with exactly its true component
rank for every color. All n possible labels (including absent)
are enumerated. -/
theorem forward_actual_rank {n r : Nat}
    (colour : Vertex n → Vertex n → Colour r)
    (hs : ∀ v w, colour v w=colour w v) (hr : 0 < r) :
    let S := sigsOf (componentNat colour)
    ((∀ s ∈ S, 0 < s.length ∧ s.length ≤ r ∧ s.Nodup ∧ onePerColour s) ∧
      (∀ s ∈ S, ∀ t ∈ S, intersection s t)) ∧
    (∀ c, rankSum ((List.range n).map (fun l => (c,l))) S =
      n - distinctCount (vertexList n) (componentNat colour c)) := by
  dsimp only
  refine ⟨forward colour _ (componentNat_covers hs) hr,?_⟩
  intro c
  exact layer_rank_identity _ c (List.range n) List.nodup_range
    (fun v => List.mem_range.mpr (componentNat_lt colour c v))

#print axioms componentNat_exact
#print axioms forward_actual_rank

theorem reverse_numeric_rank_bound {n r : Nat} {L : Type} [DecidableEq L]
    (sig : Vertex n → List (Label r L)) (hone : ∀ v, onePerColour (sig v))
    (hpair : ∀ v w, intersection (sig v) (sig w))
    (c : Colour r) (labels : List L) (hd : labels.Nodup)
    (hcomplete : ∀ v l, (c,l) ∈ sig v → l ∈ labels) :
    let colour := symColour sig hpair
    n - distinctCount (vertexList n) (componentNat colour c) ≤
      rankSum (labels.map (fun l => (c,l))) ((vertexList n).map sig) := by
  classical
  dsimp only
  let colour := symColour sig hpair
  have h := reverse_actual_rank_bound sig hone hpair c labels hd hcomplete
  dsimp only at h
  have he := distinctCount_mono (vertexList n)
    (componentNat colour c) (actualComponent colour c)
    (fun v w he => (actualComponent_exact (symColour_symmetric sig hpair) c v w).mpr
      ((componentNat_exact (symColour_symmetric sig hpair) c v w).mp he))
  change n - distinctCount (vertexList n) (actualComponent colour c) ≤ _ at h
  change n - distinctCount (vertexList n) (componentNat colour c) ≤ _
  exact Nat.le_trans (Nat.sub_le_sub_left he n) h

#print axioms reverse_numeric_rank_bound
end GraphSignature
