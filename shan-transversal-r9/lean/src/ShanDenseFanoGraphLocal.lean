import ShanDenseResidualFanoDesign
import ShanDenseFanoLocal

namespace ShanDenseSemantics
namespace FanoGraph

abbrev Vertex := Fin 7
abbrev Edge := Fin 21

def table : Array (Vertex × Vertex) := #[(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,4),(1,5),(1,6),(2,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6)]

def endpoints (e : Edge) : Vertex × Vertex := table[e.val]!

def incident (v : Vertex) (e : Edge) : Bool :=
  v == (endpoints e).1 || v == (endpoints e).2

def meet (e f : Edge) : Bool :=
  incident (endpoints e).1 f || incident (endpoints e).2 f

def edgeLookup (u v : Vertex) : Edge :=
  ((List.finRange 21).find? (fun e => endpoints e == (u,v))).getD 0

def otherPoints (e : Edge) : List Vertex :=
  (List.finRange 7).filter (fun v => !incident v e)

theorem otherPoints_len : ∀ e : Edge, (otherPoints e).length = 5 := by decide +kernel

def liftV (e : Edge) (p : FanoLocal.Vertex) : Vertex :=
  (otherPoints e)[p.val]'(by rw [otherPoints_len]; exact p.isLt)

def liftE (e : Edge) (f : FanoLocal.Edge) : Edge :=
  edgeLookup (liftV e (FanoLocal.endpoints f).1) (liftV e (FanoLocal.endpoints f).2)

theorem endpoints_up : ∀ e : Edge, (endpoints e).1.val < (endpoints e).2.val := by decide +kernel

theorem lookup_exact : ∀ u v : Vertex, u.val < v.val → endpoints (edgeLookup u v) = (u,v) := by decide +kernel

theorem endpoint_identity : ∀ e : Edge, edgeLookup (endpoints e).1 (endpoints e).2 = e := by decide +kernel

theorem no_meet_iff_lift : ∀ e f : Edge, meet e f = false ↔ ∃ a : FanoLocal.Edge, liftE e a = f := by
  decide +kernel

theorem liftV_not_incident : ∀ e : Edge, ∀ p : FanoLocal.Vertex, incident (liftV e p) e = false := by
  decide +kernel

theorem liftE_injective : ∀ e : Edge, ∀ a b : FanoLocal.Edge, liftE e a = liftE e b → a = b := by
  decide +kernel

theorem lift_incident_exact : ∀ e : Edge, ∀ p : FanoLocal.Vertex, ∀ a : FanoLocal.Edge,
    FanoLocal.incident p a = incident (liftV e p) (liftE e a) := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem lift_meet_exact : ∀ e : Edge, ∀ a b : FanoLocal.Edge,
    FanoLocal.meet a b = meet (liftE e a) (liftE e b) := by decide +kernel

#print axioms no_meet_iff_lift
#print axioms lift_meet_exact
end FanoGraph
end ShanDenseSemantics


namespace ShanDenseSemantics
namespace FanoGraph

structure ProperFanoColoring (F : List Mask) (G : List Edge) (color : Edge → Label) : Prop where
  nodup : G.Nodup
  active : ∀ e ∈ G, color e ∈ usedLabels F
  proper : ∀ u e f, e ∈ G → f ∈ G → incident u e = true → incident u f = true → color e = color f → e = f
  collinear : ∀ e f g, e ∈ G → f ∈ G → g ∈ G → meet e f = false → meet e g = false →
    meet f g = false → color e ≠ color f → color e ≠ color g → color f ≠ color g →
    ∃ t ∈ F, bit t (color e) ∧ bit t (color f) ∧ bit t (color g)

noncomputable def fanoLine (F : List Mask) (p q : Label) : Mask := by
  classical
  exact if h : ∃ t ∈ F, bit t p ∧ bit t q then Classical.choose h else 0

theorem fanoLine_spec {F : List Mask} (D : ResidualFano F)
    {p q : Label} (hp : p ∈ usedLabels F) (hq : q ∈ usedLabels F) (hpq : p ≠ q) :
    fanoLine F p q ∈ F ∧ bit (fanoLine F p q) p ∧ bit (fanoLine F p q) q := by
  obtain ⟨t,ht,htp,htq,_⟩ := D.pair_line p hp q hq hpq
  have hh : ∃ t ∈ F, bit t p ∧ bit t q := ⟨t,ht,htp,htq⟩
  unfold fanoLine
  rw [dite_eq_left hh]
  exact Classical.choose_spec hh

theorem fanoLine_unique {F : List Mask} (D : ResidualFano F)
    {p q : Label} (hp : p ∈ usedLabels F) (hq : q ∈ usedLabels F) (hpq : p ≠ q)
    {t : Mask} (ht : t ∈ F) (htp : bit t p) (htq : bit t q) : t = fanoLine F p q := by
  have h := fanoLine_spec D hp hq hpq
  exact coincident_centred_edges_unique D.linear hpq ht h.1 htp h.2.1 htq h.2.2

theorem nodup_map_of_injOn {α β : Type} {L : List α} {f : α → β} (hn : L.Nodup)
    (hf : ∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a L ih =>
      obtain ⟨ha,hL⟩ := List.nodup_cons.mp hn
      apply List.nodup_cons.mpr
      refine ⟨?_,ih hL (fun x hx y hy => hf x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
      intro hmem
      obtain ⟨b,hb,hbe⟩ := List.mem_map.mp hmem
      have heq := hf b (List.mem_cons_of_mem _ hb) a (by simp) hbe
      exact ha (heq ▸ hb)

def cutRemainder (G : List Edge) (color : Edge → Label) (e : Edge) : List Edge :=
  G.filter (fun f => !meet e f && decide (color f ≠ color e))

def localRemainder (G : List Edge) (color : Edge → Label) (e : Edge) : List FanoLocal.Edge :=
  (List.finRange 10).filter (fun f => (cutRemainder G color e).contains (liftE e f))

theorem mem_cutRemainder {G : List Edge} {color : Edge → Label} {e f : Edge} :
    f ∈ cutRemainder G color e ↔ f ∈ G ∧ meet e f = false ∧ color f ≠ color e := by
  simp [cutRemainder,Bool.and_eq_true]

theorem localRemainder_perm {F : List Mask} {G : List Edge} {color : Edge → Label}
    (h : ProperFanoColoring F G color) (e : Edge) :
    ((localRemainder G color e).map (liftE e)).Perm (cutRemainder G color e) := by
  have hN : (localRemainder G color e).Nodup := (List.nodup_finRange 10).filter _
  have hn := map_nodup_of_injective hN (liftE_injective e)
  apply (List.perm_ext_iff_of_nodup hn (h.nodup.filter _)).mpr
  intro f
  constructor
  · intro hf
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hf
    exact List.contains_iff_mem.mp (List.mem_filter.mp ha).2
  · intro hf
    obtain ⟨a,ha⟩ := (no_meet_iff_lift e f).mp (mem_cutRemainder.mp hf).2.1
    exact List.mem_map.mpr ⟨a,List.mem_filter.mpr
      ⟨List.mem_finRange a,List.contains_iff_mem.mpr (ha.symm ▸ hf)⟩,ha⟩

theorem graph_five_vertex_restriction {F : List Mask} {G : List Edge} {color : Edge → Label}
    (D : ResidualFano F) (h : ProperFanoColoring F G color) {e : Edge} (he : e ∈ G) :
    (cutRemainder G color e).length ≤ 6 ∧ ((cutRemainder G color e).length = 6 →
      ∃ v : Vertex, incident v e = false ∧ ∀ f ∈ cutRemainder G color e, incident v f = false) := by
  let R := localRemainder G color e
  let g := fun f : FanoLocal.Edge => fanoLine F (color e) (color (liftE e f))
  have hN : R.Nodup := (List.nodup_finRange 10).filter _
  let C := fanoStar F (color e)
  have hC : C.length ≤ 3 := Nat.le_of_eq (D.degree_three _ (h.active e he))
  have hr (f : FanoLocal.Edge) (hf : f ∈ R) :
      liftE e f ∈ G ∧ meet e (liftE e f) = false ∧ color (liftE e f) ≠ color e :=
    mem_cutRemainder.mp (List.contains_iff_mem.mp (List.mem_filter.mp hf).2)
  have hg (f : FanoLocal.Edge) (hf : f ∈ R) :
      g f ∈ F ∧ bit (g f) (color e) ∧ bit (g f) (color (liftE e f)) :=
    fanoLine_spec D (h.active e he) (h.active _ (hr f hf).1) (Ne.symm (hr f hf).2.2)
  have hCol : ∀ f ∈ R, g f ∈ C := fun f hf => mem_fanoStar.mpr ⟨(hg f hf).1,(hg f hf).2.1⟩
  have hDeg (k : Mask) (v : FanoLocal.Vertex) :
      FanoLocal.starSize (R.filter (fun a => decide (g a = k))) v ≤ 2 := by
    let A := (R.filter (fun a => decide (g a = k))).filter (FanoLocal.incident v)
    have hmA (f : FanoLocal.Edge) (hf : f ∈ A) :
        f ∈ R ∧ g f = k ∧ FanoLocal.incident v f = true := by
      obtain ⟨h₁,h₂⟩ := List.mem_filter.mp hf
      obtain ⟨h₁,h₃⟩ := List.mem_filter.mp h₁
      exact ⟨h₁,of_decide_eq_true h₃,h₂⟩
    have hNa : A.Nodup := (hN.filter _).filter _
    unfold FanoLocal.starSize
    rw [List.countP_eq_length_filter]
    change A.length ≤ 2
    by_cases hA : A = []
    · simp [hA]
    · have hex : ∃ a, a ∈ A := by
        cases hL : A with
        | nil => exact False.elim (hA hL)
        | cons a as => exact ⟨a,by simp⟩
      obtain ⟨a,ha⟩ := hex
      have hk := hg a (hmA a ha).1
      rw [(hmA a ha).2.1] at hk
      have hi : (A.map (fun a => color (liftE e a))).Nodup := by
        apply nodup_map_of_injOn hNa
        intro a ha b hb hEq
        have h₁ := hmA a ha
        have h₂ := hmA b hb
        have h' : liftE e a = liftE e b := h.proper (liftV e v) _ _
          (hr a h₁.1).1 (hr b h₂.1).1 ((lift_incident_exact e v a).symm.trans h₁.2.2)
          ((lift_incident_exact e v b).symm.trans h₂.2.2) hEq
        exact liftE_injective e a b h'
      have hnK : (support k).Nodup := (List.nodup_finRange 14).filter _
      have hsub : A.map (fun a => color (liftE e a)) ⊆ (support k).erase (color e) := by
        intro q hq
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
        have h₁ := hmA a ha
        have h' := (hg a h₁.1).2.2
        rw [h₁.2.1] at h'
        exact hnK.mem_erase_iff.mpr ⟨(hr a h₁.1).2.2,mem_support.mpr h'⟩
      have hLen := hi.length_le_of_subset hsub
      rw [List.length_map,List.length_erase_of_mem (mem_support.mpr hk.2.1),(D.triples k hk.1).2] at hLen
      omega
  have hCross (a : FanoLocal.Edge) (ha : a ∈ R) (b : FanoLocal.Edge) (hb : b ∈ R) (hn : g a ≠ g b) :
      FanoLocal.meet a b = true := by
    rw [lift_meet_exact]
    cases hd : meet (liftE e a) (liftE e b) <;> first | rfl | exfalso
    have h₁ := hr a ha
    have h₂ := hr b hb
    have hne : color (liftE e a) ≠ color (liftE e b) := by
      intro hEq
      exact hn (congrArg (fanoLine F (color e)) hEq)
    obtain ⟨t,ht,htE,htA,htB⟩ := h.collinear e _ _ he h₁.1 h₂.1 h₁.2.1 h₂.2.1 hd
      (Ne.symm h₁.2.2) (Ne.symm h₂.2.2) hne
    have ha' := fanoLine_unique D (h.active e he) (h.active _ h₁.1) (Ne.symm h₁.2.2) ht htE htA
    have hb' := fanoLine_unique D (h.active e he) (h.active _ h₂.1) (Ne.symm h₂.2.2) ht htE htB
    exact hn (ha'.symm.trans hb')
  obtain ⟨hLen,hIso⟩ := FanoLocal.restricted_three_group_remainder hN hC g hCol hDeg hCross
  have hPerm := localRemainder_perm h e
  have hSize := hPerm.length_eq
  rw [List.length_map] at hSize
  change R.length = _ at hSize
  refine ⟨by omega,?_⟩
  intro hSix
  obtain ⟨v,hv⟩ := hIso (hSize.trans hSix)
  refine ⟨liftV e v,liftV_not_incident e v,?_⟩
  intro f hf
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (hPerm.mem_iff.mpr hf)
  exact (lift_incident_exact e v a).symm.trans (hv a ha)

#print axioms graph_five_vertex_restriction
end FanoGraph
end ShanDenseSemantics
