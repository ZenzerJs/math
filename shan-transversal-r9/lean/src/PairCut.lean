import BBDense14U2Adapter
namespace ShanDenseSemantics.PaschPairCut
open ShanDenseSearch
abbrev Key := Label × Label
def owns (t : Mask) (p : Key) : Bool :=
  (p.1 != p.2) && t.testBit p.1.val && t.testBit p.2.val

theorem key_eq {H : List Mask} (lin : Linear H) {x y : Mask}
    (hx : x ∈ H) (hy : y ∈ H) (p : Key)
    (h1 : owns x p = true) (h2 : owns y p = true) : x = y := by
  simp only [owns, Bool.and_eq_true_iff, bne_iff_ne] at h1 h2
  by_cases h : x = y
  · exact h
  exact False.elim <| h1.1.1 (lin x hx y hy h p.1 p.2 h1.1.2 h2.1.2 h1.2 h2.2)

private theorem nd_map_local {α β : Type} {l : List α} (f : α → β)
    (hd : l.Nodup) (inj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hd
    apply List.nodup_cons.mpr
    constructor
    · intro h
      obtain ⟨y,hy,he⟩ := List.mem_map.mp h
      exact hn ((inj y (by simp [hy]) x (by simp) he) ▸ hy)
    · exact ih ht (fun y hy z hz => inj y (List.mem_cons_of_mem _ hy) z (List.mem_cons_of_mem _ hz))

theorem cover_count {H X : List Mask} {C : List Key} (lin : Linear H)
    (hn : X.Nodup) (hsub : X ⊆ H) (hc : ∀ t ∈ X, ∃ p ∈ C, owns t p = true) :
    X.length ≤ C.length := by
  classical
  let f := fun t => (C.find? (owns t)).getD (0,0)
  have hf : ∀ t ∈ X, f t ∈ C ∧ owns t (f t) = true := by
    intro t ht
    obtain ⟨p,hp,hh⟩ := hc t ht
    cases eqn : C.find? (owns t) with
    | none =>
      exact False.elim ((List.find?_eq_none.mp eqn p hp) hh)
    | some q =>
      simpa [f,eqn] using And.intro (List.mem_of_find?_eq_some eqn) (List.find?_some eqn)
  have nd := nd_map_local f hn (by
    intro x hx y hy eqn
    apply key_eq lin (hsub hx) (hsub hy) (f x) (hf x hx).2
    rw [eqn]
    exact (hf y hy).2)
  have incl : X.map f ⊆ C := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    exact (hf x hx).1
  simpa using nd.length_le_of_subset incl

def allow (old : List Mask) (t : Mask) : Bool := old.contains t || admissible 4 old t
def covered (D old : List Mask) (C : List Key) : Bool :=
  (paschSlots D).all fun s => s.2.all fun t =>
    hasTwoOn paschF t || !(allow old t) || C.any (owns t)

theorem physical_cover_cap {m u w v : Nat} {H D E old : List Mask} {C : List Key}
    (h : BBPhysical m u w v H D E) (nd : old.Nodup) (hs : old ⊆ H)
    (checked : covered D old C = true) : v ≤ C.length := by
  let X := E.filter (fun t => hasTwoOn paschF t == false)
  have hX (t) (ht : t ∈ X) : t ∈ E ∧ hasTwoOn paschF t = false := by
    simpa [X] using ht
  have hEH : E ⊆ H := fun _ ht => h.perm.mem_iff.mp (List.mem_append_right _ ht)
  have hnE := (List.nodup_append.mp (h.perm.symm.nodup h.nodup)).2.1
  have coh := coherent_of_semantics h.triples h.linear h.noFour h.residue
  have hfit : Pasch25U2W0Audit.PaschCompletion H D E :=
    ⟨h.nodup,h.triples,h.linear,h.noFour,h.residue,h.deg,h.perm,h.pureA,h.pureF⟩
  obtain ⟨Z,fit,zp,_⟩ := hfit.fits
  have tags := fit.tag_property (P := fun _ t => (hasTwoOn paschF t || !(allow old t) || C.any (owns t)) = true)
    (fun s hs' t ht => List.all_eq_true.mp (List.all_eq_true.mp checked s hs') t ht)
  have cap := cover_count (X:=X) (C:=C) h.linear (hnE.filter _) (fun _ ht => hEH (hX _ ht).1) (by
    intro t ht
    obtain ⟨he,htf⟩ := hX _ ht
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (zp.mem_iff.mpr he)
    have hh : allow old z.2 = true := by
      by_cases hold : z.2 ∈ old
      · exact Bool.or_eq_true_iff.mpr (.inl (List.contains_iff_mem.mpr hold))
      · apply Bool.or_eq_true_iff.mpr ∘ Or.inr
        exact coh old z.2 (List.nodup_cons.mpr ⟨hold,nd⟩) (by
          intro e eIn
          rcases List.mem_cons.mp eIn with rfl | h'
          · exact hEH he
          · exact hs h')
    have r := tags z hz
    simp [htf,hh] at r
    obtain ⟨a,b,hab,hab'⟩ := r
    exact ⟨(a,b),hab,hab'⟩)
  rw [← h.countA, List.countP_eq_length_filter]
  exact cap

def key112 : List Key := [(0,4),(0,5),(1,10),(1,11),(2,8),(2,9),(2,12),(2,13),(3,7),(4,6),(5,6),(7,10),(7,11)]
def old112 : List Mask := paschPartialSeed [73] ++ [8450,4610,3076]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem checked112 : covered [73] old112 key112 = true := by decide +kernel
theorem exclude112 {H E : List Mask} (h : BBPhysical 24 3 3 14 H [73] E)
    (h8450 : 8450 ∈ H) (h4610 : 4610 ∈ H) (h3076 : 3076 ∈ H) : False := by
  have hs : old112 ⊆ H := by
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact h.perm.mem_iff.mp (List.mem_append_left _ ht)
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
  have cap := physical_cover_cap h (old := old112) (by decide +kernel) hs checked112
  change 14 ≤ 13 at cap
  omega
#print axioms exclude112

def key334 : List Key := [(0,5),(1,6),(1,7),(2,6),(2,7),(3,10),(3,11),(4,8),(4,9),(4,12),(4,13),(5,10),(5,11)]
def old334 : List Mask := paschPartialSeed [193] ++ [8456,4616,3088]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem checked334 : covered [193] old334 key334 = true := by decide +kernel
theorem exclude334 {H E : List Mask} (h : BBPhysical 24 3 3 14 H [193] E)
    (h8456 : 8456 ∈ H) (h4616 : 4616 ∈ H) (h3088 : 3088 ∈ H) : False := by
  have hs : old334 ⊆ H := by
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact h.perm.mem_iff.mp (List.mem_append_left _ ht)
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
  have cap := physical_cover_cap h (old := old334) (by decide +kernel) hs checked334
  change 14 ≤ 13 at cap
  omega
#print axioms exclude334
end ShanDenseSemantics.PaschPairCut
