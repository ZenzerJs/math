import BBDense14U2Adapter
namespace ShanDenseSemantics.PaschSplitCut
open ShanDenseSearch
abbrev Key := List Mask
def owns (t : Mask) (p : Key) := p.contains t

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

theorem cover_count {H X : List Mask} {C : List Key} (unique : ∀ x ∈ H, ∀ y ∈ H, ∀ p ∈ C, owns x p = true → owns y p = true → x = y)
    (hn : X.Nodup) (hsub : X ⊆ H) (hc : ∀ t ∈ X, ∃ p ∈ C, owns t p = true) :
    X.length ≤ C.length := by
  classical
  let f := fun t => (C.find? (owns t)).getD []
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
    apply unique x (hsub hx) y (hsub hy) (f x) (hf x hx).1 (hf x hx).2
    rw [eqn]
    exact (hf y hy).2)
  have incl : X.map f ⊆ C := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    exact (hf x hx).1
  simpa using nd.length_le_of_subset incl

def allow (old : List Mask) (t : Mask) : Bool := old.contains t || admissible 4 old t
def covered (D old ban : List Mask) (C : List Key) : Bool :=
  (paschSlots D).all fun s => s.2.all fun t =>
    hasTwoOn paschF t || ban.contains t || !(allow old t) || C.any (owns t)

def cliques (old : List Mask) (C : List Key) : Bool :=
  C.all fun q => q.all fun t =>
    q.all (fun s => s == t || (!(old.contains t) && !(old.contains s) && !(admissible 4 (t::old) s)))

theorem physical_cover_cap {m u w v : Nat} {H D E old ban : List Mask} {C : List Key}
    (h : BBPhysical m u w v H D E) (nd : old.Nodup) (hs : old ⊆ H)
    (hb : ∀ t ∈ ban, t ∉ H) (checked : covered D old ban C = true) (cl : cliques old C = true) : v ≤ C.length := by
  let X := E.filter (fun t => hasTwoOn paschF t == false)
  have hX (t) (ht : t ∈ X) : t ∈ E ∧ hasTwoOn paschF t = false := by
    simpa [X] using ht
  have hEH : E ⊆ H := fun _ ht => h.perm.mem_iff.mp (List.mem_append_right _ ht)
  have hnE := (List.nodup_append.mp (h.perm.symm.nodup h.nodup)).2.1
  have coh := coherent_of_semantics h.triples h.linear h.noFour h.residue
  have hfit : Pasch25U2W0Audit.PaschCompletion H D E :=
    ⟨h.nodup,h.triples,h.linear,h.noFour,h.residue,h.deg,h.perm,h.pureA,h.pureF⟩
  obtain ⟨Z,fit,zp,_⟩ := hfit.fits
  have tags := fit.tag_property (P := fun _ t => (hasTwoOn paschF t || ban.contains t || !(allow old t) || C.any (owns t)) = true)
    (fun s hs' t ht => List.all_eq_true.mp (List.all_eq_true.mp checked s hs') t ht)
  have uniq : ∀ x ∈ H, ∀ y ∈ H, ∀ p ∈ C, owns x p = true → owns y p = true → x = y := by
    intro x hx y hy p hp xo yo
    have px := List.contains_iff_mem.mp xo
    have py := List.contains_iff_mem.mp yo
    have chk := List.all_eq_true.mp cl p hp
    by_cases eqn : x = y
    · exact eqn
    have chkx := List.all_eq_true.mp (List.all_eq_true.mp chk x px) y py
    have useful : (!(old.contains x) && !(old.contains y) && !(admissible 4 (x::old) y)) = true := by
      simpa [Ne.symm eqn] using chkx
    obtain ⟨xy,deny⟩ := Bool.and_eq_true_iff.mp useful
    obtain ⟨xx,yy⟩ := Bool.and_eq_true_iff.mp xy
    have nx : x ∉ old := by simpa using xx
    have ny : y ∉ old := by simpa using yy
    have dis : y ∉ x::old := by simp [Ne.symm eqn,ny]
    have adm := coh (x::old) y (List.nodup_cons.mpr ⟨dis,List.nodup_cons.mpr ⟨nx,nd⟩⟩) (by
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hy
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hx
      exact hs ht)
    simp [adm] at deny
  have cap := cover_count (X:=X) (C:=C) uniq (hnE.filter _) (fun _ ht => hEH (hX _ ht).1) (by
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
    have nt : z.2 ∉ ban := fun ht => hb _ ht (hEH he)
    simp [htf,nt,hh] at r
    exact r)
  rw [← h.countA, List.countP_eq_length_filter]
  exact cap


end ShanDenseSemantics.PaschSplitCut

