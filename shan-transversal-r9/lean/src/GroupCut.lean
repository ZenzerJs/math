import BBDense14U2Adapter
namespace ShanDenseSemantics.PaschGroupCut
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
def covered (D old : List Mask) (C : List Key) : Bool :=
  (paschSlots D).all fun s => s.2.all fun t =>
    hasTwoOn paschF t || !(allow old t) || C.any (owns t)

def cliques (old : List Mask) (C : List Key) : Bool :=
  C.all fun q => q.all fun t =>
    !(old.contains t) && q.all (fun s => s == t || !(admissible 4 (t::old) s))

theorem physical_cover_cap {m u w v : Nat} {H D E old : List Mask} {C : List Key}
    (h : BBPhysical m u w v H D E) (nd : old.Nodup) (hs : old ⊆ H)
    (checked : covered D old C = true) (cl : cliques old C = true) : v ≤ C.length := by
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
  have uniq : ∀ x ∈ H, ∀ y ∈ H, ∀ p ∈ C, owns x p = true → owns y p = true → x = y := by
    intro x hx y hy p hp xo yo
    have px := List.contains_iff_mem.mp xo
    have py := List.contains_iff_mem.mp yo
    have chk := List.all_eq_true.mp cl p hp
    have xx := Bool.and_eq_true_iff.mp (List.all_eq_true.mp chk x px)
    have yy := Bool.and_eq_true_iff.mp (List.all_eq_true.mp chk y py)
    by_cases eqn : x = y
    · exact eqn
    have nx : x ∉ old := by simpa using xx.1
    have ny : y ∉ old := by simpa using yy.1
    have dis : y ∉ x::old := by simp [Ne.symm eqn,ny]
    have adm := coh (x::old) y (List.nodup_cons.mpr ⟨dis,List.nodup_cons.mpr ⟨nx,nd⟩⟩) (by
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hy
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hx
      exact hs ht)
    have deny := List.all_eq_true.mp xx.2 y py
    simp [Ne.symm eqn,adm] at deny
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
    simp [htf,hh] at r
    exact r)
  rw [← h.countA, List.countP_eq_length_filter]
  exact cap


def key114 : List Key := [[268,524,1036,2060,4108,8204],[273,529,4113,8209],[276,532,2082,2178,2208,4116,8212],[289,545,1057,2081,4129,8225],[324,580,1092,2177,4164,8321],[336,592,1160,1184,4176,8272],[385,641,1153,2116,4225,8260],[1034,1058,1090,1154],[392,608,1120,2144,4232,8288],[1156,2180],[352,648,1160,2184,4192,8328],[2058,2082,2114,2178],[400,656,1060,2084,4240,8336]]
def old114 : List Mask := paschPartialSeed [73] ++ [8450,4610,3088]
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem checked114 : covered [73] old114 key114 = true := by decide +kernel
theorem cliques114 : cliques old114 key114 = true := by decide +kernel
theorem exclude114 {H E : List Mask} (h : BBPhysical 24 3 3 14 H [73] E)
    (h8450 : 8450 ∈ H) (h4610 : 4610 ∈ H) (h3088 : 3088 ∈ H) : False := by
  have hs : old114 ⊆ H := by
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact h.perm.mem_iff.mp (List.mem_append_left _ ht)
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
  have cap := physical_cover_cap h (old := old114) (by decide +kernel) hs checked114 cliques114
  change 14 ≤ 13 at cap
  omega
#print axioms exclude114
end ShanDenseSemantics.PaschGroupCut
