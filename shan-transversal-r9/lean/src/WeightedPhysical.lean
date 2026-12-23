import SplitPhysical
namespace ShanDenseSemantics.PaschSplitCut
open ShanDenseSearch
abbrev WKey := Nat × Key
def weight (W : List WKey) : Nat := (W.map Prod.fst).sum
def hits (t : Mask) (W : List WKey) : Nat :=
  (W.map fun z => if owns t z.2 then z.1 else 0).sum
def payment (X : List Mask) (W : List WKey) : Nat :=
  (W.map fun z => z.1 * X.countP (fun t => owns t z.2)).sum
theorem payment_cons (t : Mask) (X : List Mask) (W : List WKey) :
    payment (t::X) W = hits t W + payment X W := by
  induction W with
  | nil => simp [hits,payment]
  | cons z W ih =>
    change z.1 * (t::X).countP (fun a => owns a z.2) + payment (t::X) W = ((if owns t z.2 then z.1 else 0) + hits t W) + (z.1 * X.countP (fun a => owns a z.2) + payment X W)
    rw [ih,List.countP_cons]
    cases hh : owns t z.2 <;> simp [Nat.mul_add] <;> omega
theorem pay_lower (k : Nat) (X : List Mask) (W : List WKey)
    (lo : ∀ t ∈ X, k ≤ hits t W) : k * X.length ≤ payment X W := by
  induction X with
  | nil => simp
  | cons x X ih =>
    have h := ih (fun t ht => lo t (List.mem_cons_of_mem _ ht))
    have a := lo x (by simp)
    rw [payment_cons,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega
theorem pay_upper (X : List Mask) (W : List WKey)
    (hi : ∀ z ∈ W, X.countP (fun t => owns t z.2) ≤ 1) : payment X W ≤ weight W := by
  induction W with
  | nil => simp [payment,weight]
  | cons z W ih =>
    have h := ih (fun t ht => hi t (List.mem_cons_of_mem _ ht))
    have a := Nat.mul_le_mul_left z.1 (hi z (by simp))
    change z.1 * X.countP _ + payment X W ≤ z.1 + weight W
    simpa using Nat.add_le_add a h

def enough (D old : List Mask) (k : Nat) (W : List WKey) : Bool :=
  (paschSlots D).all fun s => s.2.all fun t =>
    hasTwoOn paschF t || !(allow old t) || (k ≤ hits t W)
theorem physical_weighted_cap {m u w v : Nat} {H D E old : List Mask} {k : Nat} {W : List WKey}
    (h : BBPhysical m u w v H D E) (nd : old.Nodup) (hs : old ⊆ H)
    (checked : enough D old k W = true) (cl : cliques old (W.map Prod.snd) = true) : k * v ≤ weight W := by
  let X := E.filter (fun t => hasTwoOn paschF t == false)
  have hX (t) (ht : t ∈ X) : t ∈ E ∧ hasTwoOn paschF t = false := by
    simpa [X] using ht
  have hEH : E ⊆ H := fun _ ht => h.perm.mem_iff.mp (List.mem_append_right _ ht)
  have hnE := (List.nodup_append.mp (h.perm.symm.nodup h.nodup)).2.1
  have coh := coherent_of_semantics h.triples h.linear h.noFour h.residue
  have hfit : Pasch25U2W0Audit.PaschCompletion H D E :=
    ⟨h.nodup,h.triples,h.linear,h.noFour,h.residue,h.deg,h.perm,h.pureA,h.pureF⟩
  obtain ⟨Z,fit,zp,_⟩ := hfit.fits
  have tags := fit.tag_property (P := fun _ t => (hasTwoOn paschF t || !(allow old t) || (k ≤ hits t W)) = true)
    (fun s hs' t ht => List.all_eq_true.mp (List.all_eq_true.mp checked s hs') t ht)
  have uniq : ∀ x ∈ H, ∀ y ∈ H, ∀ p ∈ W.map Prod.snd, owns x p = true → owns y p = true → x = y := by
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
  have lo : ∀ t ∈ X, k ≤ hits t W := by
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
    simpa [htf,hh] using r
  rw [← h.countA, List.countP_eq_length_filter]
  apply Nat.le_trans (pay_lower k X W lo) (pay_upper X W ?_)
  intro z hz
  let Y := X.filter (fun t => owns t z.2)
  have cap := cover_count (X:=Y) (H:=H) (C:=[z.2]) (by
    intro x hx y hy p hp
    have eqn : p = z.2 := by simpa using hp
    subst p
    exact uniq x hx y hy z.2 (List.mem_map.mpr ⟨z,hz,rfl⟩))
    ((hnE.filter _).filter _) (by
      intro t ht
      exact hEH (hX t (List.mem_filter.mp ht).1).1) (by
      intro t ht
      exact ⟨z.2,by simp,(List.mem_filter.mp ht).2⟩)
  simpa [Y,List.countP_eq_length_filter] using cap


end ShanDenseSemantics.PaschSplitCut

