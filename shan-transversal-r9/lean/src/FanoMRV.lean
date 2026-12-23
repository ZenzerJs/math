import ShanDenseSearchCompleteness
namespace ShanDenseSearch.FanoMRV
abbrev Plan := Array (Nat × Array Nat)
/-- The branch index is one-based; 0 is a direct incompatibility check. -/
def check (cap : Nat) (domains : Array (List Nat)) (p : Plan) :
    Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | fuel+1, idx, old => 
    match p[idx]? with
    | none => false
    | some (d, next) =>
      match domains[d]? with
      | none => false
      | some opts =>
        opts.zipIdx.all fun (t,j) =>
          !(old.contains t) &&
          (match next[j]? with
          | none => false
          | some 0 => !(admissible cap old t)
          | some (k+1) => check cap domains p fuel k (t::old))

theorem impossible {cap H domains p fuel idx old}
    (coh : Coherent cap H)
    (hits : ∀ (d : Nat) opts, domains[d]? = some opts → ∃ t ∈ opts, t ∈ H)
    (nd : old.Nodup) (sub : old ⊆ H)
    (ok : check cap domains p fuel idx old = true) : False := by
  induction fuel generalizing idx old with
  | zero => simp [check] at ok
  | succ f ih =>
    cases hr : p[idx]? with
    | none => simp [check,hr] at ok
    | some row =>
      obtain ⟨d,next⟩ := row
      cases ho : domains[d]? with
      | none => simp [check,hr,ho] at ok
      | some opts =>
        simp only [check,hr,ho] at ok
        obtain ⟨t,ht,hm⟩ := hits d opts ho
        obtain ⟨j,hj⟩ := List.mem_iff_getElem.mp ht
        have hp := List.all_eq_true.mp ok (t,j)
          (List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_some_iff.mpr hj))
        change (!old.contains t && _) = true at hp
        obtain ⟨hnt,hh⟩ := Bool.and_eq_true_iff.mp hp
        have nt : (t :: old).Nodup := List.nodup_cons.mpr ⟨by simpa using hnt,nd⟩
        have ns : t :: old ⊆ H := List.cons_subset.mpr ⟨hm,sub⟩
        cases hhj : next[j]? with
        | none => simp [hhj] at hh
        | some k =>
          cases k with
          | zero => simp [hhj, coh old t nt ns] at hh
          | succ k =>
            simp only [hhj] at hh
            exact ih nt ns hh

def aPairs : List Nat := [9,17,33,65,10,18,34,66,12,20,36,68,72,80,96]
def aDomains : Array (List Nat) :=
  (aPairs.map (fun p => (List.range 7).map (fun i => p ||| (1 <<< (i+7))))).toArray

#print axioms impossible
end ShanDenseSearch.FanoMRV

