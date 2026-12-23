import FQOrbitPencilE12

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQOrbitPencil
open ShanRankNineArithmetic.B51Geometry.FourSix ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause
def T : List Entry := t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8 ++ t9 ++ t10 ++ t11 ++ t12
theorem allA : ∀ e∈T,e.act.ok canon pool 9=true := by
  intro e he
  have h : e∈t0 ∨ e∈t1 ∨ e∈t2 ∨ e∈t3 ∨ e∈t4 ∨ e∈t5 ∨ e∈t6 ∨ e∈t7 ∨ e∈t8 ∨ e∈t9 ∨ e∈t10 ∨ e∈t11 ∨ e∈t12 := by simpa only [T,List.mem_append,or_assoc] using he
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact A0 e h
  · exact A1 e h
  · exact A2 e h
  · exact A3 e h
  · exact A4 e h
  · exact A5 e h
  · exact A6 e h
  · exact A7 e h
  · exact A8 e h
  · exact A9 e h
  · exact A10 e h
  · exact A11 e h
  · exact A12 e h
theorem allK : ∀ e∈T,e.ok pool reps=true := by
  intro e he
  have h : e∈t0 ∨ e∈t1 ∨ e∈t2 ∨ e∈t3 ∨ e∈t4 ∨ e∈t5 ∨ e∈t6 ∨ e∈t7 ∨ e∈t8 ∨ e∈t9 ∨ e∈t10 ∨ e∈t11 ∨ e∈t12 := by simpa only [T,List.mem_append,or_assoc] using he
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact K0 e h
  · exact K1 e h
  · exact K2 e h
  · exact K3 e h
  · exact K4 e h
  · exact K5 e h
  · exact K6 e h
  · exact K7 e h
  · exact K8 e h
  · exact K9 e h
  · exact K10 e h
  · exact K11 e h
  · exact K12 e h
theorem cov : orbitCoverage pool 9 T=true := by
  have eq : increasing 4 (available pool 9)=T.map Entry.key := rfl
  apply List.all_eq_true.mpr
  intro ks h
  exact List.contains_iff_mem.mpr (eq ▸ h)
theorem normalized {rs : List (List Nat)} (h : AnchorSpec canon rs) :
  ∃ r∈reps,∃ ss,AnchorSpec canon ss ∧ Sorted 9 ss ∧ ∀ p∈keyUnits r,chosen ss p :=
  orbitCut h (covers_of_poolOK h completePool) (by decide) (by decide +kernel) cov allA allK
#print axioms normalized

end FQOrbitPencil
