import U3NAssemble
import U3NB73_0
import U3NB73_8
import U3NB73_16
import U3NB73_24
import U3NB73_32
import U3NB73_40
import U3NC73
import U3NP73_0
import U3NP73_1
import U3NP73_2
import U3NP73_3
import U3NP73_4
import U3NP73_5
import U3NP73_6
import U3NP73_7
import U3NB193_0
import U3NB193_8
import U3NB193_16
import U3NB193_24
import U3NB193_32
import U3NB193_40
import U3NB193_48
import U3NB193_56
import U3NB193_64
import U3NB193_72
import U3NB193_80
import U3NB193_88
import U3NB193_96
import U3NB193_104
import U3NC193
import U3NP193_0
import U3NP193_1
import U3NP193_2
import U3NP193_3
import U3NP193_4
import U3NP193_5
import U3NP193_6
import U3NP193_7
namespace ShanDenseSemantics.PaschU3Norm
open ShanDenseSearch
theorem books73 : checkedBook 73 = true := by
  have he : b73 = bB73_0 ++ bB73_8 ++ bB73_16 ++ bB73_24 ++ bB73_32 ++ bB73_40 := rfl
  change b73.all (fun pq => act 73 73 pq.1 pq.2) = true
  rw [he]
  simp only [List.all_append,okB73_0,okB73_8,okB73_16,okB73_24,okB73_32,okB73_40,Bool.true_and]
theorem books193 : checkedBook 193 = true := by
  have he : b193 = bB193_0 ++ bB193_8 ++ bB193_16 ++ bB193_24 ++ bB193_32 ++ bB193_40 ++ bB193_48 ++ bB193_56 ++ bB193_64 ++ bB193_72 ++ bB193_80 ++ bB193_88 ++ bB193_96 ++ bB193_104 := rfl
  change b193.all (fun pq => act 193 193 pq.1 pq.2) = true
  rw [he]
  simp only [List.all_append,okB193_0,okB193_8,okB193_16,okB193_24,okB193_32,okB193_40,okB193_48,okB193_56,okB193_64,okB193_72,okB193_80,okB193_88,okB193_96,okB193_104,Bool.true_and]
theorem physical_18 {m v : Nat} {H D E : List Mask} (h : BBPhysical m 3 3 v H D E) :
    ∃ d ∈ ([73,193] : List Nat), ∃ c ∈ can18 d, ∃ K E', BBPhysical m 3 3 v K [d] E' ∧ owners c ⊆ K := by
  apply physical_18_of_tables h
  · intro d hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl | rfl
    · exact books73
    · exact books193
  · intro d hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl | rfl
    · exact okC73
    · exact okC193
  · intro d hd i hi j hj k hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl | rfl
    · change i ∈ [0,1,2,3,4,5,6,7] at hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact List.all_eq_true.mp (List.all_eq_true.mp okP73_0 j hj) k hk
      · exact List.all_eq_true.mp (List.all_eq_true.mp okP73_1 j hj) k hk
      · exact List.all_eq_true.mp (List.all_eq_true.mp okP73_2 j hj) k hk
      · exact List.all_eq_true.mp (List.all_eq_true.mp okP73_3 j hj) k hk
      · exact List.all_eq_true.mp (List.all_eq_true.mp okP73_4 j hj) k hk
      · exact List.all_eq_true.mp (List.all_eq_true.mp okP73_5 j hj) k hk
      · exact List.all_eq_true.mp (List.all_eq_true.mp okP73_6 j hj) k hk
      · exact List.all_eq_true.mp (List.all_eq_true.mp okP73_7 j hj) k hk
    · change i ∈ [0,1,2,3,4,5,6,7] at hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact List.all_eq_true.mp (List.all_eq_true.mp okP193_0 j hj) k hk
      · exact List.all_eq_true.mp (List.all_eq_true.mp okP193_1 j hj) k hk
      · exact List.all_eq_true.mp (List.all_eq_true.mp okP193_2 j hj) k hk
      · exact List.all_eq_true.mp (List.all_eq_true.mp okP193_3 j hj) k hk
      · exact List.all_eq_true.mp (List.all_eq_true.mp okP193_4 j hj) k hk
      · exact List.all_eq_true.mp (List.all_eq_true.mp okP193_5 j hj) k hk
      · exact List.all_eq_true.mp (List.all_eq_true.mp okP193_6 j hj) k hk
      · exact List.all_eq_true.mp (List.all_eq_true.mp okP193_7 j hj) k hk
#print axioms physical_18
end ShanDenseSemantics.PaschU3Norm

