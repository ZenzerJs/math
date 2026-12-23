import Loose5443ActualTransport
import Four4444CommonRoster
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
namespace OML.Four4444.Common
open B51Zero ShanRankNineArithmetic.B51Geometry ShanRankNineArithmetic.B51Geometry.LooseTransport20
theorem real3 {W : List Nat} (h : W∈r3) : ∃ P, permOK P=true ∧ (model.map (commonMoveTripleMask P)).Perm model ∧ ∃ r∈reps,(W.map (commonMoveTripleMask P)).Perm r := by
  simp only [r3,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨[0,1,2,3,4,5,6,7,8,9],by decide +kernel,by decide +kernel,[3,5,9,48],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,1,2,3,4,6,5,7,8,9],by decide +kernel,by decide +kernel,[3,5,9,48],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,1,2,3,4,5,6,7,8,9],by decide +kernel,by decide +kernel,[3,5,9,96],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,1,2,4,3,5,6,7,8,9],by decide +kernel,by decide +kernel,[3,5,9,48],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,1,2,4,3,6,5,7,8,9],by decide +kernel,by decide +kernel,[3,5,9,48],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,1,2,4,3,5,6,7,8,9],by decide +kernel,by decide +kernel,[3,5,9,96],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,1,2,5,6,3,4,7,8,9],by decide +kernel,by decide +kernel,[3,5,9,96],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,1,2,5,6,4,3,7,8,9],by decide +kernel,by decide +kernel,[3,5,9,96],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,1,2,3,4,5,6,7,8,9],by decide +kernel,by decide +kernel,[3,5,24,96],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,1,2,5,6,3,4,7,8,9],by decide +kernel,by decide +kernel,[3,5,9,48],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,1,2,6,5,3,4,7,8,9],by decide +kernel,by decide +kernel,[3,5,9,48],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,1,2,5,6,4,3,7,8,9],by decide +kernel,by decide +kernel,[3,5,9,48],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,1,2,3,4,5,6,7,8,9],by decide +kernel,by decide +kernel,[3,5,40,80],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,1,2,6,5,4,3,7,8,9],by decide +kernel,by decide +kernel,[3,5,9,48],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,1,2,3,4,6,5,7,8,9],by decide +kernel,by decide +kernel,[3,5,40,80],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,3,4,1,2,5,6,7,8,9],by decide +kernel,by decide +kernel,[3,5,9,48],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,3,4,1,2,6,5,7,8,9],by decide +kernel,by decide +kernel,[3,5,9,48],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,3,4,1,2,5,6,7,8,9],by decide +kernel,by decide +kernel,[3,5,9,96],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,1,2,3,4,5,6,7,8,9],by decide +kernel,by decide +kernel,[3,9,20,33],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,1,2,3,4,6,5,7,8,9],by decide +kernel,by decide +kernel,[3,9,20,33],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,1,2,3,4,5,6,7,8,9],by decide +kernel,by decide +kernel,[3,9,20,96],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,1,2,5,6,3,4,7,8,9],by decide +kernel,by decide +kernel,[3,9,20,33],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,5,6,1,2,3,4,7,8,9],by decide +kernel,by decide +kernel,[3,9,20,33],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,1,2,5,6,4,3,7,8,9],by decide +kernel,by decide +kernel,[3,9,20,33],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,1,2,3,4,5,6,7,8,9],by decide +kernel,by decide +kernel,[3,9,36,80],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,5,6,1,2,4,3,7,8,9],by decide +kernel,by decide +kernel,[3,9,20,33],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,1,2,3,4,6,5,7,8,9],by decide +kernel,by decide +kernel,[3,9,36,80],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,1,2,4,3,5,6,7,8,9],by decide +kernel,by decide +kernel,[3,9,20,33],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,1,2,4,3,6,5,7,8,9],by decide +kernel,by decide +kernel,[3,9,20,33],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,1,2,4,3,5,6,7,8,9],by decide +kernel,by decide +kernel,[3,9,20,96],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,3,4,5,6,1,2,7,8,9],by decide +kernel,by decide +kernel,[3,5,9,48],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,1,2,5,6,3,4,7,8,9],by decide +kernel,by decide +kernel,[3,9,36,80],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,1,2,5,6,4,3,7,8,9],by decide +kernel,by decide +kernel,[3,9,36,80],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,1,2,6,5,3,4,7,8,9],by decide +kernel,by decide +kernel,[3,9,20,33],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,5,6,2,1,3,4,7,8,9],by decide +kernel,by decide +kernel,[3,9,20,33],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,1,2,6,5,4,3,7,8,9],by decide +kernel,by decide +kernel,[3,9,20,33],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,1,2,4,3,5,6,7,8,9],by decide +kernel,by decide +kernel,[3,9,36,80],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,5,6,2,1,4,3,7,8,9],by decide +kernel,by decide +kernel,[3,9,20,33],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,1,2,4,3,6,5,7,8,9],by decide +kernel,by decide +kernel,[3,9,36,80],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,3,4,6,5,1,2,7,8,9],by decide +kernel,by decide +kernel,[3,5,9,48],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,1,2,6,5,3,4,7,8,9],by decide +kernel,by decide +kernel,[3,9,36,80],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,1,2,6,5,4,3,7,8,9],by decide +kernel,by decide +kernel,[3,9,36,80],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,3,4,5,6,1,2,7,8,9],by decide +kernel,by decide +kernel,[3,5,9,96],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,1,2,5,6,3,4,7,8,9],by decide +kernel,by decide +kernel,[3,9,20,96],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,1,2,5,6,4,3,7,8,9],by decide +kernel,by decide +kernel,[3,9,20,96],by decide +kernel,by decide +kernel⟩
theorem real5 {W : List Nat} (h : W∈r5) : ∃ P, permOK P=true ∧ (model.map (commonMoveTripleMask P)).Perm model ∧ ∃ r∈reps,(W.map (commonMoveTripleMask P)).Perm r := by
  simp only [r5,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨[0,4,3,1,2,5,6,7,8,9],by decide +kernel,by decide +kernel,[3,5,9,48],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,4,3,1,2,6,5,7,8,9],by decide +kernel,by decide +kernel,[3,5,9,48],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,4,3,1,2,5,6,7,8,9],by decide +kernel,by decide +kernel,[3,5,9,96],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,2,1,3,4,5,6,7,8,9],by decide +kernel,by decide +kernel,[3,9,20,33],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,2,1,3,4,6,5,7,8,9],by decide +kernel,by decide +kernel,[3,9,20,33],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,2,1,3,4,5,6,7,8,9],by decide +kernel,by decide +kernel,[3,9,20,96],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,2,1,5,6,3,4,7,8,9],by decide +kernel,by decide +kernel,[3,9,20,33],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,6,5,1,2,3,4,7,8,9],by decide +kernel,by decide +kernel,[3,9,20,33],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,2,1,5,6,4,3,7,8,9],by decide +kernel,by decide +kernel,[3,9,20,33],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,2,1,3,4,5,6,7,8,9],by decide +kernel,by decide +kernel,[3,9,36,80],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,6,5,1,2,4,3,7,8,9],by decide +kernel,by decide +kernel,[3,9,20,33],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,2,1,3,4,6,5,7,8,9],by decide +kernel,by decide +kernel,[3,9,36,80],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,2,1,4,3,5,6,7,8,9],by decide +kernel,by decide +kernel,[3,9,20,33],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,2,1,4,3,6,5,7,8,9],by decide +kernel,by decide +kernel,[3,9,20,33],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,2,1,4,3,5,6,7,8,9],by decide +kernel,by decide +kernel,[3,9,20,96],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,4,3,5,6,1,2,7,8,9],by decide +kernel,by decide +kernel,[3,5,9,48],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,2,1,5,6,3,4,7,8,9],by decide +kernel,by decide +kernel,[3,9,36,80],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,2,1,5,6,4,3,7,8,9],by decide +kernel,by decide +kernel,[3,9,36,80],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,2,1,6,5,3,4,7,8,9],by decide +kernel,by decide +kernel,[3,9,20,33],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,6,5,2,1,3,4,7,8,9],by decide +kernel,by decide +kernel,[3,9,20,33],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,2,1,6,5,4,3,7,8,9],by decide +kernel,by decide +kernel,[3,9,20,33],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,2,1,4,3,5,6,7,8,9],by decide +kernel,by decide +kernel,[3,9,36,80],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,6,5,2,1,4,3,7,8,9],by decide +kernel,by decide +kernel,[3,9,20,33],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,2,1,4,3,6,5,7,8,9],by decide +kernel,by decide +kernel,[3,9,36,80],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,4,3,6,5,1,2,7,8,9],by decide +kernel,by decide +kernel,[3,5,9,48],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,2,1,6,5,3,4,7,8,9],by decide +kernel,by decide +kernel,[3,9,36,80],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,2,1,6,5,4,3,7,8,9],by decide +kernel,by decide +kernel,[3,9,36,80],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,4,3,5,6,1,2,7,8,9],by decide +kernel,by decide +kernel,[3,5,9,96],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,2,1,5,6,3,4,7,8,9],by decide +kernel,by decide +kernel,[3,9,20,96],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,2,1,5,6,4,3,7,8,9],by decide +kernel,by decide +kernel,[3,9,20,96],by decide +kernel,by decide +kernel⟩
theorem real6 {W : List Nat} (h : W∈r6) : ∃ P, permOK P=true ∧ (model.map (commonMoveTripleMask P)).Perm model ∧ ∃ r∈reps,(W.map (commonMoveTripleMask P)).Perm r := by
  simp only [r6,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨[0,5,6,1,2,3,4,7,8,9],by decide +kernel,by decide +kernel,[3,5,9,96],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,5,6,1,2,4,3,7,8,9],by decide +kernel,by decide +kernel,[3,5,9,96],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,3,4,1,2,5,6,7,8,9],by decide +kernel,by decide +kernel,[3,5,24,96],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,5,6,3,4,1,2,7,8,9],by decide +kernel,by decide +kernel,[3,5,9,96],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,5,6,1,2,3,4,7,8,9],by decide +kernel,by decide +kernel,[3,9,20,96],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,5,6,1,2,4,3,7,8,9],by decide +kernel,by decide +kernel,[3,9,20,96],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,5,6,4,3,1,2,7,8,9],by decide +kernel,by decide +kernel,[3,5,9,96],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,5,6,2,1,3,4,7,8,9],by decide +kernel,by decide +kernel,[3,9,20,96],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,5,6,2,1,4,3,7,8,9],by decide +kernel,by decide +kernel,[3,9,20,96],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,3,4,5,6,1,2,7,8,9],by decide +kernel,by decide +kernel,[3,5,24,96],by decide +kernel,by decide +kernel⟩
theorem real9 {W : List Nat} (h : W∈r9) : ∃ P, permOK P=true ∧ (model.map (commonMoveTripleMask P)).Perm model ∧ ∃ r∈reps,(W.map (commonMoveTripleMask P)).Perm r := by
  simp only [r9,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨[0,5,6,1,2,3,4,7,8,9],by decide +kernel,by decide +kernel,[3,5,9,48],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,6,5,1,2,3,4,7,8,9],by decide +kernel,by decide +kernel,[3,5,9,48],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,5,6,1,2,4,3,7,8,9],by decide +kernel,by decide +kernel,[3,5,9,48],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,3,4,1,2,5,6,7,8,9],by decide +kernel,by decide +kernel,[3,5,40,80],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,6,5,1,2,4,3,7,8,9],by decide +kernel,by decide +kernel,[3,5,9,48],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,3,4,1,2,6,5,7,8,9],by decide +kernel,by decide +kernel,[3,5,40,80],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,5,6,3,4,1,2,7,8,9],by decide +kernel,by decide +kernel,[3,5,9,48],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,5,6,1,2,3,4,7,8,9],by decide +kernel,by decide +kernel,[3,9,36,80],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,5,6,1,2,4,3,7,8,9],by decide +kernel,by decide +kernel,[3,9,36,80],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,6,5,3,4,1,2,7,8,9],by decide +kernel,by decide +kernel,[3,5,9,48],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,5,6,3,4,1,2,7,8,9],by decide +kernel,by decide +kernel,[3,9,36,80],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,5,6,3,4,2,1,7,8,9],by decide +kernel,by decide +kernel,[3,9,36,80],by decide +kernel,by decide +kernel⟩
theorem real10 {W : List Nat} (h : W∈r10) : ∃ P, permOK P=true ∧ (model.map (commonMoveTripleMask P)).Perm model ∧ ∃ r∈reps,(W.map (commonMoveTripleMask P)).Perm r := by
  simp only [r10,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨[0,5,6,4,3,1,2,7,8,9],by decide +kernel,by decide +kernel,[3,5,9,48],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,5,6,2,1,3,4,7,8,9],by decide +kernel,by decide +kernel,[3,9,36,80],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,5,6,2,1,4,3,7,8,9],by decide +kernel,by decide +kernel,[3,9,36,80],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,3,4,5,6,1,2,7,8,9],by decide +kernel,by decide +kernel,[3,5,40,80],by decide +kernel,by decide +kernel⟩
theorem real12 {W : List Nat} (h : W∈r12) : ∃ P, permOK P=true ∧ (model.map (commonMoveTripleMask P)).Perm model ∧ ∃ r∈reps,(W.map (commonMoveTripleMask P)).Perm r := by
  simp only [r12,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨[0,6,5,4,3,1,2,7,8,9],by decide +kernel,by decide +kernel,[3,5,9,48],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,5,6,4,3,1,2,7,8,9],by decide +kernel,by decide +kernel,[3,9,36,80],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,5,6,4,3,2,1,7,8,9],by decide +kernel,by decide +kernel,[3,9,36,80],by decide +kernel,by decide +kernel⟩
  · exact ⟨[0,3,4,6,5,1,2,7,8,9],by decide +kernel,by decide +kernel,[3,5,40,80],by decide +kernel,by decide +kernel⟩
theorem real17 {W : List Nat} (h : W∈r17) : ∃ P, permOK P=true ∧ (model.map (commonMoveTripleMask P)).Perm model ∧ ∃ r∈reps,(W.map (commonMoveTripleMask P)).Perm r := by
  simp [r17] at h
theorem real18 {W : List Nat} (h : W∈r18) : ∃ P, permOK P=true ∧ (model.map (commonMoveTripleMask P)).Perm model ∧ ∃ r∈reps,(W.map (commonMoveTripleMask P)).Perm r := by
  simp [r18] at h
theorem real20 {W : List Nat} (h : W∈r20) : ∃ P, permOK P=true ∧ (model.map (commonMoveTripleMask P)).Perm model ∧ ∃ r∈reps,(W.map (commonMoveTripleMask P)).Perm r := by
  simp [r20] at h
theorem real24 {W : List Nat} (h : W∈r24) : ∃ P, permOK P=true ∧ (model.map (commonMoveTripleMask P)).Perm model ∧ ∃ r∈reps,(W.map (commonMoveTripleMask P)).Perm r := by
  simp [r24] at h
theorem real33 {W : List Nat} (h : W∈r33) : ∃ P, permOK P=true ∧ (model.map (commonMoveTripleMask P)).Perm model ∧ ∃ r∈reps,(W.map (commonMoveTripleMask P)).Perm r := by
  simp [r33] at h
theorem real34 {W : List Nat} (h : W∈r34) : ∃ P, permOK P=true ∧ (model.map (commonMoveTripleMask P)).Perm model ∧ ∃ r∈reps,(W.map (commonMoveTripleMask P)).Perm r := by
  simp [r34] at h
theorem real36 {W : List Nat} (h : W∈r36) : ∃ P, permOK P=true ∧ (model.map (commonMoveTripleMask P)).Perm model ∧ ∃ r∈reps,(W.map (commonMoveTripleMask P)).Perm r := by
  simp [r36] at h
theorem real40 {W : List Nat} (h : W∈r40) : ∃ P, permOK P=true ∧ (model.map (commonMoveTripleMask P)).Perm model ∧ ∃ r∈reps,(W.map (commonMoveTripleMask P)).Perm r := by
  simp [r40] at h
theorem real48 {W : List Nat} (h : W∈r48) : ∃ P, permOK P=true ∧ (model.map (commonMoveTripleMask P)).Perm model ∧ ∃ r∈reps,(W.map (commonMoveTripleMask P)).Perm r := by
  simp [r48] at h
theorem real65 {W : List Nat} (h : W∈r65) : ∃ P, permOK P=true ∧ (model.map (commonMoveTripleMask P)).Perm model ∧ ∃ r∈reps,(W.map (commonMoveTripleMask P)).Perm r := by
  simp [r65] at h
theorem real66 {W : List Nat} (h : W∈r66) : ∃ P, permOK P=true ∧ (model.map (commonMoveTripleMask P)).Perm model ∧ ∃ r∈reps,(W.map (commonMoveTripleMask P)).Perm r := by
  simp [r66] at h
theorem real68 {W : List Nat} (h : W∈r68) : ∃ P, permOK P=true ∧ (model.map (commonMoveTripleMask P)).Perm model ∧ ∃ r∈reps,(W.map (commonMoveTripleMask P)).Perm r := by
  simp [r68] at h
theorem real72 {W : List Nat} (h : W∈r72) : ∃ P, permOK P=true ∧ (model.map (commonMoveTripleMask P)).Perm model ∧ ∃ r∈reps,(W.map (commonMoveTripleMask P)).Perm r := by
  simp [r72] at h
theorem real80 {W : List Nat} (h : W∈r80) : ∃ P, permOK P=true ∧ (model.map (commonMoveTripleMask P)).Perm model ∧ ∃ r∈reps,(W.map (commonMoveTripleMask P)).Perm r := by
  simp [r80] at h
theorem real96 {W : List Nat} (h : W∈r96) : ∃ P, permOK P=true ∧ (model.map (commonMoveTripleMask P)).Perm model ∧ ∃ r∈reps,(W.map (commonMoveTripleMask P)).Perm r := by
  simp [r96] at h
theorem real {W : List Nat} (h : W∈raw) : ∃ P, permOK P=true ∧ (model.map (commonMoveTripleMask P)).Perm model ∧ ∃ r∈reps,(W.map (commonMoveTripleMask P)).Perm r := by
  simp only [raw,List.mem_append,or_assoc] at h
  rcases h with h3|h5|h6|h9|h10|h12|h17|h18|h20|h24|h33|h34|h36|h40|h48|h65|h66|h68|h72|h80|h96
  · exact real3 h3
  · exact real5 h5
  · exact real6 h6
  · exact real9 h9
  · exact real10 h10
  · exact real12 h12
  · exact real17 h17
  · exact real18 h18
  · exact real20 h20
  · exact real24 h24
  · exact real33 h33
  · exact real34 h34
  · exact real36 h36
  · exact real40 h40
  · exact real48 h48
  · exact real65 h65
  · exact real66 h66
  · exact real68 h68
  · exact real72 h72
  · exact real80 h80
  · exact real96 h96
#print axioms real
end OML.Four4444.Common
