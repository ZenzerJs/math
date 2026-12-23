import PaschStock

namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
def LeftS6 : List Slot := []
def LeftS5 : List Slot := (false, [388,644,1156,2180,4228,8324]) :: LeftS6
def LeftS4 : List Slot := (false, [324,580,1092,2116,4164,8260]) :: LeftS5
def LeftS3 : List Slot := (false, [386,642,1154,2178,4226,8322]) :: LeftS4
def LeftS2 : List Slot := (false, [322,578,1090,2114,4162,8258]) :: LeftS3
def LeftS1 : List Slot := (false, [385,641,1153,2177,4225,8321]) :: LeftS2
def LeftS0 : List Slot := (false, [321,577,1089,2113,4161,8257]) :: LeftS1
theorem Leftproj25 (old : List Mask) : maxBlock inLeft completeStock25 old = maxBlock inLeft LeftS6 old := by
  rfl
theorem Leftproj24 (old : List Mask) : maxBlock inLeft completeStock24 old = maxBlock inLeft LeftS6 old := by
  change max (maxBlock inLeft completeStock25 old) 0 = _
  rw [Nat.max_zero, Leftproj25]
theorem Leftproj23 (old : List Mask) : maxBlock inLeft completeStock23 old = maxBlock inLeft LeftS6 old := by
  change max (maxBlock inLeft completeStock24 old) 0 = _
  rw [Nat.max_zero, Leftproj24]
theorem Leftproj22 (old : List Mask) : maxBlock inLeft completeStock22 old = maxBlock inLeft LeftS6 old := by
  change max (maxBlock inLeft completeStock23 old) 0 = _
  rw [Nat.max_zero, Leftproj23]
theorem Leftproj21 (old : List Mask) : maxBlock inLeft completeStock21 old = maxBlock inLeft LeftS6 old := by
  change max (maxBlock inLeft completeStock22 old) 0 = _
  rw [Nat.max_zero, Leftproj22]
theorem Leftproj20 (old : List Mask) : maxBlock inLeft completeStock20 old = maxBlock inLeft LeftS6 old := by
  change max (maxBlock inLeft completeStock21 old) 0 = _
  rw [Nat.max_zero, Leftproj21]
theorem Leftproj19 (old : List Mask) : maxBlock inLeft completeStock19 old = maxBlock inLeft LeftS6 old := by
  change max (maxBlock inLeft completeStock20 old) 0 = _
  rw [Nat.max_zero, Leftproj20]
theorem Leftproj18 (old : List Mask) : maxBlock inLeft completeStock18 old = maxBlock inLeft LeftS6 old := by
  change max (maxBlock inLeft completeStock19 old) 0 = _
  rw [Nat.max_zero, Leftproj19]
theorem Leftproj17 (old : List Mask) : maxBlock inLeft completeStock17 old = maxBlock inLeft LeftS5 old := by
  exact block_congr_tail _ _ _ _ _ Leftproj18 old
theorem Leftproj16 (old : List Mask) : maxBlock inLeft completeStock16 old = maxBlock inLeft LeftS4 old := by
  exact block_congr_tail _ _ _ _ _ Leftproj17 old
theorem Leftproj15 (old : List Mask) : maxBlock inLeft completeStock15 old = maxBlock inLeft LeftS4 old := by
  change max (maxBlock inLeft completeStock16 old) 0 = _
  rw [Nat.max_zero, Leftproj16]
theorem Leftproj14 (old : List Mask) : maxBlock inLeft completeStock14 old = maxBlock inLeft LeftS4 old := by
  change max (maxBlock inLeft completeStock15 old) 0 = _
  rw [Nat.max_zero, Leftproj15]
theorem Leftproj13 (old : List Mask) : maxBlock inLeft completeStock13 old = maxBlock inLeft LeftS4 old := by
  change max (maxBlock inLeft completeStock14 old) 0 = _
  rw [Nat.max_zero, Leftproj14]
theorem Leftproj12 (old : List Mask) : maxBlock inLeft completeStock12 old = maxBlock inLeft LeftS3 old := by
  exact block_congr_tail _ _ _ _ _ Leftproj13 old
theorem Leftproj11 (old : List Mask) : maxBlock inLeft completeStock11 old = maxBlock inLeft LeftS2 old := by
  exact block_congr_tail _ _ _ _ _ Leftproj12 old
theorem Leftproj10 (old : List Mask) : maxBlock inLeft completeStock10 old = maxBlock inLeft LeftS2 old := by
  change max (maxBlock inLeft completeStock11 old) 0 = _
  rw [Nat.max_zero, Leftproj11]
theorem Leftproj9 (old : List Mask) : maxBlock inLeft completeStock9 old = maxBlock inLeft LeftS2 old := by
  change max (maxBlock inLeft completeStock10 old) 0 = _
  rw [Nat.max_zero, Leftproj10]
theorem Leftproj8 (old : List Mask) : maxBlock inLeft completeStock8 old = maxBlock inLeft LeftS2 old := by
  change max (maxBlock inLeft completeStock9 old) 0 = _
  rw [Nat.max_zero, Leftproj9]
theorem Leftproj7 (old : List Mask) : maxBlock inLeft completeStock7 old = maxBlock inLeft LeftS1 old := by
  exact block_congr_tail _ _ _ _ _ Leftproj8 old
theorem Leftproj6 (old : List Mask) : maxBlock inLeft completeStock6 old = maxBlock inLeft LeftS0 old := by
  exact block_congr_tail _ _ _ _ _ Leftproj7 old
theorem Leftproj5 (old : List Mask) : maxBlock inLeft completeStock5 old = maxBlock inLeft LeftS0 old := by
  change max (maxBlock inLeft completeStock6 old) 0 = _
  rw [Nat.max_zero, Leftproj6]
theorem Leftproj4 (old : List Mask) : maxBlock inLeft completeStock4 old = maxBlock inLeft LeftS0 old := by
  change max (maxBlock inLeft completeStock5 old) 0 = _
  rw [Nat.max_zero, Leftproj5]
theorem Leftproj3 (old : List Mask) : maxBlock inLeft completeStock3 old = maxBlock inLeft LeftS0 old := by
  change max (maxBlock inLeft completeStock4 old) 0 = _
  rw [Nat.max_zero, Leftproj4]
theorem Leftproj2 (old : List Mask) : maxBlock inLeft completeStock2 old = maxBlock inLeft LeftS0 old := by
  change max (maxBlock inLeft completeStock3 old) 0 = _
  rw [Nat.max_zero, Leftproj3]
theorem Leftproj1 (old : List Mask) : maxBlock inLeft completeStock1 old = maxBlock inLeft LeftS0 old := by
  change max (maxBlock inLeft completeStock2 old) 0 = _
  rw [Nat.max_zero, Leftproj2]
theorem Leftproj0 (old : List Mask) : maxBlock inLeft completeStock0 old = maxBlock inLeft LeftS0 old := by
  change max (maxBlock inLeft completeStock1 old) 0 = _
  rw [Nat.max_zero, Leftproj1]
end ShanDenseSemantics.Pasch25U2W0Audit
