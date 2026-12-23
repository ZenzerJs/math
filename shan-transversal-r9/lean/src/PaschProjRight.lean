import PaschStock

namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
def RightS6 : List Slot := []
def RightS5 : List Slot := (false, [416,672,1184,2208,4256,8352]) :: RightS6
def RightS4 : List Slot := (false, [352,608,1120,2144,4192,8288]) :: RightS5
def RightS3 : List Slot := (false, [400,656,1168,2192,4240,8336]) :: RightS4
def RightS2 : List Slot := (false, [336,592,1104,2128,4176,8272]) :: RightS3
def RightS1 : List Slot := (false, [392,648,1160,2184,4232,8328]) :: RightS2
def RightS0 : List Slot := (false, [328,584,1096,2120,4168,8264]) :: RightS1
theorem Rightproj25 (old : List Mask) : maxBlock inRight completeStock25 old = maxBlock inRight RightS6 old := by
  rfl
theorem Rightproj24 (old : List Mask) : maxBlock inRight completeStock24 old = maxBlock inRight RightS6 old := by
  change max (maxBlock inRight completeStock25 old) 0 = _
  rw [Nat.max_zero, Rightproj25]
theorem Rightproj23 (old : List Mask) : maxBlock inRight completeStock23 old = maxBlock inRight RightS5 old := by
  exact block_congr_tail _ _ _ _ _ Rightproj24 old
theorem Rightproj22 (old : List Mask) : maxBlock inRight completeStock22 old = maxBlock inRight RightS4 old := by
  exact block_congr_tail _ _ _ _ _ Rightproj23 old
theorem Rightproj21 (old : List Mask) : maxBlock inRight completeStock21 old = maxBlock inRight RightS3 old := by
  exact block_congr_tail _ _ _ _ _ Rightproj22 old
theorem Rightproj20 (old : List Mask) : maxBlock inRight completeStock20 old = maxBlock inRight RightS2 old := by
  exact block_congr_tail _ _ _ _ _ Rightproj21 old
theorem Rightproj19 (old : List Mask) : maxBlock inRight completeStock19 old = maxBlock inRight RightS1 old := by
  exact block_congr_tail _ _ _ _ _ Rightproj20 old
theorem Rightproj18 (old : List Mask) : maxBlock inRight completeStock18 old = maxBlock inRight RightS0 old := by
  exact block_congr_tail _ _ _ _ _ Rightproj19 old
theorem Rightproj17 (old : List Mask) : maxBlock inRight completeStock17 old = maxBlock inRight RightS0 old := by
  change max (maxBlock inRight completeStock18 old) 0 = _
  rw [Nat.max_zero, Rightproj18]
theorem Rightproj16 (old : List Mask) : maxBlock inRight completeStock16 old = maxBlock inRight RightS0 old := by
  change max (maxBlock inRight completeStock17 old) 0 = _
  rw [Nat.max_zero, Rightproj17]
theorem Rightproj15 (old : List Mask) : maxBlock inRight completeStock15 old = maxBlock inRight RightS0 old := by
  change max (maxBlock inRight completeStock16 old) 0 = _
  rw [Nat.max_zero, Rightproj16]
theorem Rightproj14 (old : List Mask) : maxBlock inRight completeStock14 old = maxBlock inRight RightS0 old := by
  change max (maxBlock inRight completeStock15 old) 0 = _
  rw [Nat.max_zero, Rightproj15]
theorem Rightproj13 (old : List Mask) : maxBlock inRight completeStock13 old = maxBlock inRight RightS0 old := by
  change max (maxBlock inRight completeStock14 old) 0 = _
  rw [Nat.max_zero, Rightproj14]
theorem Rightproj12 (old : List Mask) : maxBlock inRight completeStock12 old = maxBlock inRight RightS0 old := by
  change max (maxBlock inRight completeStock13 old) 0 = _
  rw [Nat.max_zero, Rightproj13]
theorem Rightproj11 (old : List Mask) : maxBlock inRight completeStock11 old = maxBlock inRight RightS0 old := by
  change max (maxBlock inRight completeStock12 old) 0 = _
  rw [Nat.max_zero, Rightproj12]
theorem Rightproj10 (old : List Mask) : maxBlock inRight completeStock10 old = maxBlock inRight RightS0 old := by
  change max (maxBlock inRight completeStock11 old) 0 = _
  rw [Nat.max_zero, Rightproj11]
theorem Rightproj9 (old : List Mask) : maxBlock inRight completeStock9 old = maxBlock inRight RightS0 old := by
  change max (maxBlock inRight completeStock10 old) 0 = _
  rw [Nat.max_zero, Rightproj10]
theorem Rightproj8 (old : List Mask) : maxBlock inRight completeStock8 old = maxBlock inRight RightS0 old := by
  change max (maxBlock inRight completeStock9 old) 0 = _
  rw [Nat.max_zero, Rightproj9]
theorem Rightproj7 (old : List Mask) : maxBlock inRight completeStock7 old = maxBlock inRight RightS0 old := by
  change max (maxBlock inRight completeStock8 old) 0 = _
  rw [Nat.max_zero, Rightproj8]
theorem Rightproj6 (old : List Mask) : maxBlock inRight completeStock6 old = maxBlock inRight RightS0 old := by
  change max (maxBlock inRight completeStock7 old) 0 = _
  rw [Nat.max_zero, Rightproj7]
theorem Rightproj5 (old : List Mask) : maxBlock inRight completeStock5 old = maxBlock inRight RightS0 old := by
  change max (maxBlock inRight completeStock6 old) 0 = _
  rw [Nat.max_zero, Rightproj6]
theorem Rightproj4 (old : List Mask) : maxBlock inRight completeStock4 old = maxBlock inRight RightS0 old := by
  change max (maxBlock inRight completeStock5 old) 0 = _
  rw [Nat.max_zero, Rightproj5]
theorem Rightproj3 (old : List Mask) : maxBlock inRight completeStock3 old = maxBlock inRight RightS0 old := by
  change max (maxBlock inRight completeStock4 old) 0 = _
  rw [Nat.max_zero, Rightproj4]
theorem Rightproj2 (old : List Mask) : maxBlock inRight completeStock2 old = maxBlock inRight RightS0 old := by
  change max (maxBlock inRight completeStock3 old) 0 = _
  rw [Nat.max_zero, Rightproj3]
theorem Rightproj1 (old : List Mask) : maxBlock inRight completeStock1 old = maxBlock inRight RightS0 old := by
  change max (maxBlock inRight completeStock2 old) 0 = _
  rw [Nat.max_zero, Rightproj2]
theorem Rightproj0 (old : List Mask) : maxBlock inRight completeStock0 old = maxBlock inRight RightS0 old := by
  change max (maxBlock inRight completeStock1 old) 0 = _
  rw [Nat.max_zero, Rightproj1]
end ShanDenseSemantics.Pasch25U2W0Audit
