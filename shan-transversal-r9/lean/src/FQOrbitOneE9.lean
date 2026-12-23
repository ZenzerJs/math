import FQOrbitOneE8

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQOrbitOne
open ShanRankNineArithmetic.B51Geometry.FourSix ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause
def e90 : Entry := ⟨[514,576,640,768],[514,544,640,768],g3⟩
private theorem k90 : e90.ok pool reps=true := by decide +kernel
def e91 : Entry := ⟨[516,520,528,544],[514,516,528,576],g6⟩
private theorem k91 : e91.ok pool reps=true := by decide +kernel
def e92 : Entry := ⟨[516,520,528,576],[514,516,528,576],g7⟩
private theorem k92 : e92.ok pool reps=true := by decide +kernel
def e93 : Entry := ⟨[516,520,528,640],[514,516,576,640],g6⟩
private theorem k93 : e93.ok pool reps=true := by decide +kernel
def e94 : Entry := ⟨[516,520,528,768],[514,516,576,640],g8⟩
private theorem k94 : e94.ok pool reps=true := by decide +kernel
def e95 : Entry := ⟨[516,520,544,576],[514,516,528,544],g6⟩
private theorem k95 : e95.ok pool reps=true := by decide +kernel
def e96 : Entry := ⟨[516,520,544,640],[514,516,528,640],g6⟩
private theorem k96 : e96.ok pool reps=true := by decide +kernel
def e97 : Entry := ⟨[516,520,544,768],[514,516,528,640],g8⟩
private theorem k97 : e97.ok pool reps=true := by decide +kernel
def e98 : Entry := ⟨[516,520,576,640],[514,516,528,640],g7⟩
private theorem k98 : e98.ok pool reps=true := by decide +kernel
def e99 : Entry := ⟨[516,520,576,768],[514,516,528,640],g11⟩
private theorem k99 : e99.ok pool reps=true := by decide +kernel
def t9 : List Entry := [e90,e91,e92,e93,e94,e95,e96,e97,e98,e99]
theorem A9 : ∀ e∈t9,(fun e:Entry=>e.act.ok canon pool 9) e=true := List.forall_mem_cons.mpr ⟨g3ok,List.forall_mem_cons.mpr ⟨g6ok,List.forall_mem_cons.mpr ⟨g7ok,List.forall_mem_cons.mpr ⟨g6ok,List.forall_mem_cons.mpr ⟨g8ok,List.forall_mem_cons.mpr ⟨g6ok,List.forall_mem_cons.mpr ⟨g6ok,List.forall_mem_cons.mpr ⟨g8ok,List.forall_mem_cons.mpr ⟨g7ok,List.forall_mem_cons.mpr ⟨g11ok,by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem K9 : ∀ e∈t9,(fun e:Entry=>e.ok pool reps) e=true := List.forall_mem_cons.mpr ⟨k90,List.forall_mem_cons.mpr ⟨k91,List.forall_mem_cons.mpr ⟨k92,List.forall_mem_cons.mpr ⟨k93,List.forall_mem_cons.mpr ⟨k94,List.forall_mem_cons.mpr ⟨k95,List.forall_mem_cons.mpr ⟨k96,List.forall_mem_cons.mpr ⟨k97,List.forall_mem_cons.mpr ⟨k98,List.forall_mem_cons.mpr ⟨k99,by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end FQOrbitOne
