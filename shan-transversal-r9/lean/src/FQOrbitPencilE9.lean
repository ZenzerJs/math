import FQOrbitPencilE8

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQOrbitPencil
open ShanRankNineArithmetic.B51Geometry.FourSix ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause
def e90 : Entry := ⟨[514,576,640,768],[514,516,520,544],g49⟩
private theorem k90 : e90.ok pool reps=true := by decide +kernel
def e91 : Entry := ⟨[516,520,528,544],[514,516,520,544],g16⟩
private theorem k91 : e91.ok pool reps=true := by decide +kernel
def e92 : Entry := ⟨[516,520,528,576],[514,516,520,544],g50⟩
private theorem k92 : e92.ok pool reps=true := by decide +kernel
def e93 : Entry := ⟨[516,520,528,640],[514,516,520,544],g51⟩
private theorem k93 : e93.ok pool reps=true := by decide +kernel
def e94 : Entry := ⟨[516,520,528,768],[514,516,520,544],g52⟩
private theorem k94 : e94.ok pool reps=true := by decide +kernel
def e95 : Entry := ⟨[516,520,544,576],[514,516,520,544],g24⟩
private theorem k95 : e95.ok pool reps=true := by decide +kernel
def e96 : Entry := ⟨[516,520,544,640],[514,520,544,640],g18⟩
private theorem k96 : e96.ok pool reps=true := by decide +kernel
def e97 : Entry := ⟨[516,520,544,768],[514,520,544,640],g19⟩
private theorem k97 : e97.ok pool reps=true := by decide +kernel
def e98 : Entry := ⟨[516,520,576,640],[514,520,544,640],g17⟩
private theorem k98 : e98.ok pool reps=true := by decide +kernel
def e99 : Entry := ⟨[516,520,576,768],[514,520,544,640],g28⟩
private theorem k99 : e99.ok pool reps=true := by decide +kernel
def t9 : List Entry := [e90,e91,e92,e93,e94,e95,e96,e97,e98,e99]
theorem A9 : ∀ e∈t9,(fun e:Entry=>e.act.ok canon pool 9) e=true := List.forall_mem_cons.mpr ⟨g49ok,List.forall_mem_cons.mpr ⟨g16ok,List.forall_mem_cons.mpr ⟨g50ok,List.forall_mem_cons.mpr ⟨g51ok,List.forall_mem_cons.mpr ⟨g52ok,List.forall_mem_cons.mpr ⟨g24ok,List.forall_mem_cons.mpr ⟨g18ok,List.forall_mem_cons.mpr ⟨g19ok,List.forall_mem_cons.mpr ⟨g17ok,List.forall_mem_cons.mpr ⟨g28ok,by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem K9 : ∀ e∈t9,(fun e:Entry=>e.ok pool reps) e=true := List.forall_mem_cons.mpr ⟨k90,List.forall_mem_cons.mpr ⟨k91,List.forall_mem_cons.mpr ⟨k92,List.forall_mem_cons.mpr ⟨k93,List.forall_mem_cons.mpr ⟨k94,List.forall_mem_cons.mpr ⟨k95,List.forall_mem_cons.mpr ⟨k96,List.forall_mem_cons.mpr ⟨k97,List.forall_mem_cons.mpr ⟨k98,List.forall_mem_cons.mpr ⟨k99,by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end FQOrbitPencil
