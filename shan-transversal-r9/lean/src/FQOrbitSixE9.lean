import FQOrbitSixE8

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQOrbitSix
open ShanRankNineArithmetic.B51Geometry.FourSix ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause
def e90 : Entry := ⟨[514,576,640,768],[513,528,640,768],g2⟩
private theorem k90 : e90.ok pool reps=true := by decide +kernel
def e91 : Entry := ⟨[516,520,528,544],[513,514,528,544],g8⟩
private theorem k91 : e91.ok pool reps=true := by decide +kernel
def e92 : Entry := ⟨[516,520,528,576],[513,514,528,544],g15⟩
private theorem k92 : e92.ok pool reps=true := by decide +kernel
def e93 : Entry := ⟨[516,520,528,640],[513,514,528,640],g8⟩
private theorem k93 : e93.ok pool reps=true := by decide +kernel
def e94 : Entry := ⟨[516,520,528,768],[513,514,528,640],g23⟩
private theorem k94 : e94.ok pool reps=true := by decide +kernel
def e95 : Entry := ⟨[516,520,544,576],[513,514,544,576],g8⟩
private theorem k95 : e95.ok pool reps=true := by decide +kernel
def e96 : Entry := ⟨[516,520,544,640],[513,514,544,640],g8⟩
private theorem k96 : e96.ok pool reps=true := by decide +kernel
def e97 : Entry := ⟨[516,520,544,768],[513,514,544,640],g23⟩
private theorem k97 : e97.ok pool reps=true := by decide +kernel
def e98 : Entry := ⟨[516,520,576,640],[513,514,544,640],g15⟩
private theorem k98 : e98.ok pool reps=true := by decide +kernel
def e99 : Entry := ⟨[516,520,576,768],[513,514,544,640],g24⟩
private theorem k99 : e99.ok pool reps=true := by decide +kernel
def t9 : List Entry := [e90,e91,e92,e93,e94,e95,e96,e97,e98,e99]
theorem A9 : ∀ e∈t9,(fun e:Entry=>e.act.ok canon pool 9) e=true := List.forall_mem_cons.mpr ⟨g2ok,List.forall_mem_cons.mpr ⟨g8ok,List.forall_mem_cons.mpr ⟨g15ok,List.forall_mem_cons.mpr ⟨g8ok,List.forall_mem_cons.mpr ⟨g23ok,List.forall_mem_cons.mpr ⟨g8ok,List.forall_mem_cons.mpr ⟨g8ok,List.forall_mem_cons.mpr ⟨g23ok,List.forall_mem_cons.mpr ⟨g15ok,List.forall_mem_cons.mpr ⟨g24ok,by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem K9 : ∀ e∈t9,(fun e:Entry=>e.ok pool reps) e=true := List.forall_mem_cons.mpr ⟨k90,List.forall_mem_cons.mpr ⟨k91,List.forall_mem_cons.mpr ⟨k92,List.forall_mem_cons.mpr ⟨k93,List.forall_mem_cons.mpr ⟨k94,List.forall_mem_cons.mpr ⟨k95,List.forall_mem_cons.mpr ⟨k96,List.forall_mem_cons.mpr ⟨k97,List.forall_mem_cons.mpr ⟨k98,List.forall_mem_cons.mpr ⟨k99,by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end FQOrbitSix
