import FQOrbitPaschE8

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQOrbitPasch
open ShanRankNineArithmetic.B51Geometry.FourSix ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause
def e90 : Entry := ⟨[514,576,640,768],[513,576,640,768],g7⟩
private theorem k90 : e90.ok pool reps=true := by decide +kernel
def e91 : Entry := ⟨[516,520,528,544],[513,514,516,520],g47⟩
private theorem k91 : e91.ok pool reps=true := by decide +kernel
def e92 : Entry := ⟨[516,520,528,576],[513,514,528,576],g48⟩
private theorem k92 : e92.ok pool reps=true := by decide +kernel
def e93 : Entry := ⟨[516,520,528,640],[513,514,528,576],g49⟩
private theorem k93 : e93.ok pool reps=true := by decide +kernel
def e94 : Entry := ⟨[516,520,528,768],[513,514,528,576],g50⟩
private theorem k94 : e94.ok pool reps=true := by decide +kernel
def e95 : Entry := ⟨[516,520,544,576],[513,514,528,576],g51⟩
private theorem k95 : e95.ok pool reps=true := by decide +kernel
def e96 : Entry := ⟨[516,520,544,640],[513,514,528,576],g52⟩
private theorem k96 : e96.ok pool reps=true := by decide +kernel
def e97 : Entry := ⟨[516,520,544,768],[513,514,528,576],g53⟩
private theorem k97 : e97.ok pool reps=true := by decide +kernel
def e98 : Entry := ⟨[516,520,576,640],[513,544,576,640],g15⟩
private theorem k98 : e98.ok pool reps=true := by decide +kernel
def e99 : Entry := ⟨[516,520,576,768],[513,544,576,640],g17⟩
private theorem k99 : e99.ok pool reps=true := by decide +kernel
def t9 : List Entry := [e90,e91,e92,e93,e94,e95,e96,e97,e98,e99]
theorem A9 : ∀ e∈t9,(fun e:Entry=>e.act.ok canon pool 9) e=true := List.forall_mem_cons.mpr ⟨g7ok,List.forall_mem_cons.mpr ⟨g47ok,List.forall_mem_cons.mpr ⟨g48ok,List.forall_mem_cons.mpr ⟨g49ok,List.forall_mem_cons.mpr ⟨g50ok,List.forall_mem_cons.mpr ⟨g51ok,List.forall_mem_cons.mpr ⟨g52ok,List.forall_mem_cons.mpr ⟨g53ok,List.forall_mem_cons.mpr ⟨g15ok,List.forall_mem_cons.mpr ⟨g17ok,by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem K9 : ∀ e∈t9,(fun e:Entry=>e.ok pool reps) e=true := List.forall_mem_cons.mpr ⟨k90,List.forall_mem_cons.mpr ⟨k91,List.forall_mem_cons.mpr ⟨k92,List.forall_mem_cons.mpr ⟨k93,List.forall_mem_cons.mpr ⟨k94,List.forall_mem_cons.mpr ⟨k95,List.forall_mem_cons.mpr ⟨k96,List.forall_mem_cons.mpr ⟨k97,List.forall_mem_cons.mpr ⟨k98,List.forall_mem_cons.mpr ⟨k99,by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end FQOrbitPasch
