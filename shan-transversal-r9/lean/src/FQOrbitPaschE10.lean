import FQOrbitPaschE9

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQOrbitPasch
open ShanRankNineArithmetic.B51Geometry.FourSix ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause
def e100 : Entry := ⟨[516,520,640,768],[513,544,576,640],g54⟩
private theorem k100 : e100.ok pool reps=true := by decide +kernel
def e101 : Entry := ⟨[516,528,544,576],[513,514,516,576],g14⟩
private theorem k101 : e101.ok pool reps=true := by decide +kernel
def e102 : Entry := ⟨[516,528,544,640],[513,514,516,576],g55⟩
private theorem k102 : e102.ok pool reps=true := by decide +kernel
def e103 : Entry := ⟨[516,528,544,768],[513,514,516,576],g56⟩
private theorem k103 : e103.ok pool reps=true := by decide +kernel
def e104 : Entry := ⟨[516,528,576,640],[513,514,576,640],g14⟩
private theorem k104 : e104.ok pool reps=true := by decide +kernel
def e105 : Entry := ⟨[516,528,576,768],[513,514,576,640],g56⟩
private theorem k105 : e105.ok pool reps=true := by decide +kernel
def e106 : Entry := ⟨[516,528,640,768],[513,514,576,640],g57⟩
private theorem k106 : e106.ok pool reps=true := by decide +kernel
def e107 : Entry := ⟨[516,544,576,640],[513,514,576,640],g33⟩
private theorem k107 : e107.ok pool reps=true := by decide +kernel
def e108 : Entry := ⟨[516,544,576,768],[513,514,576,640],g58⟩
private theorem k108 : e108.ok pool reps=true := by decide +kernel
def e109 : Entry := ⟨[516,544,640,768],[513,514,576,640],g59⟩
private theorem k109 : e109.ok pool reps=true := by decide +kernel
def t10 : List Entry := [e100,e101,e102,e103,e104,e105,e106,e107,e108,e109]
theorem A10 : ∀ e∈t10,(fun e:Entry=>e.act.ok canon pool 9) e=true := List.forall_mem_cons.mpr ⟨g54ok,List.forall_mem_cons.mpr ⟨g14ok,List.forall_mem_cons.mpr ⟨g55ok,List.forall_mem_cons.mpr ⟨g56ok,List.forall_mem_cons.mpr ⟨g14ok,List.forall_mem_cons.mpr ⟨g56ok,List.forall_mem_cons.mpr ⟨g57ok,List.forall_mem_cons.mpr ⟨g33ok,List.forall_mem_cons.mpr ⟨g58ok,List.forall_mem_cons.mpr ⟨g59ok,by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem K10 : ∀ e∈t10,(fun e:Entry=>e.ok pool reps) e=true := List.forall_mem_cons.mpr ⟨k100,List.forall_mem_cons.mpr ⟨k101,List.forall_mem_cons.mpr ⟨k102,List.forall_mem_cons.mpr ⟨k103,List.forall_mem_cons.mpr ⟨k104,List.forall_mem_cons.mpr ⟨k105,List.forall_mem_cons.mpr ⟨k106,List.forall_mem_cons.mpr ⟨k107,List.forall_mem_cons.mpr ⟨k108,List.forall_mem_cons.mpr ⟨k109,by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end FQOrbitPasch
