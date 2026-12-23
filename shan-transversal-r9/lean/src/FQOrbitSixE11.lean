import FQOrbitSixE10

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQOrbitSix
open ShanRankNineArithmetic.B51Geometry.FourSix ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause
def e110 : Entry := ⟨[516,576,640,768],[513,528,640,768],g25⟩
private theorem k110 : e110.ok pool reps=true := by decide +kernel
def e111 : Entry := ⟨[520,528,544,576],[513,528,544,576],g21⟩
private theorem k111 : e111.ok pool reps=true := by decide +kernel
def e112 : Entry := ⟨[520,528,544,640],[513,528,544,640],g28⟩
private theorem k112 : e112.ok pool reps=true := by decide +kernel
def e113 : Entry := ⟨[520,528,544,768],[513,528,544,640],g29⟩
private theorem k113 : e113.ok pool reps=true := by decide +kernel
def e114 : Entry := ⟨[520,528,576,640],[513,528,544,640],g30⟩
private theorem k114 : e114.ok pool reps=true := by decide +kernel
def e115 : Entry := ⟨[520,528,576,768],[513,528,544,640],g24⟩
private theorem k115 : e115.ok pool reps=true := by decide +kernel
def e116 : Entry := ⟨[520,528,640,768],[513,528,640,768],g24⟩
private theorem k116 : e116.ok pool reps=true := by decide +kernel
def e117 : Entry := ⟨[520,544,576,640],[513,528,544,640],g31⟩
private theorem k117 : e117.ok pool reps=true := by decide +kernel
def e118 : Entry := ⟨[520,544,576,768],[513,528,544,640],g21⟩
private theorem k118 : e118.ok pool reps=true := by decide +kernel
def e119 : Entry := ⟨[520,544,640,768],[513,528,640,768],g21⟩
private theorem k119 : e119.ok pool reps=true := by decide +kernel
def t11 : List Entry := [e110,e111,e112,e113,e114,e115,e116,e117,e118,e119]
theorem A11 : ∀ e∈t11,(fun e:Entry=>e.act.ok canon pool 9) e=true := List.forall_mem_cons.mpr ⟨g25ok,List.forall_mem_cons.mpr ⟨g21ok,List.forall_mem_cons.mpr ⟨g28ok,List.forall_mem_cons.mpr ⟨g29ok,List.forall_mem_cons.mpr ⟨g30ok,List.forall_mem_cons.mpr ⟨g24ok,List.forall_mem_cons.mpr ⟨g24ok,List.forall_mem_cons.mpr ⟨g31ok,List.forall_mem_cons.mpr ⟨g21ok,List.forall_mem_cons.mpr ⟨g21ok,by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem K11 : ∀ e∈t11,(fun e:Entry=>e.ok pool reps) e=true := List.forall_mem_cons.mpr ⟨k110,List.forall_mem_cons.mpr ⟨k111,List.forall_mem_cons.mpr ⟨k112,List.forall_mem_cons.mpr ⟨k113,List.forall_mem_cons.mpr ⟨k114,List.forall_mem_cons.mpr ⟨k115,List.forall_mem_cons.mpr ⟨k116,List.forall_mem_cons.mpr ⟨k117,List.forall_mem_cons.mpr ⟨k118,List.forall_mem_cons.mpr ⟨k119,by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end FQOrbitSix
