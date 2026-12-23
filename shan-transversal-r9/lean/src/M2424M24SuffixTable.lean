import M2424SharedActiveCover
namespace ShanDenseSemantics.FanoMinus.M2424M24
open ShanDenseSearch M2424Census
def b0 : List Mask := [769, 1153, 2178, 3080]
def b1 : List Mask := [772, 1153, 2178, 3076]
def b2 : List Mask := [772, 1153, 2178, 3080]
def b3 : List Mask := [776, 1153, 2178, 3076]
def b4 : List Mask := [776, 1153, 2178, 3080]
def b5 : List Mask := [769, 1153, 2184, 3088]
def b6 : List Mask := [770, 1153, 2184, 3074]
def b7 : List Mask := [770, 1153, 2184, 3088]
def b8 : List Mask := [641, 770, 2178, 3080]
def b9 : List Mask := [641, 772, 2178, 3076]
def b10 : List Mask := [641, 772, 2178, 3080]
def b11 : List Mask := [641, 776, 2178, 3080]
def b12 : List Mask := [641, 770, 2184, 3074]
def b13 : List Mask := [641, 770, 2184, 3088]
def b14 : List Mask := [641, 776, 2184, 3073]
def b15 : List Mask := [641, 776, 2184, 3074]
def b16 : List Mask := [641, 784, 2184, 3074]
def b17 : List Mask := [641, 1154, 2180, 3073]
def b18 : List Mask := [641, 1154, 2180, 3080]
def b19 : List Mask := [641, 770, 1154, 2180]
def b20 : List Mask := [641, 776, 1154, 2180]
def b21 : List Mask := [641, 1154, 2184, 3073]
def b22 : List Mask := [641, 1154, 2184, 3076]
def b23 : List Mask := [641, 1154, 2184, 3088]
def b24 : List Mask := [641, 770, 1154, 2184]
def b25 : List Mask := [641, 772, 1154, 2184]
def b26 : List Mask := [641, 776, 1154, 2184]
def b27 : List Mask := [641, 784, 1154, 2184]
def b28 : List Mask := [641, 1160, 2192, 3073]
def b29 : List Mask := [641, 1160, 2192, 3074]
def b30 : List Mask := [641, 1160, 2192, 3104]
def b31 : List Mask := [641, 770, 1160, 2192]
def b32 : List Mask := [641, 776, 1160, 2192]
def b33 : List Mask := [641, 800, 1160, 2192]
def b34 : List Mask := [385, 642, 1156, 2184]
def b35 : List Mask := [385, 642, 1160, 2192]
def b36 : List Mask := [385, 648, 1154, 2192]
theorem literals_pin : activeLiteral = [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,b32,b33,b34,b35,b36] := rfl
def suffixEval (B : List Mask) : Bool :=
  let old := seed 5 2 ++ B
  let A := (slotFamily old ALabels FLabels).filter (fun q => !q.1)
  turboRun 5 old A 0 13

theorem checked_abort {B : List Mask} {d : Nat}
    (empty : prefixOrbitFront 5 24 2 4 [B] 0 d = []) : suffixEval B = false := by
  have neg : prefixOrbitEval 5 24 2 4 [B] = false := by
    apply prefixOrbitEval_false_of_fronts (fun _ => d)
    intro i hi
    have hs : i < 1 := by simpa using hi
    have hz : i = 0 := by omega
    subst i
    rw [empty]
    rfl
  simpa only [prefixOrbitEval,List.any_cons,List.any_nil,Bool.or_false,suffixEval] using neg
end ShanDenseSemantics.FanoMinus.M2424M24
