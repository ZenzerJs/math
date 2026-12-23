import ShanDenseSearch

namespace OpenMathLab.PaschV17RepAudit
open ShanDenseSearch

def right : List (List Mask) :=
  [[328,584,1096,2120,4168,8264], [392,648,1160,2184,4232,8328],
   [336,592,1104,2128,4176,8272], [400,656,1168,2192,4240,8336],
   [352,608,1120,2144,4192,8288], [416,672,1184,2208,4256,8352]]

def cross : List (List Mask) :=
  [[265,521,1033,2057,4105,8201], [273,529,1041,2065,4113,8209],
   [289,545,1057,2081,4129,8225], [266,522,1034,2058,4106,8202],
   [274,530,1042,2066,4114,8210], [290,546,1058,2082,4130,8226],
   [268,524,1036,2060,4108,8204], [276,532,1044,2068,4116,8212],
   [292,548,1060,2084,4132,8228]]

def searchCross : List (List Mask) → List Mask → Bool
  | [], _ => true
  | o::rest, old =>
    o.any (fun t => admissible 4 old t && searchCross rest (t::old))

def searchRight : List (List Mask) → Nat → List Mask → Bool
  | [], n, old => n == 0 && searchCross cross old
  | o::rest, n, old =>
    if n > rest.length+1 then false
    else searchRight rest n old ||
      ((n != 0) && o.any
        (fun t => admissible 4 old t && searchRight rest (n-1) (t::old)))

def seed : List Mask := [7,56,1792,6400,10752,13312]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 15000000 in
theorem rejects_first_rep_skip01 :
    searchRight (right.drop 2) 4 ([321,386,578,4225] ++ seed) = false := by
  decide +kernel

#print axioms rejects_first_rep_skip01
end OpenMathLab.PaschV17RepAudit
