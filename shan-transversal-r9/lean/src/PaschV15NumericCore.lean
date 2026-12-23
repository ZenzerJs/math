import PaschV16QuotaCore

namespace ShanDenseSemantics.Pasch25U2W0Audit.Next.V15
open ShanDenseSearch
open V16

def numericFSlots : List (List Mask) :=
  [[8449,8450,8452,8456,8464,8480],[4609,4610,4612,4616,4624,4640],
   [3073,3074,3076,3080,3088,3104]]

def liveCount (L : List (List Mask)) (old : List Mask) : Nat :=
  (L.filter (fun o => o.any (admissible 4 old))).length

def v15Possible (rights : List (List Mask)) (old : List Mask) : Bool :=
  quotaSearch (fun afterF =>
    quotaSearch (fun afterR => decide (7 ≤ liveCount OpenMathLab.PaschV17RepAudit.cross afterR))
      rights 4 afterF) numericFSlots 3 old

end ShanDenseSemantics.Pasch25U2W0Audit.Next.V15
