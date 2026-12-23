import PaschV15NumericCore

namespace ShanDenseSemantics.Pasch25U2W0Audit.Next.V15
open ShanDenseSearch V16

theorem quota_tooMany (after : List Mask → Bool) (ds : List (List Mask)) (n : Nat)
    (old : List Mask) (h : ds.length < n) : quotaSearch after ds n old = false := by
  cases ds with
  | nil =>
    have hn : n ≠ 0 := by simp at h; omega
    simp [quotaSearch, hn]
  | cons o rest =>
    have hh : n > rest.length + 1 := by simpa only [List.length_cons] using h
    simp [quotaSearch, hh]

theorem quota_all_cons (after : List Mask → Bool) (o : List Mask) (rest : List (List Mask))
    (old : List Mask) :
    quotaSearch after (o :: rest) (rest.length + 1) old =
      o.any (fun t => admissible 4 old t && quotaSearch after rest rest.length (t :: old)) := by
  have hs := quota_tooMany after rest (rest.length + 1) old (by omega)
  simp [quotaSearch, hs]

def v15AfterF (rights : List (List Mask)) (afterF : List Mask) : Bool :=
  quotaSearch (fun afterR => decide (7 ≤ liveCount OpenMathLab.PaschV17RepAudit.cross afterR))
    rights 4 afterF

def v15FirstFBranch (rights : List (List Mask)) (old : List Mask) (t : Mask) : Bool :=
  admissible 4 old t && quotaSearch (v15AfterF rights) (numericFSlots.drop 1) 2 (t :: old)

theorem v15Possible_firstF (rights : List (List Mask)) (old : List Mask) :
    v15Possible rights old =
      ([8449,8450,8452,8456,8464,8480] : List Mask).any (v15FirstFBranch rights old) := by
  change quotaSearch (v15AfterF rights)
    ([8449,8450,8452,8456,8464,8480] :: numericFSlots.drop 1)
    ((numericFSlots.drop 1).length + 1) old = _
  rw [quota_all_cons]
  rfl

theorem v15_join_firstF (rights : List (List Mask)) (old : List Mask)
    (h0 : v15FirstFBranch rights old 8449 = false)
    (h1 : v15FirstFBranch rights old 8450 = false)
    (h2 : v15FirstFBranch rights old 8452 = false)
    (h3 : v15FirstFBranch rights old 8456 = false)
    (h4 : v15FirstFBranch rights old 8464 = false)
    (h5 : v15FirstFBranch rights old 8480 = false) :
    v15Possible rights old = false := by
  rw [v15Possible_firstF]
  simp only [List.any_cons, h0, h1, h2, h3, h4, h5, List.any_nil, Bool.false_or]

#print axioms v15_join_firstF
end ShanDenseSemantics.Pasch25U2W0Audit.Next.V15
