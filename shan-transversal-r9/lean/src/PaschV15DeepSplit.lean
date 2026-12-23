import PaschV15FSplit
namespace ShanDenseSemantics.Pasch25U2W0Audit.Next.V15
open ShanDenseSearch V16

def v15SecondFBranch (rights : List (List Mask)) (old : List Mask) (t u : Mask) : Bool :=
  admissible 4 (t :: old) u && quotaSearch (v15AfterF rights) (numericFSlots.drop 2) 1 (u :: t :: old)

def v15ThirdFBranch (rights : List (List Mask)) (old : List Mask) (t u z : Mask) : Bool :=
  admissible 4 (u :: t :: old) z && v15AfterF rights (z :: u :: t :: old)

theorem v15_join_second (rights : List (List Mask)) (old : List Mask) (t : Mask)
    (h0 : v15SecondFBranch rights old t 4609 = false)
    (h1 : v15SecondFBranch rights old t 4610 = false)
    (h2 : v15SecondFBranch rights old t 4612 = false)
    (h3 : v15SecondFBranch rights old t 4616 = false)
    (h4 : v15SecondFBranch rights old t 4624 = false)
    (h5 : v15SecondFBranch rights old t 4640 = false) :
    v15FirstFBranch rights old t = false := by
  unfold v15FirstFBranch
  change (admissible 4 old t && quotaSearch (v15AfterF rights)
    ([4609,4610,4612,4616,4624,4640] :: numericFSlots.drop 2)
    ((numericFSlots.drop 2).length+1) (t :: old)) = false
  rw [quota_all_cons]
  change (admissible 4 old t &&
    ([4609,4610,4612,4616,4624,4640] : List Mask).any (v15SecondFBranch rights old t)) = false
  simp only [List.any_cons,List.any_nil,h0,h1,h2,h3,h4,h5,Bool.false_or,Bool.and_false]

theorem v15_join_third (rights : List (List Mask)) (old : List Mask) (t u : Mask)
    (h0 : v15ThirdFBranch rights old t u 3073 = false)
    (h1 : v15ThirdFBranch rights old t u 3074 = false)
    (h2 : v15ThirdFBranch rights old t u 3076 = false)
    (h3 : v15ThirdFBranch rights old t u 3080 = false)
    (h4 : v15ThirdFBranch rights old t u 3088 = false)
    (h5 : v15ThirdFBranch rights old t u 3104 = false) :
    v15SecondFBranch rights old t u = false := by
  unfold v15SecondFBranch
  change (admissible 4 (t :: old) u && quotaSearch (v15AfterF rights)
    [[3073,3074,3076,3080,3088,3104]] (([] : List (List Mask)).length+1) (u :: t :: old)) = false
  rw [quota_all_cons]
  change (admissible 4 (t :: old) u &&
    ([3073,3074,3076,3080,3088,3104] : List Mask).any (v15ThirdFBranch rights old t u)) = false
  simp only [List.any_cons,List.any_nil,h0,h1,h2,h3,h4,h5,Bool.false_or,Bool.and_false]

#print axioms v15_join_second
#print axioms v15_join_third
end ShanDenseSemantics.Pasch25U2W0Audit.Next.V15
