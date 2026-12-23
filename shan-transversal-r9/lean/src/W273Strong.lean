import W273Hits
import W273Leaf000
import W273Leaf004
import W273Leaf008
import W273Leaf012
import W273Leaf016
import W273Leaf020
import W273Leaf024
import W273Leaf028
import W273Leaf032
import W273Leaf036
import W273Leaf040
import W273Leaf044
import W273Leaf048
import W273Leaf052
import W273Leaf056
import W273Leaf060
import W273Leaf064
import W273Leaf068
import W273Leaf072
import W273Leaf076
import W273Leaf080
import W273Leaf084
import W273Leaf088
import W273Leaf092
import W273Leaf096
import W273Leaf100
import W273Leaf104
import W273Leaf108
namespace ShanDenseSemantics.PaschW273Cert15
open ShanDenseSearch PaschDegreeCut PaschSplitCut
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem node_1 {m v : Nat} {H E : List Mask} (h : BBPhysical m 3 2 v H [73] E)
    (he : (E.filter (hasTwoOn paschF)).Perm [3073,4616]) (hs : (641::o) ⊆ H) : v ≤ 14 := by
  have ho : o ⊆ (641::o : List Mask) := by
    intro t ht
    exact (List.mem_cons_of_mem _ ht)
  obtain ⟨t,ht,hm⟩ := labelHit h he (by decide +kernel) hs ho (⟨1,by decide⟩ : Label) hits_1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cap_24 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_25 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_26 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_27 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_28 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_29 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_30 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_31 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_32 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_33 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_34 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_35 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_36 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_37 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_38 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_39 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_40 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_41 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_42 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_43 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_44 h (List.cons_subset.mpr ⟨hm,hs⟩)

theorem node_2 {m v : Nat} {H E : List Mask} (h : BBPhysical m 3 2 v H [73] E)
    (he : (E.filter (hasTwoOn paschF)).Perm [3073,4616]) (hs : (2184::o) ⊆ H) : v ≤ 14 := by
  have ho : o ⊆ (2184::o : List Mask) := by
    intro t ht
    exact (List.mem_cons_of_mem _ ht)
  obtain ⟨t,ht,hm⟩ := labelHit h he (by decide +kernel) hs ho (⟨0,by decide⟩ : Label) hits_2
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cap_45 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_46 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_47 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_48 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_49 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_50 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_51 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_52 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_53 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_54 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_55 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_56 h (List.cons_subset.mpr ⟨hm,hs⟩)

theorem node_3 {m v : Nat} {H E : List Mask} (h : BBPhysical m 3 2 v H [73] E)
    (he : (E.filter (hasTwoOn paschF)).Perm [3073,4616]) (hs : (1160::o) ⊆ H) : v ≤ 14 := by
  have ho : o ⊆ (1160::o : List Mask) := by
    intro t ht
    exact (List.mem_cons_of_mem _ ht)
  obtain ⟨t,ht,hm⟩ := labelHit h he (by decide +kernel) hs ho (⟨0,by decide⟩ : Label) hits_3
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cap_57 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_58 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_59 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_60 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_61 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_62 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_63 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_64 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_65 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_66 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_67 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_68 h (List.cons_subset.mpr ⟨hm,hs⟩)

theorem node_4 {m v : Nat} {H E : List Mask} (h : BBPhysical m 3 2 v H [73] E)
    (he : (E.filter (hasTwoOn paschF)).Perm [3073,4616]) (hs : (4225::o) ⊆ H) : v ≤ 14 := by
  have ho : o ⊆ (4225::o : List Mask) := by
    intro t ht
    exact (List.mem_cons_of_mem _ ht)
  obtain ⟨t,ht,hm⟩ := labelHit h he (by decide +kernel) hs ho (⟨1,by decide⟩ : Label) hits_4
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cap_69 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_70 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_71 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_72 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_73 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_74 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_75 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_76 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_77 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_78 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_79 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_80 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_81 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_82 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_83 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_84 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_85 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_86 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_87 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_88 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_89 h (List.cons_subset.mpr ⟨hm,hs⟩)

theorem node_5 {m v : Nat} {H E : List Mask} (h : BBPhysical m 3 2 v H [73] E)
    (he : (E.filter (hasTwoOn paschF)).Perm [3073,4616]) (hs : (8321::o) ⊆ H) : v ≤ 14 := by
  have ho : o ⊆ (8321::o : List Mask) := by
    intro t ht
    exact (List.mem_cons_of_mem _ ht)
  obtain ⟨t,ht,hm⟩ := labelHit h he (by decide +kernel) hs ho (⟨1,by decide⟩ : Label) hits_5
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cap_90 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_91 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_92 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_93 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_94 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_95 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_96 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_97 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_98 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_99 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_100 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_101 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_102 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_103 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_104 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_105 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_106 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_107 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_108 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_109 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_110 h (List.cons_subset.mpr ⟨hm,hs⟩)

theorem node_0 {m v : Nat} {H E : List Mask} (h : BBPhysical m 3 2 v H [73] E)
    (he : (E.filter (hasTwoOn paschF)).Perm [3073,4616]) (hs : (o) ⊆ H) : v ≤ 14 := by
  have ho : o ⊆ (o : List Mask) := by
    intro t ht
    exact ht
  obtain ⟨t,ht,hm⟩ := labelHit h he (by decide +kernel) hs ho (⟨7,by decide⟩ : Label) hits_0
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cap_0 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_1 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_2 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_3 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_4 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_5 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_6 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_7 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_8 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_9 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_10 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_11 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_12 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_13 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_14 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_15 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_16 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_17 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_18 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_19 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_20 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_21 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_22 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact cap_23 h (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact node_1 h he (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact node_2 h he (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact node_3 h he (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact node_4 h he (List.cons_subset.mpr ⟨hm,hs⟩)
  · exact node_5 h he (List.cons_subset.mpr ⟨hm,hs⟩)

theorem physical_cap {m v : Nat} {H E : List Mask} (h : BBPhysical m 3 2 v H [73] E)
    (he : (E.filter (hasTwoOn paschF)).Perm [3073,4616]) : v ≤ 14 :=
  node_0 h he (oSub h he)
#print axioms physical_cap
end ShanDenseSemantics.PaschW273Cert15
