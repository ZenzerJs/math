import U3Pivot003
import U3NTwoD
namespace ShanDenseSemantics.PaschU3Pivot
open ShanDenseSearch PaschU3Norm
set_option maxRecDepth 16000
set_option maxHeartbeats 0
def acts : Array (Nat × Nat) := #[(57907469531558176, 57907469531558176),(62129658858385936, 62129658858385936),(62129658606727696, 62129658606727696),(56483945570971936, 44380190859931936),(61268947412267536, 61268947412267536),(61268947160609296, 61268947160609296),(57907469531558416, 57907469531558416),(62129658858385696, 62129658858385696),(62129658606727456, 62129658606727456),(56483945570972176, 44380190859932176),(61268947412267296, 61268947412267296),(61268947160609056, 61268947160609056),(57907469783216656, 57907469783216656),(57907469783216416, 57907469783216416),(56483945822630416, 44380191111590416),(56483945822630176, 44380191111590176),(38767463424668176, 38767463424668176),(38767463424667936, 38767463424667936),(38767463173009936, 38767463173009936),(38767463173009696, 38767463173009696),(39595189270294816, 39595189270294816),(44380191111590416, 56483945822630416),(44380190859932176, 56483945570972176),(39595189270295056, 39595189270295056),(44380191111590176, 56483945822630176),(44380190859931936, 56483945570971936),(39595189521953296, 39595189521953296),(39595189521953056, 39595189521953056),(42989652499837456, 42989652499837456),(42989652248179216, 42989652248179216),(42989652499837216, 42989652499837216),(42989652248178976, 42989652248178976)]
def reps : List (Nat × Nat) := [(266, 524), (266, 584), (266, 8204), (266, 8264), (328, 648), (328, 8328)]
def rows : List (Nat × Nat × Nat × Nat × Nat) := [(266, 524, 0, 266, 524),(266, 584, 1, 266, 584),(266, 648, 2, 266, 584),(266, 4108, 3, 266, 524),(266, 4168, 4, 266, 584),(266, 4232, 5, 266, 584),(266, 8204, 5, 266, 8204),(266, 8264, 4, 266, 8264),(266, 8328, 5, 266, 8264),(268, 522, 6, 266, 524),(268, 584, 7, 266, 584),(268, 648, 8, 266, 584),(268, 4106, 9, 266, 524),(268, 4168, 10, 266, 584),(268, 4232, 11, 266, 584),(268, 8202, 11, 266, 8204),(268, 8264, 10, 266, 8264),(268, 8328, 11, 266, 8264),(328, 522, 12, 266, 584),(328, 524, 13, 266, 584),(328, 648, 0, 328, 648),(328, 4106, 14, 266, 584),(328, 4108, 15, 266, 584),(328, 4232, 3, 328, 648),(328, 8202, 16, 266, 8264),(328, 8204, 17, 266, 8264),(328, 8328, 10, 328, 8328),(392, 522, 6, 266, 584),(392, 524, 0, 266, 584),(392, 584, 13, 328, 648),(392, 4106, 9, 266, 584),(392, 4108, 3, 266, 584),(392, 4168, 15, 328, 648),(392, 8202, 18, 266, 8264),(392, 8204, 19, 266, 8264),(392, 8264, 17, 328, 8328),(522, 4108, 3, 266, 8204),(522, 4168, 12, 266, 8264),(522, 4232, 6, 266, 8264),(522, 8204, 20, 266, 524),(522, 8264, 21, 266, 584),(522, 8328, 22, 266, 584),(524, 4106, 9, 266, 8204),(524, 4168, 13, 266, 8264),(524, 4232, 0, 266, 8264),(524, 8202, 23, 266, 524),(524, 8264, 24, 266, 584),(524, 8328, 25, 266, 584),(584, 4106, 14, 266, 8264),(584, 4108, 15, 266, 8264),(584, 4232, 24, 328, 8328),(584, 8202, 26, 266, 584),(584, 8204, 27, 266, 584),(584, 8328, 20, 328, 648),(648, 4106, 9, 266, 8264),(648, 4108, 3, 266, 8264),(648, 4168, 25, 328, 8328),(648, 8202, 23, 266, 584),(648, 8204, 20, 266, 584),(648, 8264, 27, 328, 648),(4106, 8204, 19, 266, 524),(4106, 8264, 28, 266, 584),(4106, 8328, 29, 266, 584),(4108, 8202, 18, 266, 524),(4108, 8264, 30, 266, 584),(4108, 8328, 31, 266, 584),(4168, 8202, 16, 266, 584),(4168, 8204, 17, 266, 584),(4168, 8328, 19, 328, 648),(4232, 8202, 18, 266, 584),(4232, 8204, 19, 266, 584),(4232, 8264, 17, 328, 648)]
def goodAct (g : Nat × Nat) := act 193 193 g.1 g.2 &&
  (f003.map (renameMask (roleN g.1))).isPerm f003
private theorem ga : acts.toList.all goodAct = true := by decide +kernel
def checkPair (a b : Nat) : Bool :=
  !(a < b) || !(admissible 4 (a::old003) b) ||
  rows.any fun (x,y,i,u,v) =>
    x == a && y == b && reps.contains (u,v) &&
      (match acts[i]? with
      | none => false
      | some g => ([x,y].map (renameMask (roleN g.1))).isPerm [u,v])
private theorem goodPairs : pick3.all (fun a => pick3.all (checkPair a)) = true := by decide +kernel
theorem physical003_six {H E : List Mask} (h : BBPhysical 24 3 3 14 H [193] E)
    (hf : f003 ⊆ H) : ∃ R ∈ reps, ∃ K L, BBPhysical 24 3 3 14 K [193] L ∧
      f003 ⊆ K ∧ R.1 ∈ K ∧ R.2 ∈ K := by
  let sel := pick3.filter (fun t => decide (t ∈ H))
  have hsel : 2 ≤ sel.length := force003 h hf
  have hp3 : pick3.Nodup := by decide +kernel
  have hn : sel.Nodup := hp3.filter _
  have pair : ∃ a ∈ sel, ∃ b ∈ sel, a < b := by
    cases he : sel with
    | nil => simp [he] at hsel
    | cons a rest =>
      cases rest with
      | nil => simp [he] at hsel
      | cons b more =>
        have hn' := List.nodup_cons.mp (he ▸ hn)
        have ne : a ≠ b := fun h => hn'.1 (by simp [h])
        rcases Nat.lt_or_gt_of_ne ne with lt | lt
        · exact ⟨a,by simp,b,by simp,lt⟩
        · exact ⟨b,by simp,a,by simp,lt⟩
  obtain ⟨a,ha,b,hb,lt⟩ := pair
  obtain ⟨pa,ha'⟩ := List.mem_filter.mp ha
  obtain ⟨pb,hb'⟩ := List.mem_filter.mp hb
  have haH : a ∈ H := of_decide_eq_true ha'
  have hbH : b ∈ H := of_decide_eq_true hb'
  have exclude : pick3.all (fun t=> !(old003.contains t)) = true := by decide +kernel
  have an : a ∉ old003 := by simpa using List.all_eq_true.mp exclude a pa
  have bn : b ∉ old003 := by simpa using List.all_eq_true.mp exclude b pb
  have nd : (b::a::old003).Nodup := List.nodup_cons.mpr ⟨by simp [Nat.ne_of_gt lt,bn],List.nodup_cons.mpr ⟨an,by decide +kernel⟩⟩
  have sub : old003 ⊆ H := List.append_subset.mpr ⟨fun _ ht => h.perm.mem_iff.mp (List.mem_append_left _ ht),hf⟩
  have ok := (coherent_of_semantics h.triples h.linear h.noFour h.residue) (a::old003) b nd (List.cons_subset.mpr ⟨hbH,List.cons_subset.mpr ⟨haH,sub⟩⟩)
  have bc := List.all_eq_true.mp (List.all_eq_true.mp goodPairs a pa) b pb
  simp only [checkPair,lt,decide_true,Bool.not_true,ok,Bool.false_or] at bc
  obtain ⟨⟨x,y,i,u,v⟩,_,chk⟩ := List.any_eq_true.mp bc
  simp only [Bool.and_eq_true_iff,beq_iff_eq] at chk
  obtain ⟨⟨⟨rfl,rfl⟩,rep⟩,pg⟩ := chk
  cases hg : acts[i]? with
  | none => simp [hg] at pg
  | some g =>
    simp only [hg] at pg
    have mem : g ∈ acts.toList := by simpa using (Array.mem_of_getElem? hg)
    obtain ⟨hAct,hOwn⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ga g mem)
    have hp := act_sound hAct h
    let f := renameMask (roleN g.1)
    have fl : f003.map f ⊆ H.map f := List.map_subset _ hf
    have hfl : f003 ⊆ H.map f := fun t ht => fl ((List.isPerm_iff.mp hOwn).mem_iff.mpr ht)
    have pl : [x,y].map f ⊆ H.map f := List.map_subset _ (by simpa [List.cons_subset] using And.intro haH hbH)
    have hpl : [u,v] ⊆ H.map f := fun t ht => pl ((List.isPerm_iff.mp pg).mem_iff.mpr ht)
    exact ⟨(u,v),List.contains_iff_mem.mp rep,_,_,hp,hfl,hpl (by simp),hpl (by simp)⟩
#print axioms physical003_six
end ShanDenseSemantics.PaschU3Pivot
