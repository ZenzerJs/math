import W1BBase
import U3NTwoD
namespace ShanDenseSemantics.W1D193B
open ShanDenseSearch PaschU3Norm
set_option maxRecDepth 16000
set_option maxHeartbeats 0
def acts : Array (Nat × Nat) := #[(62129658859368976,62129658859368976),(61268947413250576,61268947413250576),(62129658859368736,62129658859368736),(61268947413250336,61268947413250336),(62129658607710736,62129658607710736),(61268947161592336,61268947161592336),(57907469784199696,57907469784199696),(44380191112573456,56483945823613456),(57907469784199456,57907469784199456),(44380191112573216,56483945823613216),(57907469532541456,57907469532541456),(44380190860915216,56483945571955216),(56483945823613456,44380191112573456),(42989652500820496,42989652500820496),(56483945823613216,44380191112573216),(42989652500820256,42989652500820256),(56483945571955216,44380190860915216),(42989652249162256,42989652249162256),(39595189522936336,39595189522936336),(38767463425651216,38767463425651216),(39595189522936096,39595189522936096),(38767463425650976,38767463425650976),(39595189271278096,39595189271278096),(38767463173992976,38767463173992976),(62129658607710496,62129658607710496),(61268947161592096,61268947161592096),(57907469532541216,57907469532541216),(44380190860914976,56483945571954976),(56483945571954976,44380190860914976),(42989652249162016,42989652249162016),(39595189271277856,39595189271277856),(38767463173992736,38767463173992736)]
def reps : List (Nat × Nat) := [(265,522),(265,584),(265,8202),(265,8264),(266,524),(266,584),(266,8204),(266,8264),(328,648),(328,8328)]
def rows : List (Nat × Nat × Nat × Nat × Nat) := [(265,522,0,265,522),(265,4106,1,265,522),(265,8202,0,265,8202),(265,524,2,265,522),(265,4108,3,265,522),(265,8204,2,265,8202),(265,584,0,265,584),(265,4168,1,265,584),(265,8264,0,265,8264),(265,648,4,265,584),(265,4232,5,265,584),(265,8328,4,265,8264),(266,521,6,265,522),(521,4106,6,265,8202),(521,8202,7,265,522),(268,521,8,265,522),(521,4108,8,265,8202),(521,8204,9,265,522),(328,521,6,265,584),(521,4168,6,265,8264),(521,8264,7,265,584),(392,521,10,265,584),(521,4232,10,265,8264),(521,8328,11,265,584),(266,4105,12,265,522),(522,4105,12,265,8202),(4105,8202,13,265,522),(268,4105,14,265,522),(524,4105,14,265,8202),(4105,8204,15,265,522),(328,4105,12,265,584),(584,4105,12,265,8264),(4105,8264,13,265,584),(392,4105,16,265,584),(648,4105,16,265,8264),(4105,8328,17,265,584),(266,8201,18,265,8202),(522,8201,18,265,522),(4106,8201,19,265,522),(268,8201,20,265,8202),(524,8201,20,265,522),(4108,8201,21,265,522),(328,8201,18,265,8264),(584,8201,18,265,584),(4168,8201,19,265,584),(392,8201,22,265,8264),(648,8201,22,265,584),(4232,8201,23,265,584),(266,524,0,266,524),(266,4108,1,266,524),(266,8204,0,266,8204),(266,584,0,266,584),(266,4168,1,266,584),(266,8264,0,266,8264),(266,648,4,266,584),(266,4232,5,266,584),(266,8328,4,266,8264),(268,522,6,266,524),(522,4108,6,266,8204),(522,8204,7,266,524),(328,522,6,266,584),(522,4168,6,266,8264),(522,8264,7,266,584),(392,522,10,266,584),(522,4232,10,266,8264),(522,8328,11,266,584),(268,4106,12,266,524),(524,4106,12,266,8204),(4106,8204,13,266,524),(328,4106,12,266,584),(584,4106,12,266,8264),(4106,8264,13,266,584),(392,4106,16,266,584),(648,4106,16,266,8264),(4106,8328,17,266,584),(268,8202,18,266,8204),(524,8202,18,266,524),(4108,8202,19,266,524),(328,8202,18,266,8264),(584,8202,18,266,584),(4168,8202,19,266,584),(392,8202,22,266,8264),(648,8202,22,266,584),(4232,8202,23,266,584),(268,584,2,266,584),(268,4168,3,266,584),(268,8264,2,266,8264),(268,648,24,266,584),(268,4232,25,266,584),(268,8328,24,266,8264),(328,524,8,266,584),(524,4168,8,266,8264),(524,8264,9,266,584),(392,524,26,266,584),(524,4232,26,266,8264),(524,8328,27,266,584),(328,4108,14,266,584),(584,4108,14,266,8264),(4108,8264,15,266,584),(392,4108,28,266,584),(648,4108,28,266,8264),(4108,8328,29,266,584),(328,8204,20,266,8264),(584,8204,20,266,584),(4168,8204,21,266,584),(392,8204,30,266,8264),(648,8204,30,266,584),(4232,8204,31,266,584),(328,648,0,328,648),(328,4232,1,328,648),(328,8328,0,328,8328),(392,584,6,328,648),(584,4232,6,328,8328),(584,8328,7,328,648),(392,4168,12,328,648),(648,4168,12,328,8328),(4168,8328,13,328,648),(392,8264,18,328,8328),(648,8264,18,328,648),(4232,8264,19,328,648)]
def goodAct (g : Nat × Nat) := act 193 193 g.1 g.2 &&
  (fB.map (renameMask (roleN g.1))).isPerm fB
private theorem ga : acts.toList.all goodAct = true := by decide +kernel
def checkPair (a b : Nat) : Bool :=
  !(a < b) || !(admissible 4 (a::oldB) b) ||
  rows.any fun (x,y,i,u,v) =>
    x == a && y == b && reps.contains (u,v) &&
      (match acts[i]? with
      | none => false
      | some g => ([x,y].map (renameMask (roleN g.1))).isPerm [u,v])
private theorem goodPairs : pick3.all (fun a => pick3.all (checkPair a)) = true := by decide +kernel
theorem physicalB_ten {H E : List Mask} (h : BBPhysical 24 3 1 16 H [193] E)
    (hf : fB ⊆ H) : ∃ R ∈ reps, ∃ K L, BBPhysical 24 3 1 16 K [193] L ∧
      fB ⊆ K ∧ R.1 ∈ K ∧ R.2 ∈ K := by
  let sel := pick3.filter (fun t => decide (t ∈ H))
  have hsel : 2 ≤ sel.length := forceB h hf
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
  have exclude : pick3.all (fun t=> !(oldB.contains t)) = true := by decide +kernel
  have an : a ∉ oldB := by simpa using List.all_eq_true.mp exclude a pa
  have bn : b ∉ oldB := by simpa using List.all_eq_true.mp exclude b pb
  have nd : (b::a::oldB).Nodup := List.nodup_cons.mpr ⟨by simp [Nat.ne_of_gt lt,bn],List.nodup_cons.mpr ⟨an,by decide +kernel⟩⟩
  have sub : oldB ⊆ H := List.append_subset.mpr ⟨fun _ ht => h.perm.mem_iff.mp (List.mem_append_left _ ht),hf⟩
  have ok := (coherent_of_semantics h.triples h.linear h.noFour h.residue) (a::oldB) b nd (List.cons_subset.mpr ⟨hbH,List.cons_subset.mpr ⟨haH,sub⟩⟩)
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
    have fl : fB.map f ⊆ H.map f := List.map_subset _ hf
    have hfl : fB ⊆ H.map f := fun t ht => fl ((List.isPerm_iff.mp hOwn).mem_iff.mpr ht)
    have pl : [x,y].map f ⊆ H.map f := List.map_subset _ (by simpa [List.cons_subset] using And.intro haH hbH)
    have hpl : [u,v] ⊆ H.map f := fun t ht => pl ((List.isPerm_iff.mp pg).mem_iff.mpr ht)
    exact ⟨(u,v),List.contains_iff_mem.mp rep,_,_,hp,hfl,hpl (by simp),hpl (by simp)⟩
#print axioms physicalB_ten
end ShanDenseSemantics.W1D193B
