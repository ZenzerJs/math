import W1S193Pivot
import U3NTwoD
namespace ShanDenseSemantics.PaschW1S193
open ShanDenseSearch PaschU3Norm
set_option maxRecDepth 16000
set_option maxHeartbeats 0
def acts : Array (Nat × Nat) := #[(62129658859368976,62129658859368976),(62129658607710736,62129658607710736),(62129658859368736,62129658859368736),(62129658607710496,62129658607710496),(61268947413250576,61268947413250576),(62129657433306976,62129657433306976),(62129657433306736,62129657181648736),(61268947413250336,61268947413250336),(62129657181648736,62129657433306736),(62129657181648496,62129657181648496),(61268947161592336,61268947161592336),(61268947161592096,61268947161592096),(61268945987188576,61268945987188576),(61268945735530336,61268945987188336),(61268945987188336,61268945735530336),(61268945735530096,61268945735530096)]
def reps : List (Nat × Nat) := [(522,1036),(522,1096),(522,2060),(522,2120),(522,4108),(522,4168),(522,8204),(522,8264),(1034,2060),(1034,2120),(1034,8204),(1034,8264)]
def rows : List (Nat × Nat × Nat × Nat × Nat) := [(522,1036,0,522,1036),(522,1096,0,522,1096),(522,1160,1,522,1096),(522,2060,0,522,2060),(522,2120,0,522,2120),(522,2184,1,522,2120),(522,4108,0,522,4108),(522,4168,0,522,4168),(522,4232,1,522,4168),(522,8204,0,522,8204),(522,8264,0,522,8264),(522,8328,1,522,8264),(524,1034,2,522,1036),(524,1096,2,522,1096),(524,1160,3,522,1096),(524,2058,2,522,2060),(524,2120,2,522,2120),(524,2184,3,522,2120),(524,4106,4,522,4108),(524,4168,2,522,4168),(524,4232,3,522,4168),(524,8202,2,522,8204),(524,8264,2,522,8264),(524,8328,3,522,8264),(584,1034,5,522,1096),(584,1036,6,522,1096),(584,1160,5,522,1036),(584,2058,5,522,2120),(584,2060,6,522,2120),(584,2184,5,522,2060),(584,4106,4,522,4168),(584,4108,7,522,4168),(584,4232,5,522,4108),(584,8202,5,522,8264),(584,8204,6,522,8264),(584,8328,5,522,8204),(648,1034,8,522,1096),(648,1036,9,522,1096),(648,1096,8,522,1036),(648,2058,8,522,2120),(648,2060,9,522,2120),(648,2120,8,522,2060),(648,4106,10,522,4168),(648,4108,11,522,4168),(648,4168,12,522,4108),(648,8202,8,522,8264),(648,8204,9,522,8264),(648,8264,8,522,8204),(1034,2060,0,1034,2060),(1034,2120,0,1034,2120),(1034,2184,1,1034,2120),(1034,4108,7,522,2060),(1034,4168,12,522,2120),(1034,4232,13,522,2120),(1034,8204,0,1034,8204),(1034,8264,0,1034,8264),(1034,8328,1,1034,8264),(1036,2058,4,1034,2060),(1036,2120,2,1034,2120),(1036,2184,3,1034,2120),(1036,4106,4,522,2060),(1036,4168,14,522,2120),(1036,4232,15,522,2120),(1036,8202,2,1034,8204),(1036,8264,2,1034,8264),(1036,8328,3,1034,8264),(1096,2058,4,1034,2120),(1096,2060,7,1034,2120),(1096,2184,5,1034,2060),(1096,4106,4,522,2120),(1096,4108,7,522,2120),(1096,4232,13,522,2060),(1096,8202,5,1034,8264),(1096,8204,6,1034,8264),(1096,8328,5,1034,8204),(1160,2058,10,1034,2120),(1160,2060,11,1034,2120),(1160,2120,12,1034,2060),(1160,4106,10,522,2120),(1160,4108,11,522,2120),(1160,4168,12,522,2060),(1160,8202,8,1034,8264),(1160,8204,9,1034,8264),(1160,8264,8,1034,8204),(2058,4108,7,522,1036),(2058,4168,12,522,1096),(2058,4232,13,522,1096),(2058,8204,4,1034,8204),(2058,8264,4,1034,8264),(2058,8328,10,1034,8264),(2060,4106,4,522,1036),(2060,4168,14,522,1096),(2060,4232,15,522,1096),(2060,8202,7,1034,8204),(2060,8264,7,1034,8264),(2060,8328,11,1034,8264),(2120,4106,4,522,1096),(2120,4108,7,522,1096),(2120,4232,13,522,1036),(2120,8202,12,1034,8264),(2120,8204,14,1034,8264),(2120,8328,12,1034,8204),(2184,4106,10,522,1096),(2184,4108,11,522,1096),(2184,4168,12,522,1036),(2184,8202,13,1034,8264),(2184,8204,15,1034,8264),(2184,8264,13,1034,8204),(4106,8204,4,522,8204),(4106,8264,4,522,8264),(4106,8328,10,522,8264),(4108,8202,7,522,8204),(4108,8264,7,522,8264),(4108,8328,11,522,8264),(4168,8202,12,522,8264),(4168,8204,14,522,8264),(4168,8328,12,522,8204),(4232,8202,13,522,8264),(4232,8204,15,522,8264),(4232,8264,13,522,8204)]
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
theorem physical_to_pairs {H E : List Mask} (h : BBPhysical 24 3 1 16 H [193] E)
    (hf : f003 ⊆ H) : ∃ R ∈ reps, ∃ K L, BBPhysical 24 3 1 16 K [193] L ∧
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
#print axioms physical_to_pairs
end ShanDenseSemantics.PaschW1S193
