import PencilUpper
import FamilyTreeUpper
namespace TreeUpperRestriction
open GeneralForest GeneralForest.Tree
def Upper (n k : Nat) : Prop :=
  ∃ colour : Fin n→Fin n→Fin 13,
    (∀ v w,colour v w=colour w v) ∧
      ∀ (c : Fin 13) (R : Fin n→Fin n→Prop),
        GraphTree R → graphColourEdges colour c R≤k

private theorem upper_restrict {m n k : Nat} (hm : 0<m) (hle : m≤n) :
    Upper n k → Upper m k := by
  classical
  letI : NeZero m := ⟨by omega⟩
  intro hu
  obtain ⟨colour,hs,hupper⟩ := hu
  let lift : Fin m→Fin n := Fin.castLE hle
  have hinj (v w : Fin m) (h : lift v=lift w) : v=w :=
    Fin.ext (congrArg (fun x : Fin n=>x.val) h)
  let smallColour : Fin m→Fin m→Fin 13 := fun v w=>colour (lift v) (lift w)
  have hsym : ∀ v w,smallColour v w=smallColour w v := by intro v w; exact hs _ _
  refine ⟨smallColour,hsym,?_⟩
  intro c R hR
  obtain ⟨p,h,r,hpt,hR_eq⟩ := graph_tree_rooted R hR
  let q (v : Fin n) : Option (Fin n) :=
    if hv : v.val<m then (p ⟨v.val,hv⟩).map lift else some (lift r)
  let H (v : Fin n) : Nat :=
    if hv : v.val<m then h ⟨v.val,hv⟩ else h r+1
  have qlift (v : Fin m) : q (lift v)=(p v).map lift := by simp [q,lift,v.isLt]
  have Hlift (v : Fin m) : H (lift v)=h v := by simp [H,lift,v.isLt]
  have qtree : ParentTree q H (lift r) := by
    constructor
    · intro v
      by_cases hv : v.val<m
      · let v' : Fin m := ⟨v.val,hv⟩
        have eq : v=lift v' := by apply Fin.ext; rfl
        rw [eq,qlift]
        cases hp : p v' with
        | none =>
          have hr := (hpt.1 v').mp hp
          simp [hr]
        | some w =>
          have hr : v'≠r := by
            intro he
            have hn := (hpt.1 v').mpr he
            simp [hp] at hn
          have hr' : lift v'≠lift r := fun he=>hr (hinj _ _ he)
          simp [hr']
      · have hr : v≠lift r := by
          intro he
          rw [he] at hv
          exact hv r.isLt
        simp [q,hv,hr]
    · intro v w he
      by_cases hv : v.val<m
      · let v' : Fin m := ⟨v.val,hv⟩
        have eq : v=lift v' := by apply Fin.ext; rfl
        rw [eq,qlift] at he
        rw [eq,Hlift]
        cases hp : p v' with
        | none => simp [hp] at he
        | some w' =>
          have hw : lift w'=w := by simpa [hp] using he
          rw [←hw,Hlift]
          exact hpt.2 v' w' hp
      · have hw : lift r=w := by simpa [q,hv] using he
        rw [←hw,Hlift]
        simp [H,hv]
  have hsmall := graph_count_eq_parent smallColour hsym c R hR.1 hpt hR_eq
  have hbig := graph_count_eq_parent colour hs c (UndirectedEdge q)
    (fun _ _ h=>h.symm) qtree (fun _ _=>Iff.rfl)
  have hb := hupper c (UndirectedEdge q) (rooted_graph_tree qtree)
  let S := (List.finRange m).filter (chosenColour smallColour c p)
  let T := (List.finRange n).filter (chosenColour colour c q)
  have hS : S.Nodup := List.filter_sublist.nodup (List.nodup_finRange _)
  have hSm : (S.map lift).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact hS.imp (fun hn he=>hn (hinj _ _ he))
  have hsub : S.map lift⊆T := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
    have hv' := (List.mem_filter.mp hv).2
    apply List.mem_filter.mpr
    refine ⟨List.mem_finRange _,?_⟩
    cases hp : p v with
    | none => simp [chosenColour,hp] at hv'
    | some w =>
      have hc : smallColour v w=c := by simpa [chosenColour,hp] using hv'
      rw [chosenColour,qlift,hp]
      simpa [smallColour] using hc
  have hlen := hSm.length_le_of_subset hsub
  simp only [List.length_map] at hlen
  change colourEdges smallColour c p≤colourEdges colour c q at hlen
  rw [hsmall]
  rw [hbig] at hb
  omega

theorem upper_monotone {m n k k' : Nat} (hm : 0<m) (hle : m≤n) (hk : k≤k') :
    Upper n k → Upper m k' := by
  intro hu
  obtain ⟨colour,hs,hbound⟩ := upper_restrict hm hle hu
  exact ⟨colour,hs,fun c R hR=>Nat.le_trans (hbound c R hR) hk⟩

#print axioms upper_monotone
end TreeUpperRestriction

namespace TreeUpperRestriction
open GeneralForest GeneralForest.Tree

def F (n : Nat) : Nat :=
  let s := n%13
  4*(n/13)+(if 1≤s then 1 else 0)+(if 3≤s then 1 else 0)+
    (if 6≤s then 1 else 0)+(if 10≤s then 1 else 0)-1

theorem upper_all_large (n : Nat) (hn : 13≤n) : Upper n (F n) := by
  let h := n/13
  let s := n%13
  have hh : 1≤h := by dsimp [h]; omega
  have hs : s<13 := by dsimp [s]; omega
  have hn' : n=13*h+s := by dsimp [h,s]; omega
  have hn0 : 0<n := by omega
  by_cases s0 : s=0
  · have hu := PencilUpper.conventional_upper h hh 0
    change Upper (13*h) (4*h-1) at hu
    apply upper_monotone hn0 (by omega) _ hu
    unfold F
    change 4*h-1≤4*h+(if 1≤s then 1 else 0)+(if 3≤s then 1 else 0)+(if 6≤s then 1 else 0)+(if 10≤s then 1 else 0)-1
    simp [s0]
  · by_cases s2 : s≤2
    · have hu : Upper (13*h+2) (4*h) := FamilyTreeUpper.conventional_upper h hh
      apply upper_monotone hn0 (by omega) _ hu
      unfold F
      change 4*h≤4*h+(if 1≤s then 1 else 0)+(if 3≤s then 1 else 0)+(if 6≤s then 1 else 0)+(if 10≤s then 1 else 0)-1
      have hs1 : 1≤s := by omega
      have hs3 : ¬3≤s := by omega
      have hs6 : ¬6≤s := by omega
      have hs10 : ¬10≤s := by omega
      simp [hs1,hs3,hs6,hs10]
    · by_cases s5 : s≤5
      · have hu := PencilUpper.conventional_upper h hh 1
        change Upper (13*h+5) (4*h+2-1) at hu
        apply upper_monotone hn0 (by omega) _ hu
        unfold F
        change 4*h+2-1≤4*h+(if 1≤s then 1 else 0)+(if 3≤s then 1 else 0)+(if 6≤s then 1 else 0)+(if 10≤s then 1 else 0)-1
        have hs1 : 1≤s := by omega
        have hs3 : 3≤s := by omega
        have hs6 : ¬6≤s := by omega
        have hs10 : ¬10≤s := by omega
        simp [hs1,hs3,hs6,hs10]
      · by_cases s9 : s≤9
        · have hu := PencilUpper.conventional_upper h hh 2
          change Upper (13*h+9) (4*h+3-1) at hu
          apply upper_monotone hn0 (by omega) _ hu
          unfold F
          change 4*h+3-1≤4*h+(if 1≤s then 1 else 0)+(if 3≤s then 1 else 0)+(if 6≤s then 1 else 0)+(if 10≤s then 1 else 0)-1
          have hs1 : 1≤s := by omega
          have hs3 : 3≤s := by omega
          have hs6 : 6≤s := by omega
          have hs10 : ¬10≤s := by omega
          simp [hs1,hs3,hs6,hs10]
        · have hu := PencilUpper.conventional_upper (h+1) (by omega) 0
          change Upper (13*(h+1)) (4*(h+1)-1) at hu
          apply upper_monotone hn0 (by omega) _ hu
          unfold F
          change 4*(h+1)-1≤4*h+(if 1≤s then 1 else 0)+(if 3≤s then 1 else 0)+(if 6≤s then 1 else 0)+(if 10≤s then 1 else 0)-1
          have hs1 : 1≤s := by omega
          have hs3 : 3≤s := by omega
          have hs6 : 6≤s := by omega
          have hs10 : 10≤s := by omega
          simp [hs1,hs3,hs6,hs10]
          omega

def seed5Lines : List (List (Fin 5)) :=
  [[0,1],[0,2],[0,3],[0,4],[1,2],[1,3],[1,4],[2,3],[2,4],[3,4],[],[],[]]
def seed9Lines : List (List (Fin 9)) :=
  [[0,1,2],[3,4,5],[6,7,8],[0,3,6],[1,4,7],[2,5,8],
   [0,4,8],[1,5,6],[2,3,7],[0,5,7],[1,3,8],[2,4,6],[]]

def seedSig {n : Nat} (rows : Fin 13→List (Fin n)) (v : Fin n) : List (Fin 13 × Unit) :=
  ((List.finRange 13).filter (fun c=>decide (v∈rows c))).map (fun c=>(c,()))
def seed5 : Fin 5→List (Fin 13 × Unit) := seedSig fun c=>seed5Lines.get c
def seed9 : Fin 9→List (Fin 13 × Unit) := seedSig fun c=>seed9Lines.get c

theorem seed5_pairs : ∀ v w : Fin 5, SunflowerReplacement.intersection (seed5 v) (seed5 w) := by
  have h : ∀ v w : Fin 5, ∃ c : Fin 13,(c,())∈seed5 v ∧ (c,())∈seed5 w := by decide
  intro v w
  obtain ⟨c,hv,hw⟩ := h v w
  exact ⟨(c,()),hv,hw⟩
theorem seed9_pairs : ∀ v w : Fin 9, SunflowerReplacement.intersection (seed9 v) (seed9 w) := by
  have h : ∀ v w : Fin 9, ∃ c : Fin 13,(c,())∈seed9 v ∧ (c,())∈seed9 w := by decide
  intro v w
  obtain ⟨c,hv,hw⟩ := h v w
  exact ⟨(c,()),hv,hw⟩
theorem seed5_load : ∀ c : Fin 13, SunflowerReplacement.rankSum [(c,())] ((GraphSignature.vertexList 5).map seed5)≤1 := by decide
theorem seed9_load : ∀ c : Fin 13, SunflowerReplacement.rankSum [(c,())] ((GraphSignature.vertexList 9).map seed9)≤2 := by decide

theorem seed_upper {n k : Nat} (hn : 0<n)
    (sig : Fin n→List (Fin 13 × Unit))
    (hpair : ∀ v w,SunflowerReplacement.intersection (sig v) (sig w))
    (hload : ∀ c,SunflowerReplacement.rankSum [(c,())] ((GraphSignature.vertexList n).map sig)≤k) :
    Upper n k := by
  letI : NeZero n := ⟨by omega⟩
  have hone : ∀ v,GraphSignature.onePerColour (sig v) := by intro v c a b ha hb; exact Subsingleton.elim _ _
  let colour := GraphSignature.symColour sig hpair
  have hs : ∀ v w,colour v w=colour w v := GraphSignature.symColour_symmetric _ _
  refine ⟨colour,hs,?_⟩
  intro c R hR
  have htree := (monochromatic_tree_exact_conventional colour hs c).1 R hR
  have hrank := GraphSignature.reverse_numeric_rank_bound sig hone hpair c [()] (by simp) (by intro v l hm; cases l; simp)
  exact Nat.le_trans htree (Nat.le_trans hrank (hload c))

theorem upper5 : Upper 5 1 := seed_upper (by decide) seed5 seed5_pairs seed5_load
theorem upper9 : Upper 9 2 := seed_upper (by decide) seed9 seed9_pairs seed9_load

theorem upper_all (n : Nat) (hn : 3≤n) : Upper n (F n) := by
  by_cases hl : 13≤n
  · exact upper_all_large n hl
  · have hn0 : 0<n := by omega
    have hdiv : n/13=0 := by omega
    have hmod : n%13=n := by omega
    by_cases h5 : n≤5
    · apply upper_monotone hn0 h5 _ upper5
      simp [F,hdiv,hmod,show 1≤n by omega,hn,show ¬6≤n by omega,show ¬10≤n by omega]
    · by_cases h9 : n≤9
      · apply upper_monotone hn0 h9 _ upper9
        simp [F,hdiv,hmod,show 1≤n by omega,hn,show 6≤n by omega,show ¬10≤n by omega]
      · have hu := PencilUpper.conventional_upper 1 (by decide) 0
        change Upper 13 3 at hu
        apply upper_monotone hn0 (by omega) _ hu
        simp [F,hdiv,hmod,show 1≤n by omega,hn,show 6≤n by omega,show 10≤n by omega]

#print axioms upper_all_large
#print axioms upper5
#print axioms upper9
#print axioms upper_all
#check upper_all
end TreeUpperRestriction
