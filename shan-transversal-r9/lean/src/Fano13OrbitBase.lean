import Fano13Physical
namespace ShanDenseSearch.Fano13
open ShanDenseSemantics
open ShanDenseSearch.Fano2423Orbit (decode validMap validMap_sound seed)

theorem zip_sound {α β : Type} {l : List α} {r : List β}
    {test : α → β → Bool} (len : l.length = r.length)
    (all : (List.zipWith test l r).all id = true) {x : α} (hx : x ∈ l) :
    ∃ y ∈ r, test x y = true := by
  induction l generalizing r with
  | nil => simp at hx
  | cons a as ih =>
    cases r with
    | nil => simp at len
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      simp only [List.zipWith, List.all_cons, id, Bool.and_eq_true] at all
      rcases List.mem_cons.mp hx with eq | hx
      · subst x
        exact ⟨b,List.mem_cons_self,all.1⟩
      · obtain ⟨y,hy,hval⟩ := ih len all.2 hx
        exact ⟨y,List.mem_cons_of_mem _ hy,hval⟩

def ren (n : Nat) : Mask → Mask := renameMask (decode n)
def moveOK (n : Nat) : Bool :=
  validMap n &&
    fAxes.all (fun a => ((optsF a).map (ren n)).isPerm (optsF (ren n a))) &&
    aAxes.all (fun a => ((optsA a).map (ren n)).isPerm (optsA (ren n a)))

def fixOK (axes : List Mask) (n : Nat) : Bool :=
  axes.all fun a => ren n a == a

def witness (maps : Array Nat) (reps : List (List Mask)) (_axes : List Mask)
    (xy : List Mask) (wr : Nat × Nat) : Bool :=
  let n := maps[wr.1]?.getD 0
  (wr.2 < reps.length) && ((xy.map (ren n)).isPerm (reps[wr.2]?.getD []))

def check (maps : Array Nat) (reps : List (List Mask)) (axes fixed : List Mask)
    (n : Nat) (wr : List (Nat × Nat)) : Bool :=
  let roots := choose n axes
  maps.toList.all (fun p => moveOK p && fixOK fixed p) &&
    wr.all (fun w => w.1 < maps.size) &&
    (roots.length == wr.length) &&
    (List.zipWith (witness maps reps axes) roots wr).all id

theorem orbit_transport {maps : Array Nat} {reps : List (List Mask)} {axes fixed : List Mask}
    {k : Nat} {wr : List (Nat × Nat)} (ok : check maps reps axes fixed k wr = true)
    {L : List Mask} (lm : L ∈ choose k axes) :
    ∃ n R, R ∈ reps ∧ moveOK n = true ∧ fixOK fixed n = true ∧ (L.map (ren n)).Perm R := by
  unfold check at ok
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨valid,bnd⟩,len⟩,good⟩ := ok
  obtain ⟨r,hr,hw⟩ := zip_sound len good lm
  have bound := List.all_eq_true.mp bnd _ hr
  have mb : r.1 < maps.size := by simpa using bound
  dsimp [witness] at hw
  simp only [Bool.and_eq_true,Array.getElem?_eq_getElem mb,Option.getD_some] at hw
  have rm : r.2 < reps.length := by simpa using hw.1
  have hx := List.getElem_mem (l:=maps.toList) (n:=r.1) (by simpa using mb)
  have z := List.all_eq_true.mp valid _ hx
  simp only [Array.getElem_toList,Bool.and_eq_true] at z
  exact ⟨maps[r.1],reps[r.2],List.getElem_mem rm,z.1,z.2,
    List.isPerm_iff.mp (by simpa [List.getElem?_eq_getElem rm] using hw.2)⟩

private theorem transport_side {n : Nat} {opts : Mask → List Mask} {L pool R H : List Mask}
    (ok : pool.all (fun a => ((opts a).map (ren n)).isPerm (opts (ren n a))) = true)
    (hL : L ⊆ pool) (hp : (L.map (ren n)).Perm R)
    (hits : ∀ a ∈ L, ∃ t ∈ opts a, t ∈ H) :
    ∀ b ∈ R, ∃ t ∈ opts b, t ∈ H.map (ren n) := by
  intro b hb
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (hp.mem_iff.mpr hb)
  obtain ⟨t,ht,htH⟩ := hits a ha
  refine ⟨ren n t,?_,List.mem_map.mpr ⟨t,htH,rfl⟩⟩
  exact (List.isPerm_iff.mp (List.all_eq_true.mp ok a (hL ha))).mem_iff.mp
    (List.mem_map.mpr ⟨t,ht,rfl⟩)

theorem row_transport {n : Nat} {m w : Nat} {H E B A C Q : List Mask}
    (h : FanoSemanticRow m 2 w H E) (hn : moveOK n = true)
    (hb : B ⊆ fAxes) (ha : A ⊆ aAxes)
    (pb : (B.map (ren n)).Perm C) (pa : (A.map (ren n)).Perm Q)
    (hits : Hits B A H) :
    FanoSemanticRow m 2 w (H.map (ren n)) (E.map (ren n)) ∧ Hits C Q (H.map (ren n)) := by
  unfold moveOK at hn
  simp only [Bool.and_eq_true] at hn
  obtain ⟨⟨hn,hF⟩,hA⟩ := hn
  obtain ⟨hi,hs,hside,hseed⟩ := validMap_sound hn
  exact ⟨h.renameRow _ hi hs hside hseed,
    transport_side hF hb pb hits.1, transport_side hA ha pa hits.2⟩

theorem map_fixed {n : Nat} {axes B : List Mask} (ok : fixOK axes n = true)
    (hb : B ⊆ axes) : B.map (ren n) = B := by
  calc
    B.map (ren n) = B.map id := List.map_congr_left (fun b hm =>
      beq_iff_eq.mp (List.all_eq_true.mp ok b (hb hm)))
    _ = B := List.map_id B

def fReps : List (List Mask) := [[1536, 2304, 2560, 4608, 6144], [1536, 2304, 2560, 4608, 8448], [1536, 2304, 2560, 4608, 8704], [1536, 2304, 2560, 4608, 9216], [1536, 2304, 2560, 4608, 10240], [1536, 2304, 2560, 8448, 8704], [1536, 2304, 2560, 8448, 9216], [1536, 2304, 2560, 8448, 10240], [1536, 2304, 2560, 8704, 10240], [1536, 2304, 4608, 6144, 8448], [1536, 2304, 4608, 6144, 8704], [1536, 2304, 4608, 8448, 10240], [1536, 2304, 4608, 8704, 9216], [1536, 2304, 4608, 8704, 10240], [1536, 2304, 4608, 9216, 10240], [1536, 2304, 8448, 8704, 9216], [1536, 2304, 8448, 8704, 10240], [1536, 2560, 4608, 6144, 8704], [1536, 2560, 4608, 6144, 10240], [1536, 2560, 4608, 8704, 10240], [1536, 2560, 4608, 9216, 10240], [1536, 2560, 6144, 8448, 8704], [1536, 2560, 6144, 8704, 10240], [1536, 2560, 8704, 9216, 10240]]
def fMaps : Array Nat := #[42989652500820496, 43026889867276816, 52522418313638416, 52596893046551056, 62092421492912656, 62129658859368976]
def fWitness : List (Nat × Nat) := [(5,1),(5,5),(5,6),(4,3),(5,7),(3,1),(3,9),(5,9),(5,11),(5,15),(4,14),(5,16),(2,9),(4,15),(4,12),(3,5),(1,14),(3,15),(3,16),(1,20),(4,20),(4,23),(2,10),(0,18),(2,17),(1,3),(3,6),(3,7),(0,9),(1,12),(1,15),(0,10),(0,17),(2,18),(2,0),(5,2),(5,3),(5,0),(5,4),(4,7),(4,4),(5,8),(4,1),(4,5),(4,2),(5,12),(5,10),(5,13),(4,9),(5,14),(4,10),(4,11),(4,16),(4,13),(2,1),(3,21),(4,18),(4,22),(2,12),(4,21),(4,17),(2,13),(0,22),(4,19),(2,2),(2,14),(0,21),(2,20),(2,3),(2,4),(3,2),(3,10),(3,12),(3,13),(1,18),(5,21),(1,22),(0,14),(0,20),(2,21),(3,0),(3,3),(3,4),(1,9),(1,10),(3,14),(0,12),(1,17),(1,21),(0,3),(1,4),(1,7),(3,8),(1,11),(1,13),(1,16),(0,13),(1,19),(2,22),(0,4),(1,1),(1,2),(1,5),(0,1),(0,2),(3,17),(5,17),(5,19),(2,15),(5,20),(5,18),(2,16),(5,23),(5,22),(2,5),(0,15),(3,18),(3,20),(2,6),(2,7),(0,16),(3,22),(3,23),(0,7),(2,8),(0,5)]
def aReps : List (List Mask) := [[9, 10, 12, 17, 18, 20, 33, 34, 36, 65, 66, 68, 72], [9, 10, 12, 17, 18, 20, 33, 34, 36, 65, 66, 72, 80], [9, 10, 12, 17, 18, 20, 33, 34, 65, 66, 68, 72, 80], [9, 10, 12, 17, 18, 20, 33, 34, 65, 66, 68, 72, 96], [9, 10, 12, 17, 18, 20, 33, 65, 66, 68, 72, 80, 96], [9, 10, 12, 17, 18, 33, 36, 65, 66, 68, 72, 80, 96]]
def aMaps : Array Nat := #[62129658853987381, 62129658853987411, 62129658853987651, 62129658854908741, 62129658854908756, 62129658854908981, 62129658854909011, 62129658854909236, 62129658854909251, 62129658855031621, 62129658855031636, 62129658855031861, 62129658855031891, 62129658855032116, 62129658855032131, 62129658855953461, 62129658855953491, 62129658855953731, 62129658856014661, 62129658856014676, 62129658856014901, 62129658856014931, 62129658856015156, 62129658856015171, 62129658857279521, 62129658857279746, 62129658857279776, 62129658857280001, 62129658857280016, 62129658857340961, 62129658857341186, 62129658857341216, 62129658857341441, 62129658857341456, 62129658858262561, 62129658858262786, 62129658858262816, 62129658858263041, 62129658858263056, 62129658858385441, 62129658858385666, 62129658858385696, 62129658858385921, 62129658858385936, 62129658859307041, 62129658859307266, 62129658859307296, 62129658859307521, 62129658859307536, 62129658859368481, 62129658859368706, 62129658859368736, 62129658859368961, 62129658859368976]
def aWitness : List (Nat × Nat) := [(53,0),(48,0),(33,0),(53,1),(43,1),(38,1),(53,2),(53,3),(48,3),(23,2),(43,3),(43,2),(33,3),(14,2),(23,4),(38,3),(28,3),(38,2),(8,2),(17,4),(2,4),(51,1),(41,1),(36,1),(23,0),(23,3),(14,3),(8,3),(51,2),(51,3),(46,3),(21,3),(53,4),(53,5),(48,5),(21,2),(41,3),(41,2),(31,3),(12,3),(43,5),(43,4),(33,5),(12,2),(21,4),(36,3),(26,3),(36,2),(6,3),(38,5),(28,5),(38,4),(6,2),(16,4),(1,4),(50,1),(40,1),(35,1),(22,0),(22,3),(13,3),(7,3),(19,0),(19,3),(10,3),(4,3),(50,2),(50,3),(45,3),(20,3),(52,4),(52,5),(47,5),(18,3),(49,4),(49,5),(44,5),(20,2),(40,3),(40,2),(30,3),(11,3),(42,5),(42,4),(32,5),(9,3),(39,5),(39,4),(29,5),(11,2),(20,4),(35,3),(25,3),(35,2),(5,3),(37,5),(27,5),(37,4),(3,3),(34,5),(24,5),(34,4),(5,2),(15,4),(0,4)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem fCheck : check fMaps fReps fAxes aAxes 5 fWitness = true := by decide +kernel

end ShanDenseSearch.Fano13
