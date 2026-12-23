import Fano235Orbit
import FanoMRV
import ShanDenseFanoU4W8
namespace ShanDenseSearch.Fano2424
open ShanDenseSemantics

def seed : List Mask := aSeed 2 ++ fanoSeed
def axes : List Mask := (chooseTwo FLabels).filter (fun p => seed.all (linearPair p))
def options (p : Mask) : List Mask := ALabels.map (fun u => p ||| (1 <<< u))

def representatives : List (List Mask) := [[1536, 2304, 2560, 4608], [1536, 2304, 2560, 8448], [1536, 2304, 2560, 8704], [1536, 2304, 4608, 6144], [1536, 2304, 4608, 8448], [1536, 2304, 4608, 8704], [1536, 2304, 4608, 9216], [1536, 2304, 4608, 10240], [1536, 2304, 8448, 8704], [1536, 2304, 8448, 9216], [1536, 2304, 8448, 10240], [1536, 2304, 8704, 10240], [1536, 2560, 4608, 6144], [1536, 2560, 4608, 8704], [1536, 2560, 4608, 9216], [1536, 2560, 4608, 10240], [1536, 2560, 6144, 8448], [1536, 2560, 6144, 8704], [1536, 2560, 6144, 10240], [1536, 2560, 8448, 9216], [1536, 2560, 8448, 10240], [1536, 2560, 8704, 9216], [1536, 2560, 8704, 10240], [1536, 2560, 9216, 10240]]
def roots : List (List Mask) := [[2304, 8448, 1536, 2560], [2304, 8448, 1536, 4608], [2304, 8448, 1536, 8704], [2304, 8448, 1536, 9216], [2304, 8448, 1536, 6144], [2304, 8448, 1536, 10240], [2304, 8448, 2560, 4608], [2304, 8448, 2560, 8704], [2304, 8448, 2560, 9216], [2304, 8448, 2560, 6144], [2304, 8448, 2560, 10240], [2304, 8448, 4608, 8704], [2304, 8448, 4608, 9216], [2304, 8448, 4608, 6144], [2304, 8448, 4608, 10240], [2304, 8448, 8704, 9216], [2304, 8448, 8704, 6144], [2304, 8448, 8704, 10240], [2304, 8448, 9216, 6144], [2304, 8448, 9216, 10240], [2304, 8448, 6144, 10240], [2304, 1536, 2560, 4608], [2304, 1536, 2560, 8704], [2304, 1536, 2560, 9216], [2304, 1536, 2560, 6144], [2304, 1536, 2560, 10240], [2304, 1536, 4608, 8704], [2304, 1536, 4608, 9216], [2304, 1536, 4608, 6144], [2304, 1536, 4608, 10240], [2304, 1536, 8704, 9216], [2304, 1536, 8704, 6144], [2304, 1536, 8704, 10240], [2304, 1536, 9216, 6144], [2304, 1536, 9216, 10240], [2304, 1536, 6144, 10240], [2304, 2560, 4608, 8704], [2304, 2560, 4608, 9216], [2304, 2560, 4608, 6144], [2304, 2560, 4608, 10240], [2304, 2560, 8704, 9216], [2304, 2560, 8704, 6144], [2304, 2560, 8704, 10240], [2304, 2560, 9216, 6144], [2304, 2560, 9216, 10240], [2304, 2560, 6144, 10240], [2304, 4608, 8704, 9216], [2304, 4608, 8704, 6144], [2304, 4608, 8704, 10240], [2304, 4608, 9216, 6144], [2304, 4608, 9216, 10240], [2304, 4608, 6144, 10240], [2304, 8704, 9216, 6144], [2304, 8704, 9216, 10240], [2304, 8704, 6144, 10240], [2304, 9216, 6144, 10240], [8448, 1536, 2560, 4608], [8448, 1536, 2560, 8704], [8448, 1536, 2560, 9216], [8448, 1536, 2560, 6144], [8448, 1536, 2560, 10240], [8448, 1536, 4608, 8704], [8448, 1536, 4608, 9216], [8448, 1536, 4608, 6144], [8448, 1536, 4608, 10240], [8448, 1536, 8704, 9216], [8448, 1536, 8704, 6144], [8448, 1536, 8704, 10240], [8448, 1536, 9216, 6144], [8448, 1536, 9216, 10240], [8448, 1536, 6144, 10240], [8448, 2560, 4608, 8704], [8448, 2560, 4608, 9216], [8448, 2560, 4608, 6144], [8448, 2560, 4608, 10240], [8448, 2560, 8704, 9216], [8448, 2560, 8704, 6144], [8448, 2560, 8704, 10240], [8448, 2560, 9216, 6144], [8448, 2560, 9216, 10240], [8448, 2560, 6144, 10240], [8448, 4608, 8704, 9216], [8448, 4608, 8704, 6144], [8448, 4608, 8704, 10240], [8448, 4608, 9216, 6144], [8448, 4608, 9216, 10240], [8448, 4608, 6144, 10240], [8448, 8704, 9216, 6144], [8448, 8704, 9216, 10240], [8448, 8704, 6144, 10240], [8448, 9216, 6144, 10240], [1536, 2560, 4608, 8704], [1536, 2560, 4608, 9216], [1536, 2560, 4608, 6144], [1536, 2560, 4608, 10240], [1536, 2560, 8704, 9216], [1536, 2560, 8704, 6144], [1536, 2560, 8704, 10240], [1536, 2560, 9216, 6144], [1536, 2560, 9216, 10240], [1536, 2560, 6144, 10240], [1536, 4608, 8704, 9216], [1536, 4608, 8704, 6144], [1536, 4608, 8704, 10240], [1536, 4608, 9216, 6144], [1536, 4608, 9216, 10240], [1536, 4608, 6144, 10240], [1536, 8704, 9216, 6144], [1536, 8704, 9216, 10240], [1536, 8704, 6144, 10240], [1536, 9216, 6144, 10240], [2560, 4608, 8704, 9216], [2560, 4608, 8704, 6144], [2560, 4608, 8704, 10240], [2560, 4608, 9216, 6144], [2560, 4608, 9216, 10240], [2560, 4608, 6144, 10240], [2560, 8704, 9216, 6144], [2560, 8704, 9216, 10240], [2560, 8704, 6144, 10240], [2560, 9216, 6144, 10240], [4608, 8704, 9216, 6144], [4608, 8704, 9216, 10240], [4608, 8704, 6144, 10240], [4608, 9216, 6144, 10240], [8704, 9216, 6144, 10240]]

theorem roots_eq : Fano235.combinations 4 axes = roots := by decide +kernel
theorem axes_eq : axes = [2304,8448,1536,2560,4608,8704,9216,6144,10240] := by decide +kernel

theorem seed_fixed : ∀ p : Fin 6, (seed.map (fRename8 p)).isPerm seed = true := by decide +kernel

private def orbitOK (B : List Mask) : Bool :=
  (List.finRange 6).any fun p =>
    representatives.any fun R => ((B.map (fRename8 p)).isPerm R)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem root_orbit_cover : roots.all orbitOK = true := by decide +kernel

theorem orbit_of_root {B : List Mask} (h : B ∈ Fano235.combinations 4 axes) :
    ∃ (p : Fin 6) (R : List Mask), R ∈ representatives ∧ (B.map (fRename8 p)).Perm R := by
  rw [roots_eq] at h
  have hb := List.all_eq_true.mp root_orbit_cover B h
  obtain ⟨p,_,hr⟩ := List.any_eq_true.mp hb
  obtain ⟨R,hm,hp⟩ := List.any_eq_true.mp hr
  exact ⟨p,R,hm,List.isPerm_iff.mp hp⟩

theorem opts_commute : ∀ p : Fin 6, ∀ i : Fin 9,
  (options (axes[i.val]?.getD 0)).map (fRename8 p) =
    options (fRename8 p (axes[i.val]?.getD 0)) := by decide +kernel

theorem opts_commute_mem {a : Mask} (ha : a ∈ axes) (p : Fin 6) :
    (options a).map (fRename8 p) = options (fRename8 p a) := by
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp ha
  have ie : i < 9 := by simpa [axes_eq] using hi
  have get : axes[i]? = some a := List.getElem?_eq_some_iff.mpr ⟨hi,e⟩
  simpa [get] using opts_commute p ⟨i,ie⟩


def aOpts (a : Mask) : List Mask := FLabels.map (fun v => a ||| (1 <<< v))
def block (B : List Mask) (c : Mask) : Array (List Mask) :=
 (B.map options ++ (FanoMRV.aPairs.erase c).map aOpts).toArray
def Hits (B : List Mask) (c : Mask) (H : List Mask) : Prop :=
 ∀ (d : Nat) opts, (block B c)[d]? = some opts → ∃ t ∈ opts,t ∈ H
def FHits (B H : List Mask) : Prop := ∀ b ∈ B, ∃ t ∈ options b,t ∈ H
def AHits (c : Mask) (H : List Mask) : Prop := ∀ a ∈ FanoMRV.aPairs, a ≠ c → ∃ t ∈ aOpts a,t ∈ H

set_option maxHeartbeats 0 in
theorem a_options_invariant : ∀ p : Fin 6, ∀ i : Fin 15,
    ((aOpts (FanoMRV.aPairs[i.val]?.getD 0)).map (fRename8 p)).isPerm
      (aOpts (FanoMRV.aPairs[i.val]?.getD 0)) = true := by decide +kernel

theorem a_opts_perm {a : Mask} (ha : a ∈ FanoMRV.aPairs) (p : Fin 6) :
    ((aOpts a).map (fRename8 p)).Perm (aOpts a) := by
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp ha
  have ilt : i < 15 := by simpa [FanoMRV.aPairs] using hi
  have get : FanoMRV.aPairs[i]? = some a := List.getElem?_eq_some_iff.mpr ⟨hi,e⟩
  exact List.isPerm_iff.mp (by simpa [get] using a_options_invariant p ⟨i,ilt⟩)

theorem transport_both {B R H : List Mask} {p : Fin 6} {c : Mask}
    (hb : B ⊆ axes) (perm : (B.map (fRename8 p)).Perm R)
    (fh : FHits B H) (ah : AHits c H) : Hits R c (H.map (fRename8 p)) := by
  intro d opts hd
  change ((R.map options ++ (FanoMRV.aPairs.erase c).map aOpts).toArray)[d]? = _ at hd
  have hd' : (R.map options ++ (FanoMRV.aPairs.erase c).map aOpts)[d]? = some opts := by simpa using hd
  obtain ⟨ix,eq⟩ := List.getElem?_eq_some_iff.mp hd'
  have hm := eq ▸ List.getElem_mem ix
  rcases List.mem_append.mp hm with hF|hA
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hF
    obtain ⟨b,hb',e⟩ := List.mem_map.mp (perm.mem_iff.mpr hr)
    obtain ⟨t,ht,hh⟩ := fh b hb'
    exact ⟨_,by rw [← e,← opts_commute_mem (hb hb') p]; exact List.mem_map.mpr ⟨t,ht,rfl⟩,
      List.mem_map.mpr ⟨t,hh,rfl⟩⟩
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hA
    have haN : FanoMRV.aPairs.Nodup := by decide +kernel
    have ha' := (List.Nodup.mem_erase_iff haN).mp ha
    obtain ⟨t,ht,hh⟩ := ah a ha'.2 ha'.1
    exact ⟨_,(a_opts_perm ha'.2 p).mem_iff.mp (List.mem_map.mpr ⟨t,ht,rfl⟩),
      List.mem_map.mpr ⟨t,hh,rfl⟩⟩

theorem excluded_of_normalized {m w : Nat} {H E B : List Mask} {cap : Mask}
    (h : FanoSemanticRow m 2 w H E)
    (hB : B ∈ Fano235.combinations 4 axes) (hb : B ⊆ axes)
    (hcap : cap = 9 ∨ cap = 65) (fh : FHits B H) (ah : AHits cap H)
    (hc : ∀ R ∈ representatives, ∀ c, c = 9 ∨ c = 65 → ∀ {H : List Mask},
       Coherent 4 H → Hits R c H → seed ⊆ H → False) : False := by
  obtain ⟨p,R,hr,hp⟩ := orbit_of_root hB
  let g := fRename8 p
  have newRow : FanoSemanticRow m 2 w (H.map g) (E.map g) :=
    h.renameRow (fPerm8 p) (fPerm8_inj p) (fPerm8_surj p)
      (fPerm8_side p) (List.isPerm_iff.mp (seed_fixed p))
  have coh := coherent_of_semantics newRow.triples newRow.linear newRow.noFour newRow.residue
  have sub : seed ⊆ H.map g := fun t ht => newRow.perm.mem_iff.mp (List.mem_append_left _ ht)
  exact hc R hr cap hcap coh (transport_both hb hp fh ah) sub
#print axioms excluded_of_normalized
end ShanDenseSearch.Fano2424
