import Fano2423OrbitRoots
import Orbit0
import Orbit1
import Orbit2
import Orbit3
import Orbit4
import Orbit5
import Orbit6
import Orbit7
import Orbit8
import Orbit9
import Orbit10
import Orbit11
import Orbit12
import Orbit13
import Orbit14
import Orbit15
import Orbit16
import Orbit17
import Orbit18
import Orbit19
import Orbit20
import Orbit21
import Orbit22
import Orbit23
import Orbit24
import Orbit25
import Orbit26
import Orbit27
import Orbit28
import Orbit29
import Orbit30
import Orbit31
import Orbit32
import Orbit33
import Orbit34
import Orbit35
import Orbit36
import Orbit37
import Orbit38
import Orbit39
import Orbit40
import Orbit41
import Orbit42
import Orbit43
import Orbit44
import Orbit45
import Orbit46
import Orbit47
import Orbit48
import Orbit49
import Orbit50
import Orbit51
import Orbit52
import Orbit53
import Orbit54
import Orbit55
import Orbit56
import Orbit57
import Orbit58
import Orbit59
import Orbit60
import Orbit61
import Orbit62
import Orbit63
import Orbit64
import Orbit65
import Orbit66
import Orbit67
import Orbit68
import Orbit69
import Orbit70
import Orbit71
import Orbit72
import Orbit73
import Orbit74
import Orbit75
import Orbit76
import Orbit77
import Orbit78
import Orbit79
import Orbit80
import Orbit81
import Orbit82
import Orbit83
namespace ShanDenseSearch.Fano2423Orbit
open ShanDenseSemantics

def Covered : List (Mask × Mask × Mask) → Prop
  | [] => True
  | (p,q,r) :: more => (∃ ws, checkRow p q r ws = true) ∧ Covered more

set_option maxRecDepth 10000 in
theorem roots_covered : Covered orbitRoots :=
    ⟨⟨cert0, verified0⟩,
    ⟨⟨cert1, verified1⟩,
    ⟨⟨cert2, verified2⟩,
    ⟨⟨cert3, verified3⟩,
    ⟨⟨cert4, verified4⟩,
    ⟨⟨cert5, verified5⟩,
    ⟨⟨cert6, verified6⟩,
    ⟨⟨cert7, verified7⟩,
    ⟨⟨cert8, verified8⟩,
    ⟨⟨cert9, verified9⟩,
    ⟨⟨cert10, verified10⟩,
    ⟨⟨cert11, verified11⟩,
    ⟨⟨cert12, verified12⟩,
    ⟨⟨cert13, verified13⟩,
    ⟨⟨cert14, verified14⟩,
    ⟨⟨cert15, verified15⟩,
    ⟨⟨cert16, verified16⟩,
    ⟨⟨cert17, verified17⟩,
    ⟨⟨cert18, verified18⟩,
    ⟨⟨cert19, verified19⟩,
    ⟨⟨cert20, verified20⟩,
    ⟨⟨cert21, verified21⟩,
    ⟨⟨cert22, verified22⟩,
    ⟨⟨cert23, verified23⟩,
    ⟨⟨cert24, verified24⟩,
    ⟨⟨cert25, verified25⟩,
    ⟨⟨cert26, verified26⟩,
    ⟨⟨cert27, verified27⟩,
    ⟨⟨cert28, verified28⟩,
    ⟨⟨cert29, verified29⟩,
    ⟨⟨cert30, verified30⟩,
    ⟨⟨cert31, verified31⟩,
    ⟨⟨cert32, verified32⟩,
    ⟨⟨cert33, verified33⟩,
    ⟨⟨cert34, verified34⟩,
    ⟨⟨cert35, verified35⟩,
    ⟨⟨cert36, verified36⟩,
    ⟨⟨cert37, verified37⟩,
    ⟨⟨cert38, verified38⟩,
    ⟨⟨cert39, verified39⟩,
    ⟨⟨cert40, verified40⟩,
    ⟨⟨cert41, verified41⟩,
    ⟨⟨cert42, verified42⟩,
    ⟨⟨cert43, verified43⟩,
    ⟨⟨cert44, verified44⟩,
    ⟨⟨cert45, verified45⟩,
    ⟨⟨cert46, verified46⟩,
    ⟨⟨cert47, verified47⟩,
    ⟨⟨cert48, verified48⟩,
    ⟨⟨cert49, verified49⟩,
    ⟨⟨cert50, verified50⟩,
    ⟨⟨cert51, verified51⟩,
    ⟨⟨cert52, verified52⟩,
    ⟨⟨cert53, verified53⟩,
    ⟨⟨cert54, verified54⟩,
    ⟨⟨cert55, verified55⟩,
    ⟨⟨cert56, verified56⟩,
    ⟨⟨cert57, verified57⟩,
    ⟨⟨cert58, verified58⟩,
    ⟨⟨cert59, verified59⟩,
    ⟨⟨cert60, verified60⟩,
    ⟨⟨cert61, verified61⟩,
    ⟨⟨cert62, verified62⟩,
    ⟨⟨cert63, verified63⟩,
    ⟨⟨cert64, verified64⟩,
    ⟨⟨cert65, verified65⟩,
    ⟨⟨cert66, verified66⟩,
    ⟨⟨cert67, verified67⟩,
    ⟨⟨cert68, verified68⟩,
    ⟨⟨cert69, verified69⟩,
    ⟨⟨cert70, verified70⟩,
    ⟨⟨cert71, verified71⟩,
    ⟨⟨cert72, verified72⟩,
    ⟨⟨cert73, verified73⟩,
    ⟨⟨cert74, verified74⟩,
    ⟨⟨cert75, verified75⟩,
    ⟨⟨cert76, verified76⟩,
    ⟨⟨cert77, verified77⟩,
    ⟨⟨cert78, verified78⟩,
    ⟨⟨cert79, verified79⟩,
    ⟨⟨cert80, verified80⟩,
    ⟨⟨cert81, verified81⟩,
    ⟨⟨cert82, verified82⟩,
    ⟨⟨cert83, verified83⟩,
    True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem check_of_covered {L : List (Mask × Mask × Mask)}
    (h : Covered L) {p q r : Mask} (hp : (p,q,r) ∈ L) :
    ∃ ws, checkRow p q r ws = true := by
  induction L with
  | nil => simp at hp
  | cons root tail ih =>
    rcases root with ⟨p',q',r'⟩
    rcases List.mem_cons.mp hp with eq | ht
    · cases eq
      exact h.1
    · exact ih h.2 ht

theorem orbitAll_sound {p q r : Mask} {F : List Mask}
    (hp : (p,q,r) ∈ chooseThree pairAxes) (hF : F ∈ prefixes p q r) :
    ∃ n rep : Nat, Function.Injective (decode n) ∧ Function.Surjective (decode n) ∧
      (∀ i, (decode n i).val < 7 ↔ i.val < 7) ∧
      ((seed.map (renameMask (decode n))).Perm seed) ∧
      ((F.map (renameMask (decode n))).Perm (representatives[rep]?.getD [])) := by
  rw [orbitRoots_complete] at hp
  obtain ⟨ws,v⟩ := check_of_covered roots_covered hp
  exact checkRow_sound v hF

#print axioms orbitAll_sound
end ShanDenseSearch.Fano2423Orbit
