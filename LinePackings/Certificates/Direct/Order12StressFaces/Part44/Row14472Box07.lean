module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14472Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14472Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14472 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14472_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14472Pattern row14472Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box14472_7_start : Option (Grid 12) := box14472_7_startRows.map Grid.ofRows
private theorem box14472_7_start_eq : (some (angleStart row14472Pattern row14472Cuts (207482242207841, 207851678114774))) = box14472_7_start := by decide +kernel

private def box14472_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_7_start.bind (run row14472Orientation.signs 10 0x21303210b0974081b04121303210b197a0938673))).map Grid.toRows)
private def box14472_7_gram0_run0 : Option (Grid 12) := box14472_7_gram0_run0Rows.map Grid.ofRows
private theorem box14472_7_gram0_run0_eq : (box14472_7_start.bind (run row14472Orientation.signs 10 0x21303210b0974081b04121303210b197a0938673)) = box14472_7_gram0_run0 := by decide +kernel

private theorem box14472_7_gram0_run : box14472_7_start.bind (run row14472Orientation.signs 10 0x21303210b0974081b04121303210b197a0938673) = box14472_7_gram0_run0 :=
  box14472_7_gram0_run0_eq

private def box14472_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_7_gram0_run0 0 0 3 4 (83457809665654) false).map Grid.toRows)
private def box14472_7_gram0_left : Option (Grid 12) := box14472_7_gram0_leftRows.map Grid.ofRows
private theorem box14472_7_gram0_left_eq : splitChild? row14472Orientation.signs box14472_7_gram0_run0 0 0 3 4 (83457809665654) false = box14472_7_gram0_left := by decide +kernel

private def box14472_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_7_gram0_run0 0 0 3 4 (83457809665654) true).map Grid.toRows)
private def box14472_7_gram0_right : Option (Grid 12) := box14472_7_gram0_rightRows.map Grid.ofRows
private theorem box14472_7_gram0_right_eq : splitChild? row14472Orientation.signs box14472_7_gram0_run0 0 0 3 4 (83457809665654) true = box14472_7_gram0_right := by decide +kernel

private def box14472_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_7_gram0_left.bind (run row14472Orientation.signs 22 0xa0946084408184906480421086a98193a84391439043804343814081a2318490a1948193914390438043a341))).map Grid.toRows)
private def box14472_7_gram1_run0 : Option (Grid 12) := box14472_7_gram1_run0Rows.map Grid.ofRows
private theorem box14472_7_gram1_run0_eq : (box14472_7_gram0_left.bind (run row14472Orientation.signs 22 0xa0946084408184906480421086a98193a84391439043804343814081a2318490a1948193914390438043a341)) = box14472_7_gram1_run0 := by decide +kernel

private theorem box14472_7_gram1_run : box14472_7_gram0_left.bind (run row14472Orientation.signs 22 0xa0946084408184906480421086a98193a84391439043804343814081a2318490a1948193914390438043a341) = box14472_7_gram1_run0 :=
  box14472_7_gram1_run0_eq

private def box14472_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_7_gram1_run0 0 0 7 9 (50140251992321) false).map Grid.toRows)
private def box14472_7_gram1_left : Option (Grid 12) := box14472_7_gram1_leftRows.map Grid.ofRows
private theorem box14472_7_gram1_left_eq : splitChild? row14472Orientation.signs box14472_7_gram1_run0 0 0 7 9 (50140251992321) false = box14472_7_gram1_left := by decide +kernel

private def box14472_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_7_gram1_run0 0 0 7 9 (50140251992321) true).map Grid.toRows)
private def box14472_7_gram1_right : Option (Grid 12) := box14472_7_gram1_rightRows.map Grid.ofRows
private theorem box14472_7_gram1_right_eq : splitChild? row14472Orientation.signs box14472_7_gram1_run0 0 0 7 9 (50140251992321) true = box14472_7_gram1_right := by decide +kernel

private def box14472_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_7_gram1_left.bind (run row14472Orientation.signs 6 0xa062a231324042b0b0977093))).map Grid.toRows)
private def box14472_7_gram2_run0 : Option (Grid 12) := box14472_7_gram2_run0Rows.map Grid.ofRows
private theorem box14472_7_gram2_run0_eq : (box14472_7_gram1_left.bind (run row14472Orientation.signs 6 0xa062a231324042b0b0977093)) = box14472_7_gram2_run0 := by decide +kernel

private theorem box14472_7_gram2_run : box14472_7_gram1_left.bind (run row14472Orientation.signs 6 0xa062a231324042b0b0977093) = box14472_7_gram2_run0 :=
  box14472_7_gram2_run0_eq

def box14472_7_gram2 : Tree 12 := .close 6 0xa062a231324042b0b0977093
private theorem box14472_7_gram2_checked : box14472_7_gram2.checkToFrom row14472Orientation.signs (fun _ => false) box14472_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box14472_7_gram2_run (by decide +kernel)

private def box14472_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_7_gram1_right.bind (run row14472Orientation.signs 10 0xa0626081a231324042a661846480618086b78793))).map Grid.toRows)
private def box14472_7_gram3_run0 : Option (Grid 12) := box14472_7_gram3_run0Rows.map Grid.ofRows
private theorem box14472_7_gram3_run0_eq : (box14472_7_gram1_right.bind (run row14472Orientation.signs 10 0xa0626081a231324042a661846480618086b78793)) = box14472_7_gram3_run0 := by decide +kernel

private theorem box14472_7_gram3_run : box14472_7_gram1_right.bind (run row14472Orientation.signs 10 0xa0626081a231324042a661846480618086b78793) = box14472_7_gram3_run0 :=
  box14472_7_gram3_run0_eq

def box14472_7_gram3 : Tree 12 := .close 10 0xa0626081a231324042a661846480618086b78793
private theorem box14472_7_gram3_checked : box14472_7_gram3.checkToFrom row14472Orientation.signs (fun _ => false) box14472_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box14472_7_gram3_run (by decide +kernel)

def box14472_7_gram1 : Tree 12 := .split 22 0xa0946084408184906480421086a98193a84391439043804343814081a2318490a1948193914390438043a341 7 9 (50140251992321) box14472_7_gram2 box14472_7_gram3
private theorem box14472_7_gram1_checked : box14472_7_gram1.checkToFrom row14472Orientation.signs (fun _ => false) box14472_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box14472_7_gram1_run box14472_7_gram1_left_eq box14472_7_gram1_right_eq box14472_7_gram2_checked box14472_7_gram3_checked

private def box14472_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_7_gram0_right.bind (run row14472Orientation.signs 30 0x408181939143804384904310408181939143804384904310408181939143804384904310408184908193914380434310403143104031431040314310))).map Grid.toRows)
private def box14472_7_gram4_run0 : Option (Grid 12) := box14472_7_gram4_run0Rows.map Grid.ofRows
private theorem box14472_7_gram4_run0_eq : (box14472_7_gram0_right.bind (run row14472Orientation.signs 30 0x408181939143804384904310408181939143804384904310408181939143804384904310408184908193914380434310403143104031431040314310)) = box14472_7_gram4_run0 := by decide +kernel

private theorem box14472_7_gram4_run : box14472_7_gram0_right.bind (run row14472Orientation.signs 30 0x408181939143804384904310408181939143804384904310408181939143804384904310408184908193914380434310403143104031431040314310) = box14472_7_gram4_run0 :=
  box14472_7_gram4_run0_eq

private def box14472_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_7_gram4_run0 0 0 7 9 (50140251992321) false).map Grid.toRows)
private def box14472_7_gram4_left : Option (Grid 12) := box14472_7_gram4_leftRows.map Grid.ofRows
private theorem box14472_7_gram4_left_eq : splitChild? row14472Orientation.signs box14472_7_gram4_run0 0 0 7 9 (50140251992321) false = box14472_7_gram4_left := by decide +kernel

private def box14472_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_7_gram4_run0 0 0 7 9 (50140251992321) true).map Grid.toRows)
private def box14472_7_gram4_right : Option (Grid 12) := box14472_7_gram4_rightRows.map Grid.ofRows
private theorem box14472_7_gram4_right_eq : splitChild? row14472Orientation.signs box14472_7_gram4_run0 0 0 7 9 (50140251992321) true = box14472_7_gram4_right := by decide +kernel

private def box14472_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_7_gram4_left.bind (run row14472Orientation.signs 23 0xa062a23121303210a094608421a332404310408142b0421086a9b097a394a194819370939173a843914380434310))).map Grid.toRows)
private def box14472_7_gram5_run0 : Option (Grid 12) := box14472_7_gram5_run0Rows.map Grid.ofRows
private theorem box14472_7_gram5_run0_eq : (box14472_7_gram4_left.bind (run row14472Orientation.signs 23 0xa062a23121303210a094608421a332404310408142b0421086a9b097a394a194819370939173a843914380434310)) = box14472_7_gram5_run0 := by decide +kernel

private theorem box14472_7_gram5_run : box14472_7_gram4_left.bind (run row14472Orientation.signs 23 0xa062a23121303210a094608421a332404310408142b0421086a9b097a394a194819370939173a843914380434310) = box14472_7_gram5_run0 :=
  box14472_7_gram5_run0_eq

def box14472_7_gram5 : Tree 12 := .close 23 0xa062a23121303210a094608421a332404310408142b0421086a9b097a394a194819370939173a843914380434310
private theorem box14472_7_gram5_checked : box14472_7_gram5.checkToFrom row14472Orientation.signs (fun _ => false) box14472_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box14472_7_gram5_run (by decide +kernel)

private def box14472_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_7_gram4_right.bind (run row14472Orientation.signs 18 0x864064a9869796a46084648064a996a486a4a843648086a986b7b697a3948793a843b840))).map Grid.toRows)
private def box14472_7_gram6_run0 : Option (Grid 12) := box14472_7_gram6_run0Rows.map Grid.ofRows
private theorem box14472_7_gram6_run0_eq : (box14472_7_gram4_right.bind (run row14472Orientation.signs 18 0x864064a9869796a46084648064a996a486a4a843648086a986b7b697a3948793a843b840)) = box14472_7_gram6_run0 := by decide +kernel

private theorem box14472_7_gram6_run : box14472_7_gram4_right.bind (run row14472Orientation.signs 18 0x864064a9869796a46084648064a996a486a4a843648086a986b7b697a3948793a843b840) = box14472_7_gram6_run0 :=
  box14472_7_gram6_run0_eq

def box14472_7_gram6 : Tree 12 := .close 18 0x864064a9869796a46084648064a996a486a4a843648086a986b7b697a3948793a843b840
private theorem box14472_7_gram6_checked : box14472_7_gram6.checkToFrom row14472Orientation.signs (fun _ => false) box14472_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box14472_7_gram6_run (by decide +kernel)

def box14472_7_gram4 : Tree 12 := .split 30 0x408181939143804384904310408181939143804384904310408181939143804384904310408184908193914380434310403143104031431040314310 7 9 (50140251992321) box14472_7_gram5 box14472_7_gram6
private theorem box14472_7_gram4_checked : box14472_7_gram4.checkToFrom row14472Orientation.signs (fun _ => false) box14472_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box14472_7_gram4_run box14472_7_gram4_left_eq box14472_7_gram4_right_eq box14472_7_gram5_checked box14472_7_gram6_checked

def box14472_7_gram0 : Tree 12 := .split 10 0x21303210b0974081b04121303210b197a0938673 3 4 (83457809665654) box14472_7_gram1 box14472_7_gram4
private theorem box14472_7_gram0_checked : box14472_7_gram0.checkToFrom row14472Orientation.signs (fun _ => false) box14472_7_start = true :=
  Tree.checkToFrom_split_eq box14472_7_gram0_run box14472_7_gram0_left_eq box14472_7_gram0_right_eq box14472_7_gram1_checked box14472_7_gram4_checked

def box14472_7 : CoherenceTree 12 := .box box14472_7_gram0

theorem box14472_7_checked : box14472_7.withAngles row14472Pattern row14472Orientation.signs row14472Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14472Pattern) (s := row14472Orientation.signs) (cuts := row14472Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box14472_7_gram0)
    box14472_7_start_eq box14472_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
