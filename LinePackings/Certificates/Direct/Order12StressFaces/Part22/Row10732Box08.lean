module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10732Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10732Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10732 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10732_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10732Pattern row10732Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box10732_8_start : Option (Grid 12) := box10732_8_startRows.map Grid.ofRows
private theorem box10732_8_start_eq : (some (angleStart row10732Pattern row10732Cuts (206743370393976, 207112806300908))) = box10732_8_start := by decide +kernel

private def box10732_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_8_start.bind (run row10732Orientation.signs 11 0x3210439893844398a986b19443919371904140314380))).map Grid.toRows)
private def box10732_8_gram0_run0 : Option (Grid 12) := box10732_8_gram0_run0Rows.map Grid.ofRows
private theorem box10732_8_gram0_run0_eq : (box10732_8_start.bind (run row10732Orientation.signs 11 0x3210439893844398a986b19443919371904140314380)) = box10732_8_gram0_run0 := by decide +kernel

private theorem box10732_8_gram0_run : box10732_8_start.bind (run row10732Orientation.signs 11 0x3210439893844398a986b19443919371904140314380) = box10732_8_gram0_run0 :=
  box10732_8_gram0_run0_eq

private def box10732_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_8_gram0_run0 0 0 5 10 (103232248261180) false).map Grid.toRows)
private def box10732_8_gram0_left : Option (Grid 12) := box10732_8_gram0_leftRows.map Grid.ofRows
private theorem box10732_8_gram0_left_eq : splitChild? row10732Orientation.signs box10732_8_gram0_run0 0 0 5 10 (103232248261180) false = box10732_8_gram0_left := by decide +kernel

private def box10732_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_8_gram0_run0 0 0 5 10 (103232248261180) true).map Grid.toRows)
private def box10732_8_gram0_right : Option (Grid 12) := box10732_8_gram0_rightRows.map Grid.ofRows
private theorem box10732_8_gram0_right_eq : splitChild? row10732Orientation.signs box10732_8_gram0_run0 0 0 5 10 (103232248261180) true = box10732_8_gram0_right := by decide +kernel

private def box10732_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_8_gram0_left.bind (run row10732Orientation.signs 11 0x4398a384938490848793403143989384439842a59384))).map Grid.toRows)
private def box10732_8_gram1_run0 : Option (Grid 12) := box10732_8_gram1_run0Rows.map Grid.ofRows
private theorem box10732_8_gram1_run0_eq : (box10732_8_gram0_left.bind (run row10732Orientation.signs 11 0x4398a384938490848793403143989384439842a59384)) = box10732_8_gram1_run0 := by decide +kernel

private theorem box10732_8_gram1_run : box10732_8_gram0_left.bind (run row10732Orientation.signs 11 0x4398a384938490848793403143989384439842a59384) = box10732_8_gram1_run0 :=
  box10732_8_gram1_run0_eq

private def box10732_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_8_gram1_run0 0 0 9 10 (129366020148848) false).map Grid.toRows)
private def box10732_8_gram1_left : Option (Grid 12) := box10732_8_gram1_leftRows.map Grid.ofRows
private theorem box10732_8_gram1_left_eq : splitChild? row10732Orientation.signs box10732_8_gram1_run0 0 0 9 10 (129366020148848) false = box10732_8_gram1_left := by decide +kernel

private def box10732_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_8_gram1_run0 0 0 9 10 (129366020148848) true).map Grid.toRows)
private def box10732_8_gram1_right : Option (Grid 12) := box10732_8_gram1_rightRows.map Grid.ofRows
private theorem box10732_8_gram1_right_eq : splitChild? row10732Orientation.signs box10732_8_gram1_run0 0 0 9 10 (129366020148848) true = box10732_8_gram1_right := by decide +kernel

private def box10732_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_8_gram1_left.bind (run row10732Orientation.signs 22 0x829542a08540a054a042504242a0a086a04242a060a8a042a04142a0a197a042a791a041a197429664a992a6))).map Grid.toRows)
private def box10732_8_gram2_run0 : Option (Grid 12) := box10732_8_gram2_run0Rows.map Grid.ofRows
private theorem box10732_8_gram2_run0_eq : (box10732_8_gram1_left.bind (run row10732Orientation.signs 22 0x829542a08540a054a042504242a0a086a04242a060a8a042a04142a0a197a042a791a041a197429664a992a6)) = box10732_8_gram2_run0 := by decide +kernel

private theorem box10732_8_gram2_run : box10732_8_gram1_left.bind (run row10732Orientation.signs 22 0x829542a08540a054a042504242a0a086a04242a060a8a042a04142a0a197a042a791a041a197429664a992a6) = box10732_8_gram2_run0 :=
  box10732_8_gram2_run0_eq

private def box10732_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_8_gram2_run0 0 0 5 10 (62731641329636) false).map Grid.toRows)
private def box10732_8_gram2_left : Option (Grid 12) := box10732_8_gram2_leftRows.map Grid.ofRows
private theorem box10732_8_gram2_left_eq : splitChild? row10732Orientation.signs box10732_8_gram2_run0 0 0 5 10 (62731641329636) false = box10732_8_gram2_left := by decide +kernel

private def box10732_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_8_gram2_run0 0 0 5 10 (62731641329636) true).map Grid.toRows)
private def box10732_8_gram2_right : Option (Grid 12) := box10732_8_gram2_rightRows.map Grid.ofRows
private theorem box10732_8_gram2_right_eq : splitChild? row10732Orientation.signs box10732_8_gram2_run0 0 0 5 10 (62731641329636) true = box10732_8_gram2_right := by decide +kernel

private def box10732_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_8_gram2_left.bind (run row10732Orientation.signs 4 0x9052504250a842a5))).map Grid.toRows)
private def box10732_8_gram3_run0 : Option (Grid 12) := box10732_8_gram3_run0Rows.map Grid.ofRows
private theorem box10732_8_gram3_run0_eq : (box10732_8_gram2_left.bind (run row10732Orientation.signs 4 0x9052504250a842a5)) = box10732_8_gram3_run0 := by decide +kernel

private theorem box10732_8_gram3_run : box10732_8_gram2_left.bind (run row10732Orientation.signs 4 0x9052504250a842a5) = box10732_8_gram3_run0 :=
  box10732_8_gram3_run0_eq

def box10732_8_gram3 : Tree 12 := .close 4 0x9052504250a842a5
private theorem box10732_8_gram3_checked : box10732_8_gram3.checkToFrom row10732Orientation.signs (fun _ => false) box10732_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box10732_8_gram3_run (by decide +kernel)

private def box10732_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_8_gram2_right.bind (run row10732Orientation.signs 7 0xa82082a9a2868295928482a082a5))).map Grid.toRows)
private def box10732_8_gram4_run0 : Option (Grid 12) := box10732_8_gram4_run0Rows.map Grid.ofRows
private theorem box10732_8_gram4_run0_eq : (box10732_8_gram2_right.bind (run row10732Orientation.signs 7 0xa82082a9a2868295928482a082a5)) = box10732_8_gram4_run0 := by decide +kernel

private theorem box10732_8_gram4_run : box10732_8_gram2_right.bind (run row10732Orientation.signs 7 0xa82082a9a2868295928482a082a5) = box10732_8_gram4_run0 :=
  box10732_8_gram4_run0_eq

def box10732_8_gram4 : Tree 12 := .close 7 0xa82082a9a2868295928482a082a5
private theorem box10732_8_gram4_checked : box10732_8_gram4.checkToFrom row10732Orientation.signs (fun _ => false) box10732_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box10732_8_gram4_run (by decide +kernel)

def box10732_8_gram2 : Tree 12 := .split 22 0x829542a08540a054a042504242a0a086a04242a060a8a042a04142a0a197a042a791a041a197429664a992a6 5 10 (62731641329636) box10732_8_gram3 box10732_8_gram4
private theorem box10732_8_gram2_checked : box10732_8_gram2.checkToFrom row10732Orientation.signs (fun _ => false) box10732_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box10732_8_gram2_run box10732_8_gram2_left_eq box10732_8_gram2_right_eq box10732_8_gram3_checked box10732_8_gram4_checked

private def box10732_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_8_gram1_right.bind (run row10732Orientation.signs 7 0x74a67483648087a6a093a7b9a394))).map Grid.toRows)
private def box10732_8_gram5_run0 : Option (Grid 12) := box10732_8_gram5_run0Rows.map Grid.ofRows
private theorem box10732_8_gram5_run0_eq : (box10732_8_gram1_right.bind (run row10732Orientation.signs 7 0x74a67483648087a6a093a7b9a394)) = box10732_8_gram5_run0 := by decide +kernel

private theorem box10732_8_gram5_run : box10732_8_gram1_right.bind (run row10732Orientation.signs 7 0x74a67483648087a6a093a7b9a394) = box10732_8_gram5_run0 :=
  box10732_8_gram5_run0_eq

private def box10732_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_8_gram5_run0 0 0 5 10 (62731641329636) false).map Grid.toRows)
private def box10732_8_gram5_left : Option (Grid 12) := box10732_8_gram5_leftRows.map Grid.ofRows
private theorem box10732_8_gram5_left_eq : splitChild? row10732Orientation.signs box10732_8_gram5_run0 0 0 5 10 (62731641329636) false = box10732_8_gram5_left := by decide +kernel

private def box10732_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_8_gram5_run0 0 0 5 10 (62731641329636) true).map Grid.toRows)
private def box10732_8_gram5_right : Option (Grid 12) := box10732_8_gram5_rightRows.map Grid.ofRows
private theorem box10732_8_gram5_right_eq : splitChild? row10732Orientation.signs box10732_8_gram5_run0 0 0 5 10 (62731641329636) true = box10732_8_gram5_right := by decide +kernel

private def box10732_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_8_gram5_left.bind (run row10732Orientation.signs 12 0x43104098809490629231213060a8a0545042324042a5a052))).map Grid.toRows)
private def box10732_8_gram6_run0 : Option (Grid 12) := box10732_8_gram6_run0Rows.map Grid.ofRows
private theorem box10732_8_gram6_run0_eq : (box10732_8_gram5_left.bind (run row10732Orientation.signs 12 0x43104098809490629231213060a8a0545042324042a5a052)) = box10732_8_gram6_run0 := by decide +kernel

private theorem box10732_8_gram6_run : box10732_8_gram5_left.bind (run row10732Orientation.signs 12 0x43104098809490629231213060a8a0545042324042a5a052) = box10732_8_gram6_run0 :=
  box10732_8_gram6_run0_eq

def box10732_8_gram6 : Tree 12 := .close 12 0x43104098809490629231213060a8a0545042324042a5a052
private theorem box10732_8_gram6_checked : box10732_8_gram6.checkToFrom row10732Orientation.signs (fun _ => false) box10732_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box10732_8_gram6_run (by decide +kernel)

private def box10732_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_8_gram5_right.bind (run row10732Orientation.signs 31 0x20a8a0968295a094a093a0b290b2b0a29062a952b041a041403185a960a84398b197a197938797a687a6a296b9a5b4a5b2a592a5a894a794a394a954a054))).map Grid.toRows)
private def box10732_8_gram7_run0 : Option (Grid 12) := box10732_8_gram7_run0Rows.map Grid.ofRows
private theorem box10732_8_gram7_run0_eq : (box10732_8_gram5_right.bind (run row10732Orientation.signs 31 0x20a8a0968295a094a093a0b290b2b0a29062a952b041a041403185a960a84398b197a197938797a687a6a296b9a5b4a5b2a592a5a894a794a394a954a054)) = box10732_8_gram7_run0 := by decide +kernel

private theorem box10732_8_gram7_run : box10732_8_gram5_right.bind (run row10732Orientation.signs 31 0x20a8a0968295a094a093a0b290b2b0a29062a952b041a041403185a960a84398b197a197938797a687a6a296b9a5b4a5b2a592a5a894a794a394a954a054) = box10732_8_gram7_run0 :=
  box10732_8_gram7_run0_eq

def box10732_8_gram7 : Tree 12 := .close 31 0x20a8a0968295a094a093a0b290b2b0a29062a952b041a041403185a960a84398b197a197938797a687a6a296b9a5b4a5b2a592a5a894a794a394a954a054
private theorem box10732_8_gram7_checked : box10732_8_gram7.checkToFrom row10732Orientation.signs (fun _ => false) box10732_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box10732_8_gram7_run (by decide +kernel)

def box10732_8_gram5 : Tree 12 := .split 7 0x74a67483648087a6a093a7b9a394 5 10 (62731641329636) box10732_8_gram6 box10732_8_gram7
private theorem box10732_8_gram5_checked : box10732_8_gram5.checkToFrom row10732Orientation.signs (fun _ => false) box10732_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box10732_8_gram5_run box10732_8_gram5_left_eq box10732_8_gram5_right_eq box10732_8_gram6_checked box10732_8_gram7_checked

def box10732_8_gram1 : Tree 12 := .split 11 0x4398a384938490848793403143989384439842a59384 9 10 (129366020148848) box10732_8_gram2 box10732_8_gram5
private theorem box10732_8_gram1_checked : box10732_8_gram1.checkToFrom row10732Orientation.signs (fun _ => false) box10732_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box10732_8_gram1_run box10732_8_gram1_left_eq box10732_8_gram1_right_eq box10732_8_gram2_checked box10732_8_gram5_checked

private def box10732_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_8_gram0_right.bind (run row10732Orientation.signs 21 0x806282a082a960a88295a954a0428241a0418540214054baa1974296a2b564a592a542a5a765a9544031))).map Grid.toRows)
private def box10732_8_gram8_run0 : Option (Grid 12) := box10732_8_gram8_run0Rows.map Grid.ofRows
private theorem box10732_8_gram8_run0_eq : (box10732_8_gram0_right.bind (run row10732Orientation.signs 21 0x806282a082a960a88295a954a0428241a0418540214054baa1974296a2b564a592a542a5a765a9544031)) = box10732_8_gram8_run0 := by decide +kernel

private theorem box10732_8_gram8_run : box10732_8_gram0_right.bind (run row10732Orientation.signs 21 0x806282a082a960a88295a954a0428241a0418540214054baa1974296a2b564a592a542a5a765a9544031) = box10732_8_gram8_run0 :=
  box10732_8_gram8_run0_eq

def box10732_8_gram8 : Tree 12 := .close 21 0x806282a082a960a88295a954a0428241a0418540214054baa1974296a2b564a592a542a5a765a9544031
private theorem box10732_8_gram8_checked : box10732_8_gram8.checkToFrom row10732Orientation.signs (fun _ => false) box10732_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box10732_8_gram8_run (by decide +kernel)

def box10732_8_gram0 : Tree 12 := .split 11 0x3210439893844398a986b19443919371904140314380 5 10 (103232248261180) box10732_8_gram1 box10732_8_gram8
private theorem box10732_8_gram0_checked : box10732_8_gram0.checkToFrom row10732Orientation.signs (fun _ => false) box10732_8_start = true :=
  Tree.checkToFrom_split_eq box10732_8_gram0_run box10732_8_gram0_left_eq box10732_8_gram0_right_eq box10732_8_gram1_checked box10732_8_gram8_checked

def box10732_8 : CoherenceTree 12 := .box box10732_8_gram0

theorem box10732_8_checked : box10732_8.withAngles row10732Pattern row10732Orientation.signs row10732Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10732Pattern) (s := row10732Orientation.signs) (cuts := row10732Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box10732_8_gram0)
    box10732_8_start_eq box10732_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
