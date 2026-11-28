module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10732Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10732Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10732 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10732_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10732Pattern row10732Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box10732_4_start : Option (Grid 12) := box10732_4_startRows.map Grid.ofRows
private theorem box10732_4_start_eq : (some (angleStart row10732Pattern row10732Cuts (205265626766245, 205635062673177))) = box10732_4_start := by decide +kernel

private def box10732_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_4_start.bind (run row10732Orientation.signs 13 0xa598213032104398938490414031213032104398a986b1944391))).map Grid.toRows)
private def box10732_4_gram0_run0 : Option (Grid 12) := box10732_4_gram0_run0Rows.map Grid.ofRows
private theorem box10732_4_gram0_run0_eq : (box10732_4_start.bind (run row10732Orientation.signs 13 0xa598213032104398938490414031213032104398a986b1944391)) = box10732_4_gram0_run0 := by decide +kernel

private theorem box10732_4_gram0_run : box10732_4_start.bind (run row10732Orientation.signs 13 0xa598213032104398938490414031213032104398a986b1944391) = box10732_4_gram0_run0 :=
  box10732_4_gram0_run0_eq

private def box10732_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_4_gram0_run0 0 0 5 10 (102350599692374) false).map Grid.toRows)
private def box10732_4_gram0_left : Option (Grid 12) := box10732_4_gram0_leftRows.map Grid.ofRows
private theorem box10732_4_gram0_left_eq : splitChild? row10732Orientation.signs box10732_4_gram0_run0 0 0 5 10 (102350599692374) false = box10732_4_gram0_left := by decide +kernel

private def box10732_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_4_gram0_run0 0 0 5 10 (102350599692374) true).map Grid.toRows)
private def box10732_4_gram0_right : Option (Grid 12) := box10732_4_gram0_rightRows.map Grid.ofRows
private theorem box10732_4_gram0_right_eq : splitChild? row10732Orientation.signs box10732_4_gram0_run0 0 0 5 10 (102350599692374) true = box10732_4_gram0_right := by decide +kernel

private def box10732_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_4_gram0_left.bind (run row10732Orientation.signs 15 0x938490848793a0424031648085404398a384938450424031439842a59384))).map Grid.toRows)
private def box10732_4_gram1_run0 : Option (Grid 12) := box10732_4_gram1_run0Rows.map Grid.ofRows
private theorem box10732_4_gram1_run0_eq : (box10732_4_gram0_left.bind (run row10732Orientation.signs 15 0x938490848793a0424031648085404398a384938450424031439842a59384)) = box10732_4_gram1_run0 := by decide +kernel

private theorem box10732_4_gram1_run : box10732_4_gram0_left.bind (run row10732Orientation.signs 15 0x938490848793a0424031648085404398a384938450424031439842a59384) = box10732_4_gram1_run0 :=
  box10732_4_gram1_run0_eq

private def box10732_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_4_gram1_run0 0 0 9 10 (126825762067798) false).map Grid.toRows)
private def box10732_4_gram1_left : Option (Grid 12) := box10732_4_gram1_leftRows.map Grid.ofRows
private theorem box10732_4_gram1_left_eq : splitChild? row10732Orientation.signs box10732_4_gram1_run0 0 0 9 10 (126825762067798) false = box10732_4_gram1_left := by decide +kernel

private def box10732_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_4_gram1_run0 0 0 9 10 (126825762067798) true).map Grid.toRows)
private def box10732_4_gram1_right : Option (Grid 12) := box10732_4_gram1_rightRows.map Grid.ofRows
private theorem box10732_4_gram1_right_eq : splitChild? row10732Orientation.signs box10732_4_gram1_run0 0 0 9 10 (126825762067798) true = box10732_4_gram1_right := by decide +kernel

private def box10732_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_4_gram1_left.bind (run row10732Orientation.signs 19 0x906292a060a8a0549052a0425042927142a072a94296a0869271a04164a972a960a8a197a094))).map Grid.toRows)
private def box10732_4_gram2_run0 : Option (Grid 12) := box10732_4_gram2_run0Rows.map Grid.ofRows
private theorem box10732_4_gram2_run0_eq : (box10732_4_gram1_left.bind (run row10732Orientation.signs 19 0x906292a060a8a0549052a0425042927142a072a94296a0869271a04164a972a960a8a197a094)) = box10732_4_gram2_run0 := by decide +kernel

private theorem box10732_4_gram2_run : box10732_4_gram1_left.bind (run row10732Orientation.signs 19 0x906292a060a8a0549052a0425042927142a072a94296a0869271a04164a972a960a8a197a094) = box10732_4_gram2_run0 :=
  box10732_4_gram2_run0_eq

def box10732_4_gram2 : Tree 12 := .close 19 0x906292a060a8a0549052a0425042927142a072a94296a0869271a04164a972a960a8a197a094
private theorem box10732_4_gram2_checked : box10732_4_gram2.checkToFrom row10732Orientation.signs (fun _ => false) box10732_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box10732_4_gram2_run (by decide +kernel)

private def box10732_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_4_gram1_right.bind (run row10732Orientation.signs 8 0x748387a674a68295a093a7b992a5a394))).map Grid.toRows)
private def box10732_4_gram3_run0 : Option (Grid 12) := box10732_4_gram3_run0Rows.map Grid.ofRows
private theorem box10732_4_gram3_run0_eq : (box10732_4_gram1_right.bind (run row10732Orientation.signs 8 0x748387a674a68295a093a7b992a5a394)) = box10732_4_gram3_run0 := by decide +kernel

private theorem box10732_4_gram3_run : box10732_4_gram1_right.bind (run row10732Orientation.signs 8 0x748387a674a68295a093a7b992a5a394) = box10732_4_gram3_run0 :=
  box10732_4_gram3_run0_eq

private def box10732_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_4_gram3_run0 0 0 5 10 (60127769810142) false).map Grid.toRows)
private def box10732_4_gram3_left : Option (Grid 12) := box10732_4_gram3_leftRows.map Grid.ofRows
private theorem box10732_4_gram3_left_eq : splitChild? row10732Orientation.signs box10732_4_gram3_run0 0 0 5 10 (60127769810142) false = box10732_4_gram3_left := by decide +kernel

private def box10732_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_4_gram3_run0 0 0 5 10 (60127769810142) true).map Grid.toRows)
private def box10732_4_gram3_right : Option (Grid 12) := box10732_4_gram3_rightRows.map Grid.ofRows
private theorem box10732_4_gram3_right_eq : splitChild? row10732Orientation.signs box10732_4_gram3_run0 0 0 5 10 (60127769810142) true = box10732_4_gram3_right := by decide +kernel

private def box10732_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_4_gram3_left.bind (run row10732Orientation.signs 16 0x409890a6a0968094a05450a2a08290629231324060a882a542a5a05450a2a052))).map Grid.toRows)
private def box10732_4_gram4_run0 : Option (Grid 12) := box10732_4_gram4_run0Rows.map Grid.ofRows
private theorem box10732_4_gram4_run0_eq : (box10732_4_gram3_left.bind (run row10732Orientation.signs 16 0x409890a6a0968094a05450a2a08290629231324060a882a542a5a05450a2a052)) = box10732_4_gram4_run0 := by decide +kernel

private theorem box10732_4_gram4_run : box10732_4_gram3_left.bind (run row10732Orientation.signs 16 0x409890a6a0968094a05450a2a08290629231324060a882a542a5a05450a2a052) = box10732_4_gram4_run0 :=
  box10732_4_gram4_run0_eq

def box10732_4_gram4 : Tree 12 := .close 16 0x409890a6a0968094a05450a2a08290629231324060a882a542a5a05450a2a052
private theorem box10732_4_gram4_checked : box10732_4_gram4.checkToFrom row10732Orientation.signs (fun _ => false) box10732_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box10732_4_gram4_run (by decide +kernel)

private def box10732_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_4_gram3_right.bind (run row10732Orientation.signs 27 0x20a8a096829560a4a094a054a0b290b2b0a250a29062b041a04164a960a8b197a19797a6a296b9a5b4a5b2a592a5a894a794a954a054))).map Grid.toRows)
private def box10732_4_gram5_run0 : Option (Grid 12) := box10732_4_gram5_run0Rows.map Grid.ofRows
private theorem box10732_4_gram5_run0_eq : (box10732_4_gram3_right.bind (run row10732Orientation.signs 27 0x20a8a096829560a4a094a054a0b290b2b0a250a29062b041a04164a960a8b197a19797a6a296b9a5b4a5b2a592a5a894a794a954a054)) = box10732_4_gram5_run0 := by decide +kernel

private theorem box10732_4_gram5_run : box10732_4_gram3_right.bind (run row10732Orientation.signs 27 0x20a8a096829560a4a094a054a0b290b2b0a250a29062b041a04164a960a8b197a19797a6a296b9a5b4a5b2a592a5a894a794a954a054) = box10732_4_gram5_run0 :=
  box10732_4_gram5_run0_eq

def box10732_4_gram5 : Tree 12 := .close 27 0x20a8a096829560a4a094a054a0b290b2b0a250a29062b041a04164a960a8b197a19797a6a296b9a5b4a5b2a592a5a894a794a954a054
private theorem box10732_4_gram5_checked : box10732_4_gram5.checkToFrom row10732Orientation.signs (fun _ => false) box10732_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box10732_4_gram5_run (by decide +kernel)

def box10732_4_gram3 : Tree 12 := .split 8 0x748387a674a68295a093a7b992a5a394 5 10 (60127769810142) box10732_4_gram4 box10732_4_gram5
private theorem box10732_4_gram3_checked : box10732_4_gram3.checkToFrom row10732Orientation.signs (fun _ => false) box10732_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box10732_4_gram3_run box10732_4_gram3_left_eq box10732_4_gram3_right_eq box10732_4_gram4_checked box10732_4_gram5_checked

def box10732_4_gram1 : Tree 12 := .split 15 0x938490848793a0424031648085404398a384938450424031439842a59384 9 10 (126825762067798) box10732_4_gram2 box10732_4_gram3
private theorem box10732_4_gram1_checked : box10732_4_gram1.checkToFrom row10732Orientation.signs (fun _ => false) box10732_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box10732_4_gram1_run box10732_4_gram1_left_eq box10732_4_gram1_right_eq box10732_4_gram2_checked box10732_4_gram3_checked

private def box10732_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_4_gram0_right.bind (run row10732Orientation.signs 27 0x608282a082a960a892a58295a954a5b2a0428241a04140318540214054ba4398a1974296a2b564a5b2a592a542a5a7659384a9544031))).map Grid.toRows)
private def box10732_4_gram6_run0 : Option (Grid 12) := box10732_4_gram6_run0Rows.map Grid.ofRows
private theorem box10732_4_gram6_run0_eq : (box10732_4_gram0_right.bind (run row10732Orientation.signs 27 0x608282a082a960a892a58295a954a5b2a0428241a04140318540214054ba4398a1974296a2b564a5b2a592a542a5a7659384a9544031)) = box10732_4_gram6_run0 := by decide +kernel

private theorem box10732_4_gram6_run : box10732_4_gram0_right.bind (run row10732Orientation.signs 27 0x608282a082a960a892a58295a954a5b2a0428241a04140318540214054ba4398a1974296a2b564a5b2a592a542a5a7659384a9544031) = box10732_4_gram6_run0 :=
  box10732_4_gram6_run0_eq

def box10732_4_gram6 : Tree 12 := .close 27 0x608282a082a960a892a58295a954a5b2a0428241a04140318540214054ba4398a1974296a2b564a5b2a592a542a5a7659384a9544031
private theorem box10732_4_gram6_checked : box10732_4_gram6.checkToFrom row10732Orientation.signs (fun _ => false) box10732_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box10732_4_gram6_run (by decide +kernel)

def box10732_4_gram0 : Tree 12 := .split 13 0xa598213032104398938490414031213032104398a986b1944391 5 10 (102350599692374) box10732_4_gram1 box10732_4_gram6
private theorem box10732_4_gram0_checked : box10732_4_gram0.checkToFrom row10732Orientation.signs (fun _ => false) box10732_4_start = true :=
  Tree.checkToFrom_split_eq box10732_4_gram0_run box10732_4_gram0_left_eq box10732_4_gram0_right_eq box10732_4_gram1_checked box10732_4_gram6_checked

def box10732_4 : CoherenceTree 12 := .box box10732_4_gram0

theorem box10732_4_checked : box10732_4.withAngles row10732Pattern row10732Orientation.signs row10732Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10732Pattern) (s := row10732Orientation.signs) (cuts := row10732Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box10732_4_gram0)
    box10732_4_start_eq box10732_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
