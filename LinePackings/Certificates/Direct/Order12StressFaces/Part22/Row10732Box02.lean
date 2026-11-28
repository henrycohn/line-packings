module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10732Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10732Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10732 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10732_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10732Pattern row10732Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box10732_2_start : Option (Grid 12) := box10732_2_startRows.map Grid.ofRows
private theorem box10732_2_start_eq : (some (angleStart row10732Pattern row10732Cuts (204526754952379, 204896190859312))) = box10732_2_start := by decide +kernel

private def box10732_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_2_start.bind (run row10732Orientation.signs 24 0x439893849271425121303210a59843989384213032104398938443985197a98651949384439190414031438021303210))).map Grid.toRows)
private def box10732_2_gram0_run0 : Option (Grid 12) := box10732_2_gram0_run0Rows.map Grid.ofRows
private theorem box10732_2_gram0_run0_eq : (box10732_2_start.bind (run row10732Orientation.signs 24 0x439893849271425121303210a59843989384213032104398938443985197a98651949384439190414031438021303210)) = box10732_2_gram0_run0 := by decide +kernel

private theorem box10732_2_gram0_run : box10732_2_start.bind (run row10732Orientation.signs 24 0x439893849271425121303210a59843989384213032104398938443985197a98651949384439190414031438021303210) = box10732_2_gram0_run0 :=
  box10732_2_gram0_run0_eq

private def box10732_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_2_gram0_run0 0 0 5 10 (101872654104163) false).map Grid.toRows)
private def box10732_2_gram0_left : Option (Grid 12) := box10732_2_gram0_leftRows.map Grid.ofRows
private theorem box10732_2_gram0_left_eq : splitChild? row10732Orientation.signs box10732_2_gram0_run0 0 0 5 10 (101872654104163) false = box10732_2_gram0_left := by decide +kernel

private def box10732_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_2_gram0_run0 0 0 5 10 (101872654104163) true).map Grid.toRows)
private def box10732_2_gram0_right : Option (Grid 12) := box10732_2_gram0_rightRows.map Grid.ofRows
private theorem box10732_2_gram0_right_eq : splitChild? row10732Orientation.signs box10732_2_gram0_run0 0 0 5 10 (101872654104163) true = box10732_2_gram0_right := by decide +kernel

private def box10732_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_2_gram0_left.bind (run row10732Orientation.signs 19 0x43988295a384938490848143a042504240316480854043989384879350424031439842a59384))).map Grid.toRows)
private def box10732_2_gram1_run0 : Option (Grid 12) := box10732_2_gram1_run0Rows.map Grid.ofRows
private theorem box10732_2_gram1_run0_eq : (box10732_2_gram0_left.bind (run row10732Orientation.signs 19 0x43988295a384938490848143a042504240316480854043989384879350424031439842a59384)) = box10732_2_gram1_run0 := by decide +kernel

private theorem box10732_2_gram1_run : box10732_2_gram0_left.bind (run row10732Orientation.signs 19 0x43988295a384938490848143a042504240316480854043989384879350424031439842a59384) = box10732_2_gram1_run0 :=
  box10732_2_gram1_run0_eq

private def box10732_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_2_gram1_run0 0 0 9 10 (125560671960009) false).map Grid.toRows)
private def box10732_2_gram1_left : Option (Grid 12) := box10732_2_gram1_leftRows.map Grid.ofRows
private theorem box10732_2_gram1_left_eq : splitChild? row10732Orientation.signs box10732_2_gram1_run0 0 0 9 10 (125560671960009) false = box10732_2_gram1_left := by decide +kernel

private def box10732_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_2_gram1_run0 0 0 9 10 (125560671960009) true).map Grid.toRows)
private def box10732_2_gram1_right : Option (Grid 12) := box10732_2_gram1_rightRows.map Grid.ofRows
private theorem box10732_2_gram1_right_eq : splitChild? row10732Orientation.signs box10732_2_gram1_run0 0 0 9 10 (125560671960009) true = box10732_2_gram1_right := by decide +kernel

private def box10732_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_2_gram1_left.bind (run row10732Orientation.signs 15 0xa082a042824142a04296a086a0429271a04142a064a982a972a9a197a094))).map Grid.toRows)
private def box10732_2_gram2_run0 : Option (Grid 12) := box10732_2_gram2_run0Rows.map Grid.ofRows
private theorem box10732_2_gram2_run0_eq : (box10732_2_gram1_left.bind (run row10732Orientation.signs 15 0xa082a042824142a04296a086a0429271a04142a064a982a972a9a197a094)) = box10732_2_gram2_run0 := by decide +kernel

private theorem box10732_2_gram2_run : box10732_2_gram1_left.bind (run row10732Orientation.signs 15 0xa082a042824142a04296a086a0429271a04142a064a982a972a9a197a094) = box10732_2_gram2_run0 :=
  box10732_2_gram2_run0_eq

def box10732_2_gram2 : Tree 12 := .close 15 0xa082a042824142a04296a086a0429271a04142a064a982a972a9a197a094
private theorem box10732_2_gram2_checked : box10732_2_gram2.checkToFrom row10732Orientation.signs (fun _ => false) box10732_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box10732_2_gram2_run (by decide +kernel)

private def box10732_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_2_gram1_right.bind (run row10732Orientation.signs 14 0x7483718387a674a6a79474a6a794748387a674a6a093a7b9a894a394))).map Grid.toRows)
private def box10732_2_gram3_run0 : Option (Grid 12) := box10732_2_gram3_run0Rows.map Grid.ofRows
private theorem box10732_2_gram3_run0_eq : (box10732_2_gram1_right.bind (run row10732Orientation.signs 14 0x7483718387a674a6a79474a6a794748387a674a6a093a7b9a894a394)) = box10732_2_gram3_run0 := by decide +kernel

private theorem box10732_2_gram3_run : box10732_2_gram1_right.bind (run row10732Orientation.signs 14 0x7483718387a674a6a79474a6a794748387a674a6a093a7b9a894a394) = box10732_2_gram3_run0 :=
  box10732_2_gram3_run0_eq

private def box10732_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_2_gram3_run0 0 0 5 10 (58813092014024) false).map Grid.toRows)
private def box10732_2_gram3_left : Option (Grid 12) := box10732_2_gram3_leftRows.map Grid.ofRows
private theorem box10732_2_gram3_left_eq : splitChild? row10732Orientation.signs box10732_2_gram3_run0 0 0 5 10 (58813092014024) false = box10732_2_gram3_left := by decide +kernel

private def box10732_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_2_gram3_run0 0 0 5 10 (58813092014024) true).map Grid.toRows)
private def box10732_2_gram3_right : Option (Grid 12) := box10732_2_gram3_rightRows.map Grid.ofRows
private theorem box10732_2_gram3_right_eq : splitChild? row10732Orientation.signs box10732_2_gram3_run0 0 0 5 10 (58813092014024) true = box10732_2_gram3_right := by decide +kernel

private def box10732_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_2_gram3_left.bind (run row10732Orientation.signs 6 0xa086a08260a882a5a054a052))).map Grid.toRows)
private def box10732_2_gram4_run0 : Option (Grid 12) := box10732_2_gram4_run0Rows.map Grid.ofRows
private theorem box10732_2_gram4_run0_eq : (box10732_2_gram3_left.bind (run row10732Orientation.signs 6 0xa086a08260a882a5a054a052)) = box10732_2_gram4_run0 := by decide +kernel

private theorem box10732_2_gram4_run : box10732_2_gram3_left.bind (run row10732Orientation.signs 6 0xa086a08260a882a5a054a052) = box10732_2_gram4_run0 :=
  box10732_2_gram4_run0_eq

def box10732_2_gram4 : Tree 12 := .close 6 0xa086a08260a882a5a054a052
private theorem box10732_2_gram4_checked : box10732_2_gram4.checkToFrom row10732Orientation.signs (fun _ => false) box10732_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box10732_2_gram4_run (by decide +kernel)

private def box10732_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_2_gram3_right.bind (run row10732Orientation.signs 20 0x90629271213072ba32ba60a8a3b7b397938797a687a6a296b9a5b2a592a5a894a794a394a954a054))).map Grid.toRows)
private def box10732_2_gram5_run0 : Option (Grid 12) := box10732_2_gram5_run0Rows.map Grid.ofRows
private theorem box10732_2_gram5_run0_eq : (box10732_2_gram3_right.bind (run row10732Orientation.signs 20 0x90629271213072ba32ba60a8a3b7b397938797a687a6a296b9a5b2a592a5a894a794a394a954a054)) = box10732_2_gram5_run0 := by decide +kernel

private theorem box10732_2_gram5_run : box10732_2_gram3_right.bind (run row10732Orientation.signs 20 0x90629271213072ba32ba60a8a3b7b397938797a687a6a296b9a5b2a592a5a894a794a394a954a054) = box10732_2_gram5_run0 :=
  box10732_2_gram5_run0_eq

def box10732_2_gram5 : Tree 12 := .close 20 0x90629271213072ba32ba60a8a3b7b397938797a687a6a296b9a5b2a592a5a894a794a394a954a054
private theorem box10732_2_gram5_checked : box10732_2_gram5.checkToFrom row10732Orientation.signs (fun _ => false) box10732_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box10732_2_gram5_run (by decide +kernel)

def box10732_2_gram3 : Tree 12 := .split 14 0x7483718387a674a6a79474a6a794748387a674a6a093a7b9a894a394 5 10 (58813092014024) box10732_2_gram4 box10732_2_gram5
private theorem box10732_2_gram3_checked : box10732_2_gram3.checkToFrom row10732Orientation.signs (fun _ => false) box10732_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box10732_2_gram3_run box10732_2_gram3_left_eq box10732_2_gram3_right_eq box10732_2_gram4_checked box10732_2_gram5_checked

def box10732_2_gram1 : Tree 12 := .split 19 0x43988295a384938490848143a042504240316480854043989384879350424031439842a59384 9 10 (125560671960009) box10732_2_gram2 box10732_2_gram3
private theorem box10732_2_gram1_checked : box10732_2_gram1.checkToFrom row10732Orientation.signs (fun _ => false) box10732_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box10732_2_gram1_run box10732_2_gram1_left_eq box10732_2_gram1_right_eq box10732_2_gram2_checked box10732_2_gram3_checked

private def box10732_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_2_gram0_right.bind (run row10732Orientation.signs 21 0x906292a060a89084a9549052a0425042a041403154ba4398a1974296a2b564a592a542a5a7659384a954))).map Grid.toRows)
private def box10732_2_gram6_run0 : Option (Grid 12) := box10732_2_gram6_run0Rows.map Grid.ofRows
private theorem box10732_2_gram6_run0_eq : (box10732_2_gram0_right.bind (run row10732Orientation.signs 21 0x906292a060a89084a9549052a0425042a041403154ba4398a1974296a2b564a592a542a5a7659384a954)) = box10732_2_gram6_run0 := by decide +kernel

private theorem box10732_2_gram6_run : box10732_2_gram0_right.bind (run row10732Orientation.signs 21 0x906292a060a89084a9549052a0425042a041403154ba4398a1974296a2b564a592a542a5a7659384a954) = box10732_2_gram6_run0 :=
  box10732_2_gram6_run0_eq

def box10732_2_gram6 : Tree 12 := .close 21 0x906292a060a89084a9549052a0425042a041403154ba4398a1974296a2b564a592a542a5a7659384a954
private theorem box10732_2_gram6_checked : box10732_2_gram6.checkToFrom row10732Orientation.signs (fun _ => false) box10732_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box10732_2_gram6_run (by decide +kernel)

def box10732_2_gram0 : Tree 12 := .split 24 0x439893849271425121303210a59843989384213032104398938443985197a98651949384439190414031438021303210 5 10 (101872654104163) box10732_2_gram1 box10732_2_gram6
private theorem box10732_2_gram0_checked : box10732_2_gram0.checkToFrom row10732Orientation.signs (fun _ => false) box10732_2_start = true :=
  Tree.checkToFrom_split_eq box10732_2_gram0_run box10732_2_gram0_left_eq box10732_2_gram0_right_eq box10732_2_gram1_checked box10732_2_gram6_checked

def box10732_2 : CoherenceTree 12 := .box box10732_2_gram0

theorem box10732_2_checked : box10732_2.withAngles row10732Pattern row10732Orientation.signs row10732Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10732Pattern) (s := row10732Orientation.signs) (cuts := row10732Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box10732_2_gram0)
    box10732_2_start_eq box10732_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
