module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10732Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10732Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10732 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10732_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10732Pattern row10732Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box10732_5_start : Option (Grid 12) := box10732_5_startRows.map Grid.ofRows
private theorem box10732_5_start_eq : (some (angleStart row10732Pattern row10732Cuts (205635062673177, 206004498580110))) = box10732_5_start := by decide +kernel

private def box10732_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_5_start.bind (run row10732Orientation.signs 14 0xa598213032104398938490414031213032104398a986b19443912130))).map Grid.toRows)
private def box10732_5_gram0_run0 : Option (Grid 12) := box10732_5_gram0_run0Rows.map Grid.ofRows
private theorem box10732_5_gram0_run0_eq : (box10732_5_start.bind (run row10732Orientation.signs 14 0xa598213032104398938490414031213032104398a986b19443912130)) = box10732_5_gram0_run0 := by decide +kernel

private theorem box10732_5_gram0_run : box10732_5_start.bind (run row10732Orientation.signs 14 0xa598213032104398938490414031213032104398a986b19443912130) = box10732_5_gram0_run0 :=
  box10732_5_gram0_run0_eq

private def box10732_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_5_gram0_run0 0 0 5 10 (102552694633475) false).map Grid.toRows)
private def box10732_5_gram0_left : Option (Grid 12) := box10732_5_gram0_leftRows.map Grid.ofRows
private theorem box10732_5_gram0_left_eq : splitChild? row10732Orientation.signs box10732_5_gram0_run0 0 0 5 10 (102552694633475) false = box10732_5_gram0_left := by decide +kernel

private def box10732_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_5_gram0_run0 0 0 5 10 (102552694633475) true).map Grid.toRows)
private def box10732_5_gram0_right : Option (Grid 12) := box10732_5_gram0_rightRows.map Grid.ofRows
private theorem box10732_5_gram0_right_eq : splitChild? row10732Orientation.signs box10732_5_gram0_run0 0 0 5 10 (102552694633475) true = box10732_5_gram0_right := by decide +kernel

private def box10732_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_5_gram0_left.bind (run row10732Orientation.signs 10 0xa384938490848793403143989384439842a59384))).map Grid.toRows)
private def box10732_5_gram1_run0 : Option (Grid 12) := box10732_5_gram1_run0Rows.map Grid.ofRows
private theorem box10732_5_gram1_run0_eq : (box10732_5_gram0_left.bind (run row10732Orientation.signs 10 0xa384938490848793403143989384439842a59384)) = box10732_5_gram1_run0 := by decide +kernel

private theorem box10732_5_gram1_run : box10732_5_gram0_left.bind (run row10732Orientation.signs 10 0xa384938490848793403143989384439842a59384) = box10732_5_gram1_run0 :=
  box10732_5_gram1_run0_eq

private def box10732_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_5_gram1_run0 0 0 9 10 (127459561297800) false).map Grid.toRows)
private def box10732_5_gram1_left : Option (Grid 12) := box10732_5_gram1_leftRows.map Grid.ofRows
private theorem box10732_5_gram1_left_eq : splitChild? row10732Orientation.signs box10732_5_gram1_run0 0 0 9 10 (127459561297800) false = box10732_5_gram1_left := by decide +kernel

private def box10732_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_5_gram1_run0 0 0 9 10 (127459561297800) true).map Grid.toRows)
private def box10732_5_gram1_right : Option (Grid 12) := box10732_5_gram1_rightRows.map Grid.ofRows
private theorem box10732_5_gram1_right_eq : splitChild? row10732Orientation.signs box10732_5_gram1_run0 0 0 9 10 (127459561297800) true = box10732_5_gram1_right := by decide +kernel

private def box10732_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_5_gram1_left.bind (run row10732Orientation.signs 22 0x824182a042a0a28082a9a08682a58295a054a042504242a0854060a8a0425042a041a1974296a79164a992a6))).map Grid.toRows)
private def box10732_5_gram2_run0 : Option (Grid 12) := box10732_5_gram2_run0Rows.map Grid.ofRows
private theorem box10732_5_gram2_run0_eq : (box10732_5_gram1_left.bind (run row10732Orientation.signs 22 0x824182a042a0a28082a9a08682a58295a054a042504242a0854060a8a0425042a041a1974296a79164a992a6)) = box10732_5_gram2_run0 := by decide +kernel

private theorem box10732_5_gram2_run : box10732_5_gram1_left.bind (run row10732Orientation.signs 22 0x824182a042a0a28082a9a08682a58295a054a042504242a0854060a8a0425042a041a1974296a79164a992a6) = box10732_5_gram2_run0 :=
  box10732_5_gram2_run0_eq

def box10732_5_gram2 : Tree 12 := .close 22 0x824182a042a0a28082a9a08682a58295a054a042504242a0854060a8a0425042a041a1974296a79164a992a6
private theorem box10732_5_gram2_checked : box10732_5_gram2.checkToFrom row10732Orientation.signs (fun _ => false) box10732_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box10732_5_gram2_run (by decide +kernel)

private def box10732_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_5_gram1_right.bind (run row10732Orientation.signs 6 0x74a6648087a6a093a7b9a394))).map Grid.toRows)
private def box10732_5_gram3_run0 : Option (Grid 12) := box10732_5_gram3_run0Rows.map Grid.ofRows
private theorem box10732_5_gram3_run0_eq : (box10732_5_gram1_right.bind (run row10732Orientation.signs 6 0x74a6648087a6a093a7b9a394)) = box10732_5_gram3_run0 := by decide +kernel

private theorem box10732_5_gram3_run : box10732_5_gram1_right.bind (run row10732Orientation.signs 6 0x74a6648087a6a093a7b9a394) = box10732_5_gram3_run0 :=
  box10732_5_gram3_run0_eq

private def box10732_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_5_gram3_run0 0 0 5 10 (60768124435580) false).map Grid.toRows)
private def box10732_5_gram3_left : Option (Grid 12) := box10732_5_gram3_leftRows.map Grid.ofRows
private theorem box10732_5_gram3_left_eq : splitChild? row10732Orientation.signs box10732_5_gram3_run0 0 0 5 10 (60768124435580) false = box10732_5_gram3_left := by decide +kernel

private def box10732_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_5_gram3_run0 0 0 5 10 (60768124435580) true).map Grid.toRows)
private def box10732_5_gram3_right : Option (Grid 12) := box10732_5_gram3_rightRows.map Grid.ofRows
private theorem box10732_5_gram3_right_eq : splitChild? row10732Orientation.signs box10732_5_gram3_run0 0 0 5 10 (60768124435580) true = box10732_5_gram3_right := by decide +kernel

private def box10732_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_5_gram3_left.bind (run row10732Orientation.signs 11 0x43104098809490629231324060a842a5a05450a2a052))).map Grid.toRows)
private def box10732_5_gram4_run0 : Option (Grid 12) := box10732_5_gram4_run0Rows.map Grid.ofRows
private theorem box10732_5_gram4_run0_eq : (box10732_5_gram3_left.bind (run row10732Orientation.signs 11 0x43104098809490629231324060a842a5a05450a2a052)) = box10732_5_gram4_run0 := by decide +kernel

private theorem box10732_5_gram4_run : box10732_5_gram3_left.bind (run row10732Orientation.signs 11 0x43104098809490629231324060a842a5a05450a2a052) = box10732_5_gram4_run0 :=
  box10732_5_gram4_run0_eq

def box10732_5_gram4 : Tree 12 := .close 11 0x43104098809490629231324060a842a5a05450a2a052
private theorem box10732_5_gram4_checked : box10732_5_gram4.checkToFrom row10732Orientation.signs (fun _ => false) box10732_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box10732_5_gram4_run (by decide +kernel)

private def box10732_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_5_gram3_right.bind (run row10732Orientation.signs 30 0x20a88295a094a054a0b290b2b0a250a29062b041a041403185a960a84398b197a197938797a687a6a296b9a5b4a5b2a592a5a894a794a954a0547483))).map Grid.toRows)
private def box10732_5_gram5_run0 : Option (Grid 12) := box10732_5_gram5_run0Rows.map Grid.ofRows
private theorem box10732_5_gram5_run0_eq : (box10732_5_gram3_right.bind (run row10732Orientation.signs 30 0x20a88295a094a054a0b290b2b0a250a29062b041a041403185a960a84398b197a197938797a687a6a296b9a5b4a5b2a592a5a894a794a954a0547483)) = box10732_5_gram5_run0 := by decide +kernel

private theorem box10732_5_gram5_run : box10732_5_gram3_right.bind (run row10732Orientation.signs 30 0x20a88295a094a054a0b290b2b0a250a29062b041a041403185a960a84398b197a197938797a687a6a296b9a5b4a5b2a592a5a894a794a954a0547483) = box10732_5_gram5_run0 :=
  box10732_5_gram5_run0_eq

def box10732_5_gram5 : Tree 12 := .close 30 0x20a88295a094a054a0b290b2b0a250a29062b041a041403185a960a84398b197a197938797a687a6a296b9a5b4a5b2a592a5a894a794a954a0547483
private theorem box10732_5_gram5_checked : box10732_5_gram5.checkToFrom row10732Orientation.signs (fun _ => false) box10732_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box10732_5_gram5_run (by decide +kernel)

def box10732_5_gram3 : Tree 12 := .split 6 0x74a6648087a6a093a7b9a394 5 10 (60768124435580) box10732_5_gram4 box10732_5_gram5
private theorem box10732_5_gram3_checked : box10732_5_gram3.checkToFrom row10732Orientation.signs (fun _ => false) box10732_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box10732_5_gram3_run box10732_5_gram3_left_eq box10732_5_gram3_right_eq box10732_5_gram4_checked box10732_5_gram5_checked

def box10732_5_gram1 : Tree 12 := .split 10 0xa384938490848793403143989384439842a59384 9 10 (127459561297800) box10732_5_gram2 box10732_5_gram3
private theorem box10732_5_gram1_checked : box10732_5_gram1.checkToFrom row10732Orientation.signs (fun _ => false) box10732_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box10732_5_gram1_run box10732_5_gram1_left_eq box10732_5_gram1_right_eq box10732_5_gram2_checked box10732_5_gram3_checked

private def box10732_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_5_gram0_right.bind (run row10732Orientation.signs 23 0x806282a082a960a88295a954a0428241a0414031854054ba4398a1974296a2b564a592a542a5a7659384a9544031))).map Grid.toRows)
private def box10732_5_gram6_run0 : Option (Grid 12) := box10732_5_gram6_run0Rows.map Grid.ofRows
private theorem box10732_5_gram6_run0_eq : (box10732_5_gram0_right.bind (run row10732Orientation.signs 23 0x806282a082a960a88295a954a0428241a0414031854054ba4398a1974296a2b564a592a542a5a7659384a9544031)) = box10732_5_gram6_run0 := by decide +kernel

private theorem box10732_5_gram6_run : box10732_5_gram0_right.bind (run row10732Orientation.signs 23 0x806282a082a960a88295a954a0428241a0414031854054ba4398a1974296a2b564a592a542a5a7659384a9544031) = box10732_5_gram6_run0 :=
  box10732_5_gram6_run0_eq

def box10732_5_gram6 : Tree 12 := .close 23 0x806282a082a960a88295a954a0428241a0414031854054ba4398a1974296a2b564a592a542a5a7659384a9544031
private theorem box10732_5_gram6_checked : box10732_5_gram6.checkToFrom row10732Orientation.signs (fun _ => false) box10732_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box10732_5_gram6_run (by decide +kernel)

def box10732_5_gram0 : Tree 12 := .split 14 0xa598213032104398938490414031213032104398a986b19443912130 5 10 (102552694633475) box10732_5_gram1 box10732_5_gram6
private theorem box10732_5_gram0_checked : box10732_5_gram0.checkToFrom row10732Orientation.signs (fun _ => false) box10732_5_start = true :=
  Tree.checkToFrom_split_eq box10732_5_gram0_run box10732_5_gram0_left_eq box10732_5_gram0_right_eq box10732_5_gram1_checked box10732_5_gram6_checked

def box10732_5 : CoherenceTree 12 := .box box10732_5_gram0

theorem box10732_5_checked : box10732_5.withAngles row10732Pattern row10732Orientation.signs row10732Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10732Pattern) (s := row10732Orientation.signs) (cuts := row10732Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box10732_5_gram0)
    box10732_5_start_eq box10732_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
