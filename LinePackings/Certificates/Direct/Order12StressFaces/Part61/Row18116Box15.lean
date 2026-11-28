module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18116Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18116Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18116 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18116_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18116Pattern row18116Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box18116_15_start : Option (Grid 12) := box18116_15_startRows.map Grid.ofRows
private theorem box18116_15_start_eq : (some (angleStart row18116Pattern row18116Cuts (209329421742506, 209698857649439))) = box18116_15_start := by decide +kernel

private def box18116_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_15_start.bind (run row18116Orientation.signs 25 0x423121303210215321303210215354a142302130321098a4a394749342532153904374817081a04180417531723021303210))).map Grid.toRows)
private def box18116_15_gram0_run0 : Option (Grid 12) := box18116_15_gram0_run0Rows.map Grid.ofRows
private theorem box18116_15_gram0_run0_eq : (box18116_15_start.bind (run row18116Orientation.signs 25 0x423121303210215321303210215354a142302130321098a4a394749342532153904374817081a04180417531723021303210)) = box18116_15_gram0_run0 := by decide +kernel

private theorem box18116_15_gram0_run : box18116_15_start.bind (run row18116Orientation.signs 25 0x423121303210215321303210215354a142302130321098a4a394749342532153904374817081a04180417531723021303210) = box18116_15_gram0_run0 :=
  box18116_15_gram0_run0_eq

private def box18116_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_15_gram0_run0 0 0 0 6 (109433478866348) false).map Grid.toRows)
private def box18116_15_gram0_left : Option (Grid 12) := box18116_15_gram0_leftRows.map Grid.ofRows
private theorem box18116_15_gram0_left_eq : splitChild? row18116Orientation.signs box18116_15_gram0_run0 0 0 0 6 (109433478866348) false = box18116_15_gram0_left := by decide +kernel

private def box18116_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_15_gram0_run0 0 0 0 6 (109433478866348) true).map Grid.toRows)
private def box18116_15_gram0_right : Option (Grid 12) := box18116_15_gram0_rightRows.map Grid.ofRows
private theorem box18116_15_gram0_right_eq : splitChild? row18116Orientation.signs box18116_15_gram0_run0 0 0 0 6 (109433478866348) true = box18116_15_gram0_right := by decide +kernel

private def box18116_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_15_gram0_left.bind (run row18116Orientation.signs 13 0xa0525410a2545021213042102153321021532130321021536320))).map Grid.toRows)
private def box18116_15_gram1_run0 : Option (Grid 12) := box18116_15_gram1_run0Rows.map Grid.ofRows
private theorem box18116_15_gram1_run0_eq : (box18116_15_gram0_left.bind (run row18116Orientation.signs 13 0xa0525410a2545021213042102153321021532130321021536320)) = box18116_15_gram1_run0 := by decide +kernel

private theorem box18116_15_gram1_run : box18116_15_gram0_left.bind (run row18116Orientation.signs 13 0xa0525410a2545021213042102153321021532130321021536320) = box18116_15_gram1_run0 :=
  box18116_15_gram1_run0_eq

private def box18116_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_15_gram1_run0 0 0 4 6 (-134216810307455) false).map Grid.toRows)
private def box18116_15_gram1_left : Option (Grid 12) := box18116_15_gram1_leftRows.map Grid.ofRows
private theorem box18116_15_gram1_left_eq : splitChild? row18116Orientation.signs box18116_15_gram1_run0 0 0 4 6 (-134216810307455) false = box18116_15_gram1_left := by decide +kernel

private def box18116_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_15_gram1_run0 0 0 4 6 (-134216810307455) true).map Grid.toRows)
private def box18116_15_gram1_right : Option (Grid 12) := box18116_15_gram1_rightRows.map Grid.ofRows
private theorem box18116_15_gram1_right_eq : splitChild? row18116Orientation.signs box18116_15_gram1_run0 0 0 4 6 (-134216810307455) true = box18116_15_gram1_right := by decide +kernel

private theorem box18116_15_gram2_run : box18116_15_gram1_left.bind (run row18116Orientation.signs 0 0x0) = box18116_15_gram1_left :=
  run_from_zero row18116Orientation.signs 0 box18116_15_gram1_left

private def box18116_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_15_gram1_left 0 0 0 6 (69654925409975) false).map Grid.toRows)
private def box18116_15_gram2_left : Option (Grid 12) := box18116_15_gram2_leftRows.map Grid.ofRows
private theorem box18116_15_gram2_left_eq : splitChild? row18116Orientation.signs box18116_15_gram1_left 0 0 0 6 (69654925409975) false = box18116_15_gram2_left := by decide +kernel

private def box18116_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_15_gram1_left 0 0 0 6 (69654925409975) true).map Grid.toRows)
private def box18116_15_gram2_right : Option (Grid 12) := box18116_15_gram2_rightRows.map Grid.ofRows
private theorem box18116_15_gram2_right_eq : splitChild? row18116Orientation.signs box18116_15_gram1_left 0 0 0 6 (69654925409975) true = box18116_15_gram2_right := by decide +kernel

private def box18116_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_15_gram2_left.bind (run row18116Orientation.signs 1 0x8096))).map Grid.toRows)
private def box18116_15_gram3_run0 : Option (Grid 12) := box18116_15_gram3_run0Rows.map Grid.ofRows
private theorem box18116_15_gram3_run0_eq : (box18116_15_gram2_left.bind (run row18116Orientation.signs 1 0x8096)) = box18116_15_gram3_run0 := by decide +kernel

private theorem box18116_15_gram3_run : box18116_15_gram2_left.bind (run row18116Orientation.signs 1 0x8096) = box18116_15_gram3_run0 :=
  box18116_15_gram3_run0_eq

private def box18116_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_15_gram3_run0 0 0 4 6 (-171957833978447) false).map Grid.toRows)
private def box18116_15_gram3_left : Option (Grid 12) := box18116_15_gram3_leftRows.map Grid.ofRows
private theorem box18116_15_gram3_left_eq : splitChild? row18116Orientation.signs box18116_15_gram3_run0 0 0 4 6 (-171957833978447) false = box18116_15_gram3_left := by decide +kernel

private def box18116_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_15_gram3_run0 0 0 4 6 (-171957833978447) true).map Grid.toRows)
private def box18116_15_gram3_right : Option (Grid 12) := box18116_15_gram3_rightRows.map Grid.ofRows
private theorem box18116_15_gram3_right_eq : splitChild? row18116Orientation.signs box18116_15_gram3_run0 0 0 4 6 (-171957833978447) true = box18116_15_gram3_right := by decide +kernel

private def box18116_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_15_gram3_left.bind (run row18116Orientation.signs 5 0x60949084986490648064))).map Grid.toRows)
private def box18116_15_gram4_run0 : Option (Grid 12) := box18116_15_gram4_run0Rows.map Grid.ofRows
private theorem box18116_15_gram4_run0_eq : (box18116_15_gram3_left.bind (run row18116Orientation.signs 5 0x60949084986490648064)) = box18116_15_gram4_run0 := by decide +kernel

private theorem box18116_15_gram4_run : box18116_15_gram3_left.bind (run row18116Orientation.signs 5 0x60949084986490648064) = box18116_15_gram4_run0 :=
  box18116_15_gram4_run0_eq

def box18116_15_gram4 : Tree 12 := .close 5 0x60949084986490648064
private theorem box18116_15_gram4_checked : box18116_15_gram4.checkToFrom row18116Orientation.signs (fun _ => false) box18116_15_gram3_left = true :=
  Tree.checkToFrom_close_eq box18116_15_gram4_run (by decide +kernel)

private def box18116_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_15_gram3_right.bind (run row18116Orientation.signs 8 0x40868076609490849864906480647064))).map Grid.toRows)
private def box18116_15_gram5_run0 : Option (Grid 12) := box18116_15_gram5_run0Rows.map Grid.ofRows
private theorem box18116_15_gram5_run0_eq : (box18116_15_gram3_right.bind (run row18116Orientation.signs 8 0x40868076609490849864906480647064)) = box18116_15_gram5_run0 := by decide +kernel

private theorem box18116_15_gram5_run : box18116_15_gram3_right.bind (run row18116Orientation.signs 8 0x40868076609490849864906480647064) = box18116_15_gram5_run0 :=
  box18116_15_gram5_run0_eq

def box18116_15_gram5 : Tree 12 := .close 8 0x40868076609490849864906480647064
private theorem box18116_15_gram5_checked : box18116_15_gram5.checkToFrom row18116Orientation.signs (fun _ => false) box18116_15_gram3_right = true :=
  Tree.checkToFrom_close_eq box18116_15_gram5_run (by decide +kernel)

def box18116_15_gram3 : Tree 12 := .split 1 0x8096 4 6 (-171957833978447) box18116_15_gram4 box18116_15_gram5
private theorem box18116_15_gram3_checked : box18116_15_gram3.checkToFrom row18116Orientation.signs (fun _ => false) box18116_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box18116_15_gram3_run box18116_15_gram3_left_eq box18116_15_gram3_right_eq box18116_15_gram4_checked box18116_15_gram5_checked

private theorem box18116_15_gram6_run : box18116_15_gram2_right.bind (run row18116Orientation.signs 0 0x0) = box18116_15_gram2_right :=
  run_from_zero row18116Orientation.signs 0 box18116_15_gram2_right

private def box18116_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_15_gram2_right 0 0 4 6 (-171957833978447) false).map Grid.toRows)
private def box18116_15_gram6_left : Option (Grid 12) := box18116_15_gram6_leftRows.map Grid.ofRows
private theorem box18116_15_gram6_left_eq : splitChild? row18116Orientation.signs box18116_15_gram2_right 0 0 4 6 (-171957833978447) false = box18116_15_gram6_left := by decide +kernel

private def box18116_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_15_gram2_right 0 0 4 6 (-171957833978447) true).map Grid.toRows)
private def box18116_15_gram6_right : Option (Grid 12) := box18116_15_gram6_rightRows.map Grid.ofRows
private theorem box18116_15_gram6_right_eq : splitChild? row18116Orientation.signs box18116_15_gram2_right 0 0 4 6 (-171957833978447) true = box18116_15_gram6_right := by decide +kernel

private theorem box18116_15_gram7_run : box18116_15_gram6_left.bind (run row18116Orientation.signs 0 0x0) = box18116_15_gram6_left :=
  run_from_zero row18116Orientation.signs 0 box18116_15_gram6_left

private def box18116_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_15_gram6_left 0 0 0 6 (89544202138161) false).map Grid.toRows)
private def box18116_15_gram7_left : Option (Grid 12) := box18116_15_gram7_leftRows.map Grid.ofRows
private theorem box18116_15_gram7_left_eq : splitChild? row18116Orientation.signs box18116_15_gram6_left 0 0 0 6 (89544202138161) false = box18116_15_gram7_left := by decide +kernel

private def box18116_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_15_gram6_left 0 0 0 6 (89544202138161) true).map Grid.toRows)
private def box18116_15_gram7_right : Option (Grid 12) := box18116_15_gram7_rightRows.map Grid.ofRows
private theorem box18116_15_gram7_right_eq : splitChild? row18116Orientation.signs box18116_15_gram6_left 0 0 0 6 (89544202138161) true = box18116_15_gram7_right := by decide +kernel

private def box18116_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_15_gram7_left.bind (run row18116Orientation.signs 4 0x8640809690648064))).map Grid.toRows)
private def box18116_15_gram8_run0 : Option (Grid 12) := box18116_15_gram8_run0Rows.map Grid.ofRows
private theorem box18116_15_gram8_run0_eq : (box18116_15_gram7_left.bind (run row18116Orientation.signs 4 0x8640809690648064)) = box18116_15_gram8_run0 := by decide +kernel

private theorem box18116_15_gram8_run : box18116_15_gram7_left.bind (run row18116Orientation.signs 4 0x8640809690648064) = box18116_15_gram8_run0 :=
  box18116_15_gram8_run0_eq

def box18116_15_gram8 : Tree 12 := .close 4 0x8640809690648064
private theorem box18116_15_gram8_checked : box18116_15_gram8.checkToFrom row18116Orientation.signs (fun _ => false) box18116_15_gram7_left = true :=
  Tree.checkToFrom_close_eq box18116_15_gram8_run (by decide +kernel)

private def box18116_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_15_gram7_right.bind (run row18116Orientation.signs 4 0x6532634065206320))).map Grid.toRows)
private def box18116_15_gram9_run0 : Option (Grid 12) := box18116_15_gram9_run0Rows.map Grid.ofRows
private theorem box18116_15_gram9_run0_eq : (box18116_15_gram7_right.bind (run row18116Orientation.signs 4 0x6532634065206320)) = box18116_15_gram9_run0 := by decide +kernel

private theorem box18116_15_gram9_run : box18116_15_gram7_right.bind (run row18116Orientation.signs 4 0x6532634065206320) = box18116_15_gram9_run0 :=
  box18116_15_gram9_run0_eq

private def box18116_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_15_gram9_run0 0 0 4 6 (-190828345813943) false).map Grid.toRows)
private def box18116_15_gram9_left : Option (Grid 12) := box18116_15_gram9_leftRows.map Grid.ofRows
private theorem box18116_15_gram9_left_eq : splitChild? row18116Orientation.signs box18116_15_gram9_run0 0 0 4 6 (-190828345813943) false = box18116_15_gram9_left := by decide +kernel

private def box18116_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_15_gram9_run0 0 0 4 6 (-190828345813943) true).map Grid.toRows)
private def box18116_15_gram9_right : Option (Grid 12) := box18116_15_gram9_rightRows.map Grid.ofRows
private theorem box18116_15_gram9_right_eq : splitChild? row18116Orientation.signs box18116_15_gram9_run0 0 0 4 6 (-190828345813943) true = box18116_15_gram9_right := by decide +kernel

private def box18116_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_15_gram9_left.bind (run row18116Orientation.signs 3 0x619491849864))).map Grid.toRows)
private def box18116_15_gram10_run0 : Option (Grid 12) := box18116_15_gram10_run0Rows.map Grid.ofRows
private theorem box18116_15_gram10_run0_eq : (box18116_15_gram9_left.bind (run row18116Orientation.signs 3 0x619491849864)) = box18116_15_gram10_run0 := by decide +kernel

private theorem box18116_15_gram10_run : box18116_15_gram9_left.bind (run row18116Orientation.signs 3 0x619491849864) = box18116_15_gram10_run0 :=
  box18116_15_gram10_run0_eq

private def box18116_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_15_gram10_run0 0 0 0 6 (99488840502254) false).map Grid.toRows)
private def box18116_15_gram10_left : Option (Grid 12) := box18116_15_gram10_leftRows.map Grid.ofRows
private theorem box18116_15_gram10_left_eq : splitChild? row18116Orientation.signs box18116_15_gram10_run0 0 0 0 6 (99488840502254) false = box18116_15_gram10_left := by decide +kernel

private def box18116_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_15_gram10_run0 0 0 0 6 (99488840502254) true).map Grid.toRows)
private def box18116_15_gram10_right : Option (Grid 12) := box18116_15_gram10_rightRows.map Grid.ofRows
private theorem box18116_15_gram10_right_eq : splitChild? row18116Orientation.signs box18116_15_gram10_run0 0 0 0 6 (99488840502254) true = box18116_15_gram10_right := by decide +kernel

private def box18116_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_15_gram10_left.bind (run row18116Orientation.signs 3 0x316063406130))).map Grid.toRows)
private def box18116_15_gram11_run0 : Option (Grid 12) := box18116_15_gram11_run0Rows.map Grid.ofRows
private theorem box18116_15_gram11_run0_eq : (box18116_15_gram10_left.bind (run row18116Orientation.signs 3 0x316063406130)) = box18116_15_gram11_run0 := by decide +kernel

private theorem box18116_15_gram11_run : box18116_15_gram10_left.bind (run row18116Orientation.signs 3 0x316063406130) = box18116_15_gram11_run0 :=
  box18116_15_gram11_run0_eq

def box18116_15_gram11 : Tree 12 := .close 3 0x316063406130
private theorem box18116_15_gram11_checked : box18116_15_gram11.checkToFrom row18116Orientation.signs (fun _ => false) box18116_15_gram10_left = true :=
  Tree.checkToFrom_close_eq box18116_15_gram11_run (by decide +kernel)

private def box18116_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_15_gram10_right.bind (run row18116Orientation.signs 5 0x60949064906363406320))).map Grid.toRows)
private def box18116_15_gram12_run0 : Option (Grid 12) := box18116_15_gram12_run0Rows.map Grid.ofRows
private theorem box18116_15_gram12_run0_eq : (box18116_15_gram10_right.bind (run row18116Orientation.signs 5 0x60949064906363406320)) = box18116_15_gram12_run0 := by decide +kernel

private theorem box18116_15_gram12_run : box18116_15_gram10_right.bind (run row18116Orientation.signs 5 0x60949064906363406320) = box18116_15_gram12_run0 :=
  box18116_15_gram12_run0_eq

def box18116_15_gram12 : Tree 12 := .close 5 0x60949064906363406320
private theorem box18116_15_gram12_checked : box18116_15_gram12.checkToFrom row18116Orientation.signs (fun _ => false) box18116_15_gram10_right = true :=
  Tree.checkToFrom_close_eq box18116_15_gram12_run (by decide +kernel)

def box18116_15_gram10 : Tree 12 := .split 3 0x619491849864 0 6 (99488840502254) box18116_15_gram11 box18116_15_gram12
private theorem box18116_15_gram10_checked : box18116_15_gram10.checkToFrom row18116Orientation.signs (fun _ => false) box18116_15_gram9_left = true :=
  Tree.checkToFrom_split_eq box18116_15_gram10_run box18116_15_gram10_left_eq box18116_15_gram10_right_eq box18116_15_gram11_checked box18116_15_gram12_checked

private def box18116_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_15_gram9_right.bind (run row18116Orientation.signs 8 0x90649063605250425041546042606540))).map Grid.toRows)
private def box18116_15_gram13_run0 : Option (Grid 12) := box18116_15_gram13_run0Rows.map Grid.ofRows
private theorem box18116_15_gram13_run0_eq : (box18116_15_gram9_right.bind (run row18116Orientation.signs 8 0x90649063605250425041546042606540)) = box18116_15_gram13_run0 := by decide +kernel

private theorem box18116_15_gram13_run : box18116_15_gram9_right.bind (run row18116Orientation.signs 8 0x90649063605250425041546042606540) = box18116_15_gram13_run0 :=
  box18116_15_gram13_run0_eq

def box18116_15_gram13 : Tree 12 := .close 8 0x90649063605250425041546042606540
private theorem box18116_15_gram13_checked : box18116_15_gram13.checkToFrom row18116Orientation.signs (fun _ => false) box18116_15_gram9_right = true :=
  Tree.checkToFrom_close_eq box18116_15_gram13_run (by decide +kernel)

def box18116_15_gram9 : Tree 12 := .split 4 0x6532634065206320 4 6 (-190828345813943) box18116_15_gram10 box18116_15_gram13
private theorem box18116_15_gram9_checked : box18116_15_gram9.checkToFrom row18116Orientation.signs (fun _ => false) box18116_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box18116_15_gram9_run box18116_15_gram9_left_eq box18116_15_gram9_right_eq box18116_15_gram10_checked box18116_15_gram13_checked

def box18116_15_gram7 : Tree 12 := .split 0 0x0 0 6 (89544202138161) box18116_15_gram8 box18116_15_gram9
private theorem box18116_15_gram7_checked : box18116_15_gram7.checkToFrom row18116Orientation.signs (fun _ => false) box18116_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box18116_15_gram7_run box18116_15_gram7_left_eq box18116_15_gram7_right_eq box18116_15_gram8_checked box18116_15_gram9_checked

private def box18116_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_15_gram6_right.bind (run row18116Orientation.signs 6 0x908680949084986490648064))).map Grid.toRows)
private def box18116_15_gram14_run0 : Option (Grid 12) := box18116_15_gram14_run0Rows.map Grid.ofRows
private theorem box18116_15_gram14_run0_eq : (box18116_15_gram6_right.bind (run row18116Orientation.signs 6 0x908680949084986490648064)) = box18116_15_gram14_run0 := by decide +kernel

private theorem box18116_15_gram14_run : box18116_15_gram6_right.bind (run row18116Orientation.signs 6 0x908680949084986490648064) = box18116_15_gram14_run0 :=
  box18116_15_gram14_run0_eq

def box18116_15_gram14 : Tree 12 := .close 6 0x908680949084986490648064
private theorem box18116_15_gram14_checked : box18116_15_gram14.checkToFrom row18116Orientation.signs (fun _ => false) box18116_15_gram6_right = true :=
  Tree.checkToFrom_close_eq box18116_15_gram14_run (by decide +kernel)

def box18116_15_gram6 : Tree 12 := .split 0 0x0 4 6 (-171957833978447) box18116_15_gram7 box18116_15_gram14
private theorem box18116_15_gram6_checked : box18116_15_gram6.checkToFrom row18116Orientation.signs (fun _ => false) box18116_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box18116_15_gram6_run box18116_15_gram6_left_eq box18116_15_gram6_right_eq box18116_15_gram7_checked box18116_15_gram14_checked

def box18116_15_gram2 : Tree 12 := .split 0 0x0 0 6 (69654925409975) box18116_15_gram3 box18116_15_gram6
private theorem box18116_15_gram2_checked : box18116_15_gram2.checkToFrom row18116Orientation.signs (fun _ => false) box18116_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box18116_15_gram2_run box18116_15_gram2_left_eq box18116_15_gram2_right_eq box18116_15_gram3_checked box18116_15_gram6_checked

private def box18116_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_15_gram1_right.bind (run row18116Orientation.signs 14 0x74607640743076a8a7987496a69498647064647363526052a6406540))).map Grid.toRows)
private def box18116_15_gram15_run0 : Option (Grid 12) := box18116_15_gram15_run0Rows.map Grid.ofRows
private theorem box18116_15_gram15_run0_eq : (box18116_15_gram1_right.bind (run row18116Orientation.signs 14 0x74607640743076a8a7987496a69498647064647363526052a6406540)) = box18116_15_gram15_run0 := by decide +kernel

private theorem box18116_15_gram15_run : box18116_15_gram1_right.bind (run row18116Orientation.signs 14 0x74607640743076a8a7987496a69498647064647363526052a6406540) = box18116_15_gram15_run0 :=
  box18116_15_gram15_run0_eq

def box18116_15_gram15 : Tree 12 := .close 14 0x74607640743076a8a7987496a69498647064647363526052a6406540
private theorem box18116_15_gram15_checked : box18116_15_gram15.checkToFrom row18116Orientation.signs (fun _ => false) box18116_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box18116_15_gram15_run (by decide +kernel)

def box18116_15_gram1 : Tree 12 := .split 13 0xa0525410a2545021213042102153321021532130321021536320 4 6 (-134216810307455) box18116_15_gram2 box18116_15_gram15
private theorem box18116_15_gram1_checked : box18116_15_gram1.checkToFrom row18116Orientation.signs (fun _ => false) box18116_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box18116_15_gram1_run box18116_15_gram1_left_eq box18116_15_gram1_right_eq box18116_15_gram2_checked box18116_15_gram15_checked

private def box18116_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_15_gram0_right.bind (run row18116Orientation.signs 29 0x50212130421032106397976392636453215321305410321063979763215350212130321063979763215365322130321063972153506263203210))).map Grid.toRows)
private def box18116_15_gram16_run0 : Option (Grid 12) := box18116_15_gram16_run0Rows.map Grid.ofRows
private theorem box18116_15_gram16_run0_eq : (box18116_15_gram0_right.bind (run row18116Orientation.signs 29 0x50212130421032106397976392636453215321305410321063979763215350212130321063979763215365322130321063972153506263203210)) = box18116_15_gram16_run0 := by decide +kernel

private theorem box18116_15_gram16_run : box18116_15_gram0_right.bind (run row18116Orientation.signs 29 0x50212130421032106397976392636453215321305410321063979763215350212130321063979763215365322130321063972153506263203210) = box18116_15_gram16_run0 :=
  box18116_15_gram16_run0_eq

private def box18116_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_15_gram16_run0 0 0 4 6 (-134997383490570) false).map Grid.toRows)
private def box18116_15_gram16_left : Option (Grid 12) := box18116_15_gram16_leftRows.map Grid.ofRows
private theorem box18116_15_gram16_left_eq : splitChild? row18116Orientation.signs box18116_15_gram16_run0 0 0 4 6 (-134997383490570) false = box18116_15_gram16_left := by decide +kernel

private def box18116_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_15_gram16_run0 0 0 4 6 (-134997383490570) true).map Grid.toRows)
private def box18116_15_gram16_right : Option (Grid 12) := box18116_15_gram16_rightRows.map Grid.ofRows
private theorem box18116_15_gram16_right_eq : splitChild? row18116Orientation.signs box18116_15_gram16_run0 0 0 4 6 (-134997383490570) true = box18116_15_gram16_right := by decide +kernel

private theorem box18116_15_gram17_run : box18116_15_gram16_left.bind (run row18116Orientation.signs 0 0x0) = box18116_15_gram16_left :=
  run_from_zero row18116Orientation.signs 0 box18116_15_gram16_left

private def box18116_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_15_gram16_left 0 0 0 6 (149210847602627) false).map Grid.toRows)
private def box18116_15_gram17_left : Option (Grid 12) := box18116_15_gram17_leftRows.map Grid.ofRows
private theorem box18116_15_gram17_left_eq : splitChild? row18116Orientation.signs box18116_15_gram16_left 0 0 0 6 (149210847602627) false = box18116_15_gram17_left := by decide +kernel

private def box18116_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_15_gram16_left 0 0 0 6 (149210847602627) true).map Grid.toRows)
private def box18116_15_gram17_right : Option (Grid 12) := box18116_15_gram17_rightRows.map Grid.ofRows
private theorem box18116_15_gram17_right_eq : splitChild? row18116Orientation.signs box18116_15_gram16_left 0 0 0 6 (149210847602627) true = box18116_15_gram17_right := by decide +kernel

private theorem box18116_15_gram18_run : box18116_15_gram17_left.bind (run row18116Orientation.signs 0 0x0) = box18116_15_gram17_left :=
  run_from_zero row18116Orientation.signs 0 box18116_15_gram17_left

private def box18116_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_15_gram17_left 0 0 4 6 (-172348120570005) false).map Grid.toRows)
private def box18116_15_gram18_left : Option (Grid 12) := box18116_15_gram18_leftRows.map Grid.ofRows
private theorem box18116_15_gram18_left_eq : splitChild? row18116Orientation.signs box18116_15_gram17_left 0 0 4 6 (-172348120570005) false = box18116_15_gram18_left := by decide +kernel

private def box18116_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_15_gram17_left 0 0 4 6 (-172348120570005) true).map Grid.toRows)
private def box18116_15_gram18_right : Option (Grid 12) := box18116_15_gram18_rightRows.map Grid.ofRows
private theorem box18116_15_gram18_right_eq : splitChild? row18116Orientation.signs box18116_15_gram17_left 0 0 4 6 (-172348120570005) true = box18116_15_gram18_right := by decide +kernel

private def box18116_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_15_gram18_left.bind (run row18116Orientation.signs 7 0xb697b39782968394986492636340))).map Grid.toRows)
private def box18116_15_gram19_run0 : Option (Grid 12) := box18116_15_gram19_run0Rows.map Grid.ofRows
private theorem box18116_15_gram19_run0_eq : (box18116_15_gram18_left.bind (run row18116Orientation.signs 7 0xb697b39782968394986492636340)) = box18116_15_gram19_run0 := by decide +kernel

private theorem box18116_15_gram19_run : box18116_15_gram18_left.bind (run row18116Orientation.signs 7 0xb697b39782968394986492636340) = box18116_15_gram19_run0 :=
  box18116_15_gram19_run0_eq

private def box18116_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_15_gram19_run0 0 0 0 6 (129322163234487) false).map Grid.toRows)
private def box18116_15_gram19_left : Option (Grid 12) := box18116_15_gram19_leftRows.map Grid.ofRows
private theorem box18116_15_gram19_left_eq : splitChild? row18116Orientation.signs box18116_15_gram19_run0 0 0 0 6 (129322163234487) false = box18116_15_gram19_left := by decide +kernel

private def box18116_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_15_gram19_run0 0 0 0 6 (129322163234487) true).map Grid.toRows)
private def box18116_15_gram19_right : Option (Grid 12) := box18116_15_gram19_rightRows.map Grid.ofRows
private theorem box18116_15_gram19_right_eq : splitChild? row18116Orientation.signs box18116_15_gram19_run0 0 0 0 6 (129322163234487) true = box18116_15_gram19_right := by decide +kernel

private def box18116_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_15_gram19_left.bind (run row18116Orientation.signs 32 0x21a5a265a673a143a3526532a251a240324021404210a387a187a08742866384a274a074a15472637143214370438062a05282717480a74083403240743072302130831042104286a265a0747263215370438062a0526532827174807260324074307230213042104286a2652153704380626532829074809840324021304210428692632153806290418290984032404286806291328271807182907260926372639063706380626340))).map Grid.toRows)
private def box18116_15_gram20_run0 : Option (Grid 12) := box18116_15_gram20_run0Rows.map Grid.ofRows
private theorem box18116_15_gram20_run0_eq : (box18116_15_gram19_left.bind (run row18116Orientation.signs 32 0x21a5a265a673a143a3526532a251a240324021404210a387a187a08742866384a274a074a15472637143214370438062a05282717480a74083403240743072302130831042104286a265a0747263215370438062a0526532827174807260324074307230213042104286a2652153704380626532829074809840324021304210428692632153806290418290984032404286806291328271807182907260926372639063706380626340)) = box18116_15_gram20_run0 := by decide +kernel

private def box18116_15_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_15_gram20_run0.bind (run row18116Orientation.signs 32 0x21a5a265a673a143a3526532a251a240324021404210a387a187a08742866384a274a074a15472637143214370438062a05282717480a74083403240743072302130831042104286a265a0747263215370438062a0526532827174807260324074307230213042104286))).map Grid.toRows)
private def box18116_15_gram20_run32 : Option (Grid 12) := box18116_15_gram20_run32Rows.map Grid.ofRows
private theorem box18116_15_gram20_run32_eq : (box18116_15_gram20_run0.bind (run row18116Orientation.signs 32 0x21a5a265a673a143a3526532a251a240324021404210a387a187a08742866384a274a074a15472637143214370438062a05282717480a74083403240743072302130831042104286a265a0747263215370438062a0526532827174807260324074307230213042104286)) = box18116_15_gram20_run32 := by decide +kernel

private def box18116_15_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_15_gram20_run32.bind (run row18116Orientation.signs 21 0x21a5a265a673a143a3526532a251a240324021404210a387a187a08742866384a274a074a15472637143))).map Grid.toRows)
private def box18116_15_gram20_run64 : Option (Grid 12) := box18116_15_gram20_run64Rows.map Grid.ofRows
private theorem box18116_15_gram20_run64_eq : (box18116_15_gram20_run32.bind (run row18116Orientation.signs 21 0x21a5a265a673a143a3526532a251a240324021404210a387a187a08742866384a274a074a15472637143)) = box18116_15_gram20_run64 := by decide +kernel

private theorem box18116_15_gram20_run : box18116_15_gram19_left.bind (run row18116Orientation.signs 85 0x21a5a265a673a143a3526532a251a240324021404210a387a187a08742866384a274a074a15472637143214370438062a05282717480a74083403240743072302130831042104286a265a0747263215370438062a0526532827174807260324074307230213042104286a2652153704380626532829074809840324021304210428692632153806290418290984032404286806291328271807182907260926372639063706380626340) = box18116_15_gram20_run64 :=
  run_from_eq row18116Orientation.signs 32 53 0x21a5a265a673a143a3526532a251a240324021404210a387a187a08742866384a274a074a15472637143214370438062a05282717480a74083403240743072302130831042104286a265a0747263215370438062a0526532827174807260324074307230213042104286a2652153704380626532829074809840324021304210428692632153806290418290984032404286806291328271807182907260926372639063706380626340 box18116_15_gram20_run0_eq (run_from_eq row18116Orientation.signs 32 21 0x21a5a265a673a143a3526532a251a240324021404210a387a187a08742866384a274a074a15472637143214370438062a05282717480a74083403240743072302130831042104286a265a0747263215370438062a0526532827174807260324074307230213042104286 box18116_15_gram20_run32_eq (box18116_15_gram20_run64_eq))

def box18116_15_gram20 : Tree 12 := .close 85 0x21a5a265a673a143a3526532a251a240324021404210a387a187a08742866384a274a074a15472637143214370438062a05282717480a74083403240743072302130831042104286a265a0747263215370438062a0526532827174807260324074307230213042104286a2652153704380626532829074809840324021304210428692632153806290418290984032404286806291328271807182907260926372639063706380626340
private theorem box18116_15_gram20_checked : box18116_15_gram20.checkToFrom row18116Orientation.signs (fun _ => false) box18116_15_gram19_left = true :=
  Tree.checkToFrom_close_eq box18116_15_gram20_run (by decide +kernel)

private def box18116_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_15_gram19_right.bind (run row18116Orientation.signs 32 0x70545473746376537453748075baa765a693b5638062a3528290541075bab697b397a387a265a7b49763b56375637463926390637063906280625062653263406320))).map Grid.toRows)
private def box18116_15_gram21_run0 : Option (Grid 12) := box18116_15_gram21_run0Rows.map Grid.ofRows
private theorem box18116_15_gram21_run0_eq : (box18116_15_gram19_right.bind (run row18116Orientation.signs 32 0x70545473746376537453748075baa765a693b5638062a3528290541075bab697b397a387a265a7b49763b56375637463926390637063906280625062653263406320)) = box18116_15_gram21_run0 := by decide +kernel

private def box18116_15_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_15_gram21_run0.bind (run row18116Orientation.signs 1 0x7054))).map Grid.toRows)
private def box18116_15_gram21_run32 : Option (Grid 12) := box18116_15_gram21_run32Rows.map Grid.ofRows
private theorem box18116_15_gram21_run32_eq : (box18116_15_gram21_run0.bind (run row18116Orientation.signs 1 0x7054)) = box18116_15_gram21_run32 := by decide +kernel

private theorem box18116_15_gram21_run : box18116_15_gram19_right.bind (run row18116Orientation.signs 33 0x70545473746376537453748075baa765a693b5638062a3528290541075bab697b397a387a265a7b49763b56375637463926390637063906280625062653263406320) = box18116_15_gram21_run32 :=
  run_from_eq row18116Orientation.signs 32 1 0x70545473746376537453748075baa765a693b5638062a3528290541075bab697b397a387a265a7b49763b56375637463926390637063906280625062653263406320 box18116_15_gram21_run0_eq (box18116_15_gram21_run32_eq)

def box18116_15_gram21 : Tree 12 := .close 33 0x70545473746376537453748075baa765a693b5638062a3528290541075bab697b397a387a265a7b49763b56375637463926390637063906280625062653263406320
private theorem box18116_15_gram21_checked : box18116_15_gram21.checkToFrom row18116Orientation.signs (fun _ => false) box18116_15_gram19_right = true :=
  Tree.checkToFrom_close_eq box18116_15_gram21_run (by decide +kernel)

def box18116_15_gram19 : Tree 12 := .split 7 0xb697b39782968394986492636340 0 6 (129322163234487) box18116_15_gram20 box18116_15_gram21
private theorem box18116_15_gram19_checked : box18116_15_gram19.checkToFrom row18116Orientation.signs (fun _ => false) box18116_15_gram18_left = true :=
  Tree.checkToFrom_split_eq box18116_15_gram19_run box18116_15_gram19_left_eq box18116_15_gram19_right_eq box18116_15_gram20_checked box18116_15_gram21_checked

private def box18116_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_15_gram18_right.bind (run row18116Orientation.signs 17 0x64204210428682949263214360424231324042104286829492632153324042969864))).map Grid.toRows)
private def box18116_15_gram22_run0 : Option (Grid 12) := box18116_15_gram22_run0Rows.map Grid.ofRows
private theorem box18116_15_gram22_run0_eq : (box18116_15_gram18_right.bind (run row18116Orientation.signs 17 0x64204210428682949263214360424231324042104286829492632153324042969864)) = box18116_15_gram22_run0 := by decide +kernel

private theorem box18116_15_gram22_run : box18116_15_gram18_right.bind (run row18116Orientation.signs 17 0x64204210428682949263214360424231324042104286829492632153324042969864) = box18116_15_gram22_run0 :=
  box18116_15_gram22_run0_eq

def box18116_15_gram22 : Tree 12 := .close 17 0x64204210428682949263214360424231324042104286829492632153324042969864
private theorem box18116_15_gram22_checked : box18116_15_gram22.checkToFrom row18116Orientation.signs (fun _ => false) box18116_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box18116_15_gram22_run (by decide +kernel)

def box18116_15_gram18 : Tree 12 := .split 0 0x0 4 6 (-172348120570005) box18116_15_gram19 box18116_15_gram22
private theorem box18116_15_gram18_checked : box18116_15_gram18.checkToFrom row18116Orientation.signs (fun _ => false) box18116_15_gram17_left = true :=
  Tree.checkToFrom_split_eq box18116_15_gram18_run box18116_15_gram18_left_eq box18116_15_gram18_right_eq box18116_15_gram19_checked box18116_15_gram22_checked

private def box18116_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_15_gram17_right.bind (run row18116Orientation.signs 32 0x10a5a16550a46194a05454a3a693a653a4536453a1439143a0439362a3526152a052653291323240923054105310a3b7b3974286b3768276a265a7b4b6937693976374637263645393629062506265326320))).map Grid.toRows)
private def box18116_15_gram23_run0 : Option (Grid 12) := box18116_15_gram23_run0Rows.map Grid.ofRows
private theorem box18116_15_gram23_run0_eq : (box18116_15_gram17_right.bind (run row18116Orientation.signs 32 0x10a5a16550a46194a05454a3a693a653a4536453a1439143a0439362a3526152a052653291323240923054105310a3b7b3974286b3768276a265a7b4b6937693976374637263645393629062506265326320)) = box18116_15_gram23_run0 := by decide +kernel

private def box18116_15_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_15_gram23_run0.bind (run row18116Orientation.signs 9 0x10a5a16550a46194a05454a3a693a653a453))).map Grid.toRows)
private def box18116_15_gram23_run32 : Option (Grid 12) := box18116_15_gram23_run32Rows.map Grid.ofRows
private theorem box18116_15_gram23_run32_eq : (box18116_15_gram23_run0.bind (run row18116Orientation.signs 9 0x10a5a16550a46194a05454a3a693a653a453)) = box18116_15_gram23_run32 := by decide +kernel

private theorem box18116_15_gram23_run : box18116_15_gram17_right.bind (run row18116Orientation.signs 41 0x10a5a16550a46194a05454a3a693a653a4536453a1439143a0439362a3526152a052653291323240923054105310a3b7b3974286b3768276a265a7b4b6937693976374637263645393629062506265326320) = box18116_15_gram23_run32 :=
  run_from_eq row18116Orientation.signs 32 9 0x10a5a16550a46194a05454a3a693a653a4536453a1439143a0439362a3526152a052653291323240923054105310a3b7b3974286b3768276a265a7b4b6937693976374637263645393629062506265326320 box18116_15_gram23_run0_eq (box18116_15_gram23_run32_eq)

def box18116_15_gram23 : Tree 12 := .close 41 0x10a5a16550a46194a05454a3a693a653a4536453a1439143a0439362a3526152a052653291323240923054105310a3b7b3974286b3768276a265a7b4b6937693976374637263645393629062506265326320
private theorem box18116_15_gram23_checked : box18116_15_gram23.checkToFrom row18116Orientation.signs (fun _ => false) box18116_15_gram17_right = true :=
  Tree.checkToFrom_close_eq box18116_15_gram23_run (by decide +kernel)

def box18116_15_gram17 : Tree 12 := .split 0 0x0 0 6 (149210847602627) box18116_15_gram18 box18116_15_gram23
private theorem box18116_15_gram17_checked : box18116_15_gram17.checkToFrom row18116Orientation.signs (fun _ => false) box18116_15_gram16_left = true :=
  Tree.checkToFrom_split_eq box18116_15_gram17_run box18116_15_gram17_left_eq box18116_15_gram17_right_eq box18116_15_gram18_checked box18116_15_gram23_checked

private def box18116_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_15_gram16_right.bind (run row18116Orientation.signs 4 0x4296928682949864))).map Grid.toRows)
private def box18116_15_gram24_run0 : Option (Grid 12) := box18116_15_gram24_run0Rows.map Grid.ofRows
private theorem box18116_15_gram24_run0_eq : (box18116_15_gram16_right.bind (run row18116Orientation.signs 4 0x4296928682949864)) = box18116_15_gram24_run0 := by decide +kernel

private theorem box18116_15_gram24_run : box18116_15_gram16_right.bind (run row18116Orientation.signs 4 0x4296928682949864) = box18116_15_gram24_run0 :=
  box18116_15_gram24_run0_eq

def box18116_15_gram24 : Tree 12 := .close 4 0x4296928682949864
private theorem box18116_15_gram24_checked : box18116_15_gram24.checkToFrom row18116Orientation.signs (fun _ => false) box18116_15_gram16_right = true :=
  Tree.checkToFrom_close_eq box18116_15_gram24_run (by decide +kernel)

def box18116_15_gram16 : Tree 12 := .split 29 0x50212130421032106397976392636453215321305410321063979763215350212130321063979763215365322130321063972153506263203210 4 6 (-134997383490570) box18116_15_gram17 box18116_15_gram24
private theorem box18116_15_gram16_checked : box18116_15_gram16.checkToFrom row18116Orientation.signs (fun _ => false) box18116_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box18116_15_gram16_run box18116_15_gram16_left_eq box18116_15_gram16_right_eq box18116_15_gram17_checked box18116_15_gram24_checked

def box18116_15_gram0 : Tree 12 := .split 25 0x423121303210215321303210215354a142302130321098a4a394749342532153904374817081a04180417531723021303210 0 6 (109433478866348) box18116_15_gram1 box18116_15_gram16
private theorem box18116_15_gram0_checked : box18116_15_gram0.checkToFrom row18116Orientation.signs (fun _ => false) box18116_15_start = true :=
  Tree.checkToFrom_split_eq box18116_15_gram0_run box18116_15_gram0_left_eq box18116_15_gram0_right_eq box18116_15_gram1_checked box18116_15_gram16_checked

def box18116_15 : CoherenceTree 12 := .box box18116_15_gram0

theorem box18116_15_checked : box18116_15.withAngles row18116Pattern row18116Orientation.signs row18116Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18116Pattern) (s := row18116Orientation.signs) (cuts := row18116Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box18116_15_gram0)
    box18116_15_start_eq box18116_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
