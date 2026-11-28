module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12907Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12907Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12907 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12907_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12907Pattern row12907Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box12907_12_start : Option (Grid 12) := box12907_12_startRows.map Grid.ofRows
private theorem box12907_12_start_eq : (some (angleStart row12907Pattern row12907Cuts (208221114021707, 208590549928640))) = box12907_12_start := by decide +kernel

private def box12907_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12907_12_start.bind (run row12907Orientation.signs 8 0x2130321021303210213032108295b083))).map Grid.toRows)
private def box12907_12_gram0_run0 : Option (Grid 12) := box12907_12_gram0_run0Rows.map Grid.ofRows
private theorem box12907_12_gram0_run0_eq : (box12907_12_start.bind (run row12907Orientation.signs 8 0x2130321021303210213032108295b083)) = box12907_12_gram0_run0 := by decide +kernel

private theorem box12907_12_gram0_run : box12907_12_start.bind (run row12907Orientation.signs 8 0x2130321021303210213032108295b083) = box12907_12_gram0_run0 :=
  box12907_12_gram0_run0_eq

private def box12907_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12907Orientation.signs box12907_12_gram0_run0 0 0 3 4 (113718984572452) false).map Grid.toRows)
private def box12907_12_gram0_left : Option (Grid 12) := box12907_12_gram0_leftRows.map Grid.ofRows
private theorem box12907_12_gram0_left_eq : splitChild? row12907Orientation.signs box12907_12_gram0_run0 0 0 3 4 (113718984572452) false = box12907_12_gram0_left := by decide +kernel

private def box12907_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12907Orientation.signs box12907_12_gram0_run0 0 0 3 4 (113718984572452) true).map Grid.toRows)
private def box12907_12_gram0_right : Option (Grid 12) := box12907_12_gram0_rightRows.map Grid.ofRows
private theorem box12907_12_gram0_right_eq : splitChild? row12907Orientation.signs box12907_12_gram0_run0 0 0 3 4 (113718984572452) true = box12907_12_gram0_right := by decide +kernel

private theorem box12907_12_gram1_run : box12907_12_gram0_left.bind (run row12907Orientation.signs 0 0x0) = box12907_12_gram0_left :=
  run_from_zero row12907Orientation.signs 0 box12907_12_gram0_left

private def box12907_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12907Orientation.signs box12907_12_gram0_left 0 0 3 4 (70153573028455) false).map Grid.toRows)
private def box12907_12_gram1_left : Option (Grid 12) := box12907_12_gram1_leftRows.map Grid.ofRows
private theorem box12907_12_gram1_left_eq : splitChild? row12907Orientation.signs box12907_12_gram0_left 0 0 3 4 (70153573028455) false = box12907_12_gram1_left := by decide +kernel

private def box12907_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12907Orientation.signs box12907_12_gram0_left 0 0 3 4 (70153573028455) true).map Grid.toRows)
private def box12907_12_gram1_right : Option (Grid 12) := box12907_12_gram1_rightRows.map Grid.ofRows
private theorem box12907_12_gram1_right_eq : splitChild? row12907Orientation.signs box12907_12_gram0_left 0 0 3 4 (70153573028455) true = box12907_12_gram1_right := by decide +kernel

private def box12907_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12907_12_gram1_left.bind (run row12907Orientation.signs 1 0x8143))).map Grid.toRows)
private def box12907_12_gram2_run0 : Option (Grid 12) := box12907_12_gram2_run0Rows.map Grid.ofRows
private theorem box12907_12_gram2_run0_eq : (box12907_12_gram1_left.bind (run row12907Orientation.signs 1 0x8143)) = box12907_12_gram2_run0 := by decide +kernel

private theorem box12907_12_gram2_run : box12907_12_gram1_left.bind (run row12907Orientation.signs 1 0x8143) = box12907_12_gram2_run0 :=
  box12907_12_gram2_run0_eq

private def box12907_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12907Orientation.signs box12907_12_gram2_run0 0 0 1 7 (50124754823910) false).map Grid.toRows)
private def box12907_12_gram2_left : Option (Grid 12) := box12907_12_gram2_leftRows.map Grid.ofRows
private theorem box12907_12_gram2_left_eq : splitChild? row12907Orientation.signs box12907_12_gram2_run0 0 0 1 7 (50124754823910) false = box12907_12_gram2_left := by decide +kernel

private def box12907_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12907Orientation.signs box12907_12_gram2_run0 0 0 1 7 (50124754823910) true).map Grid.toRows)
private def box12907_12_gram2_right : Option (Grid 12) := box12907_12_gram2_rightRows.map Grid.ofRows
private theorem box12907_12_gram2_right_eq : splitChild? row12907Orientation.signs box12907_12_gram2_run0 0 0 1 7 (50124754823910) true = box12907_12_gram2_right := by decide +kernel

private theorem box12907_12_gram3_run : box12907_12_gram2_left.bind (run row12907Orientation.signs 0 0x0) = box12907_12_gram2_left :=
  run_from_zero row12907Orientation.signs 0 box12907_12_gram2_left

private def box12907_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12907Orientation.signs box12907_12_gram2_left 0 0 3 4 (48370867256456) false).map Grid.toRows)
private def box12907_12_gram3_left : Option (Grid 12) := box12907_12_gram3_leftRows.map Grid.ofRows
private theorem box12907_12_gram3_left_eq : splitChild? row12907Orientation.signs box12907_12_gram2_left 0 0 3 4 (48370867256456) false = box12907_12_gram3_left := by decide +kernel

private def box12907_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12907Orientation.signs box12907_12_gram2_left 0 0 3 4 (48370867256456) true).map Grid.toRows)
private def box12907_12_gram3_right : Option (Grid 12) := box12907_12_gram3_rightRows.map Grid.ofRows
private theorem box12907_12_gram3_right_eq : splitChild? row12907Orientation.signs box12907_12_gram2_left 0 0 3 4 (48370867256456) true = box12907_12_gram3_right := by decide +kernel

private def box12907_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12907_12_gram3_left.bind (run row12907Orientation.signs 4 0x4210b48381434031))).map Grid.toRows)
private def box12907_12_gram4_run0 : Option (Grid 12) := box12907_12_gram4_run0Rows.map Grid.ofRows
private theorem box12907_12_gram4_run0_eq : (box12907_12_gram3_left.bind (run row12907Orientation.signs 4 0x4210b48381434031)) = box12907_12_gram4_run0 := by decide +kernel

private theorem box12907_12_gram4_run : box12907_12_gram3_left.bind (run row12907Orientation.signs 4 0x4210b48381434031) = box12907_12_gram4_run0 :=
  box12907_12_gram4_run0_eq

private def box12907_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12907Orientation.signs box12907_12_gram4_run0 0 0 1 7 (38356458154184) false).map Grid.toRows)
private def box12907_12_gram4_left : Option (Grid 12) := box12907_12_gram4_leftRows.map Grid.ofRows
private theorem box12907_12_gram4_left_eq : splitChild? row12907Orientation.signs box12907_12_gram4_run0 0 0 1 7 (38356458154184) false = box12907_12_gram4_left := by decide +kernel

private def box12907_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12907Orientation.signs box12907_12_gram4_run0 0 0 1 7 (38356458154184) true).map Grid.toRows)
private def box12907_12_gram4_right : Option (Grid 12) := box12907_12_gram4_rightRows.map Grid.ofRows
private theorem box12907_12_gram4_right_eq : splitChild? row12907Orientation.signs box12907_12_gram4_run0 0 0 1 7 (38356458154184) true = box12907_12_gram4_right := by decide +kernel

private def box12907_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12907_12_gram4_left.bind (run row12907Orientation.signs 1 0xb173))).map Grid.toRows)
private def box12907_12_gram5_run0 : Option (Grid 12) := box12907_12_gram5_run0Rows.map Grid.ofRows
private theorem box12907_12_gram5_run0_eq : (box12907_12_gram4_left.bind (run row12907Orientation.signs 1 0xb173)) = box12907_12_gram5_run0 := by decide +kernel

private theorem box12907_12_gram5_run : box12907_12_gram4_left.bind (run row12907Orientation.signs 1 0xb173) = box12907_12_gram5_run0 :=
  box12907_12_gram5_run0_eq

private def box12907_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12907Orientation.signs box12907_12_gram5_run0 0 0 3 4 (37479514370457) false).map Grid.toRows)
private def box12907_12_gram5_left : Option (Grid 12) := box12907_12_gram5_leftRows.map Grid.ofRows
private theorem box12907_12_gram5_left_eq : splitChild? row12907Orientation.signs box12907_12_gram5_run0 0 0 3 4 (37479514370457) false = box12907_12_gram5_left := by decide +kernel

private def box12907_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12907Orientation.signs box12907_12_gram5_run0 0 0 3 4 (37479514370457) true).map Grid.toRows)
private def box12907_12_gram5_right : Option (Grid 12) := box12907_12_gram5_rightRows.map Grid.ofRows
private theorem box12907_12_gram5_right_eq : splitChild? row12907Orientation.signs box12907_12_gram5_run0 0 0 3 4 (37479514370457) true = box12907_12_gram5_right := by decide +kernel

private def box12907_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12907_12_gram5_left.bind (run row12907Orientation.signs 10 0x42b3324042b5b243324042b5b483b243b4314031))).map Grid.toRows)
private def box12907_12_gram6_run0 : Option (Grid 12) := box12907_12_gram6_run0Rows.map Grid.ofRows
private theorem box12907_12_gram6_run0_eq : (box12907_12_gram5_left.bind (run row12907Orientation.signs 10 0x42b3324042b5b243324042b5b483b243b4314031)) = box12907_12_gram6_run0 := by decide +kernel

private theorem box12907_12_gram6_run : box12907_12_gram5_left.bind (run row12907Orientation.signs 10 0x42b3324042b5b243324042b5b483b243b4314031) = box12907_12_gram6_run0 :=
  box12907_12_gram6_run0_eq

def box12907_12_gram6 : Tree 12 := .close 10 0x42b3324042b5b243324042b5b483b243b4314031
private theorem box12907_12_gram6_checked : box12907_12_gram6.checkToFrom row12907Orientation.signs (fun _ => false) box12907_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box12907_12_gram6_run (by decide +kernel)

private def box12907_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12907_12_gram5_right.bind (run row12907Orientation.signs 8 0x312032b4b243b4323240214042104031))).map Grid.toRows)
private def box12907_12_gram7_run0 : Option (Grid 12) := box12907_12_gram7_run0Rows.map Grid.ofRows
private theorem box12907_12_gram7_run0_eq : (box12907_12_gram5_right.bind (run row12907Orientation.signs 8 0x312032b4b243b4323240214042104031)) = box12907_12_gram7_run0 := by decide +kernel

private theorem box12907_12_gram7_run : box12907_12_gram5_right.bind (run row12907Orientation.signs 8 0x312032b4b243b4323240214042104031) = box12907_12_gram7_run0 :=
  box12907_12_gram7_run0_eq

def box12907_12_gram7 : Tree 12 := .close 8 0x312032b4b243b4323240214042104031
private theorem box12907_12_gram7_checked : box12907_12_gram7.checkToFrom row12907Orientation.signs (fun _ => false) box12907_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box12907_12_gram7_run (by decide +kernel)

def box12907_12_gram5 : Tree 12 := .split 1 0xb173 3 4 (37479514370457) box12907_12_gram6 box12907_12_gram7
private theorem box12907_12_gram5_checked : box12907_12_gram5.checkToFrom row12907Orientation.signs (fun _ => false) box12907_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box12907_12_gram5_run box12907_12_gram5_left_eq box12907_12_gram5_right_eq box12907_12_gram6_checked box12907_12_gram7_checked

private def box12907_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12907_12_gram4_right.bind (run row12907Orientation.signs 4 0xb031b173b1838173))).map Grid.toRows)
private def box12907_12_gram8_run0 : Option (Grid 12) := box12907_12_gram8_run0Rows.map Grid.ofRows
private theorem box12907_12_gram8_run0_eq : (box12907_12_gram4_right.bind (run row12907Orientation.signs 4 0xb031b173b1838173)) = box12907_12_gram8_run0 := by decide +kernel

private theorem box12907_12_gram8_run : box12907_12_gram4_right.bind (run row12907Orientation.signs 4 0xb031b173b1838173) = box12907_12_gram8_run0 :=
  box12907_12_gram8_run0_eq

private def box12907_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12907Orientation.signs box12907_12_gram8_run0 0 0 3 4 (37479514370457) false).map Grid.toRows)
private def box12907_12_gram8_left : Option (Grid 12) := box12907_12_gram8_leftRows.map Grid.ofRows
private theorem box12907_12_gram8_left_eq : splitChild? row12907Orientation.signs box12907_12_gram8_run0 0 0 3 4 (37479514370457) false = box12907_12_gram8_left := by decide +kernel

private def box12907_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12907Orientation.signs box12907_12_gram8_run0 0 0 3 4 (37479514370457) true).map Grid.toRows)
private def box12907_12_gram8_right : Option (Grid 12) := box12907_12_gram8_rightRows.map Grid.ofRows
private theorem box12907_12_gram8_right_eq : splitChild? row12907Orientation.signs box12907_12_gram8_run0 0 0 3 4 (37479514370457) true = box12907_12_gram8_right := by decide +kernel

private def box12907_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12907_12_gram8_left.bind (run row12907Orientation.signs 22 0x432032b442b3b432421021b321b02130b243324042a8823132404210213032404210213032404210b4834031))).map Grid.toRows)
private def box12907_12_gram9_run0 : Option (Grid 12) := box12907_12_gram9_run0Rows.map Grid.ofRows
private theorem box12907_12_gram9_run0_eq : (box12907_12_gram8_left.bind (run row12907Orientation.signs 22 0x432032b442b3b432421021b321b02130b243324042a8823132404210213032404210213032404210b4834031)) = box12907_12_gram9_run0 := by decide +kernel

private theorem box12907_12_gram9_run : box12907_12_gram8_left.bind (run row12907Orientation.signs 22 0x432032b442b3b432421021b321b02130b243324042a8823132404210213032404210213032404210b4834031) = box12907_12_gram9_run0 :=
  box12907_12_gram9_run0_eq

def box12907_12_gram9 : Tree 12 := .close 22 0x432032b442b3b432421021b321b02130b243324042a8823132404210213032404210213032404210b4834031
private theorem box12907_12_gram9_checked : box12907_12_gram9.checkToFrom row12907Orientation.signs (fun _ => false) box12907_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box12907_12_gram9_run (by decide +kernel)

private def box12907_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12907_12_gram8_right.bind (run row12907Orientation.signs 6 0xb43232404210b48384314031))).map Grid.toRows)
private def box12907_12_gram10_run0 : Option (Grid 12) := box12907_12_gram10_run0Rows.map Grid.ofRows
private theorem box12907_12_gram10_run0_eq : (box12907_12_gram8_right.bind (run row12907Orientation.signs 6 0xb43232404210b48384314031)) = box12907_12_gram10_run0 := by decide +kernel

private theorem box12907_12_gram10_run : box12907_12_gram8_right.bind (run row12907Orientation.signs 6 0xb43232404210b48384314031) = box12907_12_gram10_run0 :=
  box12907_12_gram10_run0_eq

def box12907_12_gram10 : Tree 12 := .close 6 0xb43232404210b48384314031
private theorem box12907_12_gram10_checked : box12907_12_gram10.checkToFrom row12907Orientation.signs (fun _ => false) box12907_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box12907_12_gram10_run (by decide +kernel)

def box12907_12_gram8 : Tree 12 := .split 4 0xb031b173b1838173 3 4 (37479514370457) box12907_12_gram9 box12907_12_gram10
private theorem box12907_12_gram8_checked : box12907_12_gram8.checkToFrom row12907Orientation.signs (fun _ => false) box12907_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box12907_12_gram8_run box12907_12_gram8_left_eq box12907_12_gram8_right_eq box12907_12_gram9_checked box12907_12_gram10_checked

def box12907_12_gram4 : Tree 12 := .split 4 0x4210b48381434031 1 7 (38356458154184) box12907_12_gram5 box12907_12_gram8
private theorem box12907_12_gram4_checked : box12907_12_gram4.checkToFrom row12907Orientation.signs (fun _ => false) box12907_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box12907_12_gram4_run box12907_12_gram4_left_eq box12907_12_gram4_right_eq box12907_12_gram5_checked box12907_12_gram8_checked

private def box12907_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12907_12_gram3_right.bind (run row12907Orientation.signs 11 0x312032b442b3b483b243b43232402140432042104031))).map Grid.toRows)
private def box12907_12_gram11_run0 : Option (Grid 12) := box12907_12_gram11_run0Rows.map Grid.ofRows
private theorem box12907_12_gram11_run0_eq : (box12907_12_gram3_right.bind (run row12907Orientation.signs 11 0x312032b442b3b483b243b43232402140432042104031)) = box12907_12_gram11_run0 := by decide +kernel

private theorem box12907_12_gram11_run : box12907_12_gram3_right.bind (run row12907Orientation.signs 11 0x312032b442b3b483b243b43232402140432042104031) = box12907_12_gram11_run0 :=
  box12907_12_gram11_run0_eq

def box12907_12_gram11 : Tree 12 := .close 11 0x312032b442b3b483b243b43232402140432042104031
private theorem box12907_12_gram11_checked : box12907_12_gram11.checkToFrom row12907Orientation.signs (fun _ => false) box12907_12_gram3_right = true :=
  Tree.checkToFrom_close_eq box12907_12_gram11_run (by decide +kernel)

def box12907_12_gram3 : Tree 12 := .split 0 0x0 3 4 (48370867256456) box12907_12_gram4 box12907_12_gram11
private theorem box12907_12_gram3_checked : box12907_12_gram3.checkToFrom row12907Orientation.signs (fun _ => false) box12907_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box12907_12_gram3_run box12907_12_gram3_left_eq box12907_12_gram3_right_eq box12907_12_gram4_checked box12907_12_gram11_checked

private def box12907_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12907_12_gram2_right.bind (run row12907Orientation.signs 10 0xb087a3b1ba717083b173708184318031b1838173))).map Grid.toRows)
private def box12907_12_gram12_run0 : Option (Grid 12) := box12907_12_gram12_run0Rows.map Grid.ofRows
private theorem box12907_12_gram12_run0_eq : (box12907_12_gram2_right.bind (run row12907Orientation.signs 10 0xb087a3b1ba717083b173708184318031b1838173)) = box12907_12_gram12_run0 := by decide +kernel

private theorem box12907_12_gram12_run : box12907_12_gram2_right.bind (run row12907Orientation.signs 10 0xb087a3b1ba717083b173708184318031b1838173) = box12907_12_gram12_run0 :=
  box12907_12_gram12_run0_eq

private def box12907_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12907Orientation.signs box12907_12_gram12_run0 0 0 3 4 (48370867256456) false).map Grid.toRows)
private def box12907_12_gram12_left : Option (Grid 12) := box12907_12_gram12_leftRows.map Grid.ofRows
private theorem box12907_12_gram12_left_eq : splitChild? row12907Orientation.signs box12907_12_gram12_run0 0 0 3 4 (48370867256456) false = box12907_12_gram12_left := by decide +kernel

private def box12907_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12907Orientation.signs box12907_12_gram12_run0 0 0 3 4 (48370867256456) true).map Grid.toRows)
private def box12907_12_gram12_right : Option (Grid 12) := box12907_12_gram12_rightRows.map Grid.ofRows
private theorem box12907_12_gram12_right_eq : splitChild? row12907Orientation.signs box12907_12_gram12_run0 0 0 3 4 (48370867256456) true = box12907_12_gram12_right := by decide +kernel

private def box12907_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12907_12_gram12_left.bind (run row12907Orientation.signs 2 0x84b34031))).map Grid.toRows)
private def box12907_12_gram13_run0 : Option (Grid 12) := box12907_12_gram13_run0Rows.map Grid.ofRows
private theorem box12907_12_gram13_run0_eq : (box12907_12_gram12_left.bind (run row12907Orientation.signs 2 0x84b34031)) = box12907_12_gram13_run0 := by decide +kernel

private theorem box12907_12_gram13_run : box12907_12_gram12_left.bind (run row12907Orientation.signs 2 0x84b34031) = box12907_12_gram13_run0 :=
  box12907_12_gram13_run0_eq

private def box12907_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12907Orientation.signs box12907_12_gram13_run0 0 0 1 7 (61893051493636) false).map Grid.toRows)
private def box12907_12_gram13_left : Option (Grid 12) := box12907_12_gram13_leftRows.map Grid.ofRows
private theorem box12907_12_gram13_left_eq : splitChild? row12907Orientation.signs box12907_12_gram13_run0 0 0 1 7 (61893051493636) false = box12907_12_gram13_left := by decide +kernel

private def box12907_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12907Orientation.signs box12907_12_gram13_run0 0 0 1 7 (61893051493636) true).map Grid.toRows)
private def box12907_12_gram13_right : Option (Grid 12) := box12907_12_gram13_rightRows.map Grid.ofRows
private theorem box12907_12_gram13_right_eq : splitChild? row12907Orientation.signs box12907_12_gram13_run0 0 0 1 7 (61893051493636) true = box12907_12_gram13_right := by decide +kernel

private def box12907_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12907_12_gram13_left.bind (run row12907Orientation.signs 8 0x40b1ba71b087b1738173b971a3717031))).map Grid.toRows)
private def box12907_12_gram14_run0 : Option (Grid 12) := box12907_12_gram14_run0Rows.map Grid.ofRows
private theorem box12907_12_gram14_run0_eq : (box12907_12_gram13_left.bind (run row12907Orientation.signs 8 0x40b1ba71b087b1738173b971a3717031)) = box12907_12_gram14_run0 := by decide +kernel

private theorem box12907_12_gram14_run : box12907_12_gram13_left.bind (run row12907Orientation.signs 8 0x40b1ba71b087b1738173b971a3717031) = box12907_12_gram14_run0 :=
  box12907_12_gram14_run0_eq

private def box12907_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12907Orientation.signs box12907_12_gram14_run0 0 0 3 4 (37479514370457) false).map Grid.toRows)
private def box12907_12_gram14_left : Option (Grid 12) := box12907_12_gram14_leftRows.map Grid.ofRows
private theorem box12907_12_gram14_left_eq : splitChild? row12907Orientation.signs box12907_12_gram14_run0 0 0 3 4 (37479514370457) false = box12907_12_gram14_left := by decide +kernel

private def box12907_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12907Orientation.signs box12907_12_gram14_run0 0 0 3 4 (37479514370457) true).map Grid.toRows)
private def box12907_12_gram14_right : Option (Grid 12) := box12907_12_gram14_rightRows.map Grid.ofRows
private theorem box12907_12_gram14_right_eq : splitChild? row12907Orientation.signs box12907_12_gram14_run0 0 0 3 4 (37479514370457) true = box12907_12_gram14_right := by decide +kernel

private def box12907_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12907_12_gram14_left.bind (run row12907Orientation.signs 25 0x7420721042a882b572a421a4a2b342b3b24332b132407230213042a882b5b2433240421021303240421084b3b48374834031))).map Grid.toRows)
private def box12907_12_gram15_run0 : Option (Grid 12) := box12907_12_gram15_run0Rows.map Grid.ofRows
private theorem box12907_12_gram15_run0_eq : (box12907_12_gram14_left.bind (run row12907Orientation.signs 25 0x7420721042a882b572a421a4a2b342b3b24332b132407230213042a882b5b2433240421021303240421084b3b48374834031)) = box12907_12_gram15_run0 := by decide +kernel

private theorem box12907_12_gram15_run : box12907_12_gram14_left.bind (run row12907Orientation.signs 25 0x7420721042a882b572a421a4a2b342b3b24332b132407230213042a882b5b2433240421021303240421084b3b48374834031) = box12907_12_gram15_run0 :=
  box12907_12_gram15_run0_eq

def box12907_12_gram15 : Tree 12 := .close 25 0x7420721042a882b572a421a4a2b342b3b24332b132407230213042a882b5b2433240421021303240421084b3b48374834031
private theorem box12907_12_gram15_checked : box12907_12_gram15.checkToFrom row12907Orientation.signs (fun _ => false) box12907_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box12907_12_gram15_run (by decide +kernel)

private def box12907_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12907_12_gram14_right.bind (run row12907Orientation.signs 10 0xb4204210b087b295b984b4838043b04184314031))).map Grid.toRows)
private def box12907_12_gram16_run0 : Option (Grid 12) := box12907_12_gram16_run0Rows.map Grid.ofRows
private theorem box12907_12_gram16_run0_eq : (box12907_12_gram14_right.bind (run row12907Orientation.signs 10 0xb4204210b087b295b984b4838043b04184314031)) = box12907_12_gram16_run0 := by decide +kernel

private theorem box12907_12_gram16_run : box12907_12_gram14_right.bind (run row12907Orientation.signs 10 0xb4204210b087b295b984b4838043b04184314031) = box12907_12_gram16_run0 :=
  box12907_12_gram16_run0_eq

def box12907_12_gram16 : Tree 12 := .close 10 0xb4204210b087b295b984b4838043b04184314031
private theorem box12907_12_gram16_checked : box12907_12_gram16.checkToFrom row12907Orientation.signs (fun _ => false) box12907_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box12907_12_gram16_run (by decide +kernel)

def box12907_12_gram14 : Tree 12 := .split 8 0x40b1ba71b087b1738173b971a3717031 3 4 (37479514370457) box12907_12_gram15 box12907_12_gram16
private theorem box12907_12_gram14_checked : box12907_12_gram14.checkToFrom row12907Orientation.signs (fun _ => false) box12907_12_gram13_left = true :=
  Tree.checkToFrom_split_eq box12907_12_gram14_run box12907_12_gram14_left_eq box12907_12_gram14_right_eq box12907_12_gram15_checked box12907_12_gram16_checked

private def box12907_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12907_12_gram13_right.bind (run row12907Orientation.signs 22 0xb052504250b142b0b24042a851b7b087b29575b474b3b483748340b1b9718431b03180319184b17381737031))).map Grid.toRows)
private def box12907_12_gram17_run0 : Option (Grid 12) := box12907_12_gram17_run0Rows.map Grid.ofRows
private theorem box12907_12_gram17_run0_eq : (box12907_12_gram13_right.bind (run row12907Orientation.signs 22 0xb052504250b142b0b24042a851b7b087b29575b474b3b483748340b1b9718431b03180319184b17381737031)) = box12907_12_gram17_run0 := by decide +kernel

private theorem box12907_12_gram17_run : box12907_12_gram13_right.bind (run row12907Orientation.signs 22 0xb052504250b142b0b24042a851b7b087b29575b474b3b483748340b1b9718431b03180319184b17381737031) = box12907_12_gram17_run0 :=
  box12907_12_gram17_run0_eq

def box12907_12_gram17 : Tree 12 := .close 22 0xb052504250b142b0b24042a851b7b087b29575b474b3b483748340b1b9718431b03180319184b17381737031
private theorem box12907_12_gram17_checked : box12907_12_gram17.checkToFrom row12907Orientation.signs (fun _ => false) box12907_12_gram13_right = true :=
  Tree.checkToFrom_close_eq box12907_12_gram17_run (by decide +kernel)

def box12907_12_gram13 : Tree 12 := .split 2 0x84b34031 1 7 (61893051493636) box12907_12_gram14 box12907_12_gram17
private theorem box12907_12_gram13_checked : box12907_12_gram13.checkToFrom row12907Orientation.signs (fun _ => false) box12907_12_gram12_left = true :=
  Tree.checkToFrom_split_eq box12907_12_gram13_run box12907_12_gram13_left_eq box12907_12_gram13_right_eq box12907_12_gram14_checked box12907_12_gram17_checked

private def box12907_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12907_12_gram12_right.bind (run row12907Orientation.signs 3 0xb041b4314031))).map Grid.toRows)
private def box12907_12_gram18_run0 : Option (Grid 12) := box12907_12_gram18_run0Rows.map Grid.ofRows
private theorem box12907_12_gram18_run0_eq : (box12907_12_gram12_right.bind (run row12907Orientation.signs 3 0xb041b4314031)) = box12907_12_gram18_run0 := by decide +kernel

private theorem box12907_12_gram18_run : box12907_12_gram12_right.bind (run row12907Orientation.signs 3 0xb041b4314031) = box12907_12_gram18_run0 :=
  box12907_12_gram18_run0_eq

def box12907_12_gram18 : Tree 12 := .close 3 0xb041b4314031
private theorem box12907_12_gram18_checked : box12907_12_gram18.checkToFrom row12907Orientation.signs (fun _ => false) box12907_12_gram12_right = true :=
  Tree.checkToFrom_close_eq box12907_12_gram18_run (by decide +kernel)

def box12907_12_gram12 : Tree 12 := .split 10 0xb087a3b1ba717083b173708184318031b1838173 3 4 (48370867256456) box12907_12_gram13 box12907_12_gram18
private theorem box12907_12_gram12_checked : box12907_12_gram12.checkToFrom row12907Orientation.signs (fun _ => false) box12907_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box12907_12_gram12_run box12907_12_gram12_left_eq box12907_12_gram12_right_eq box12907_12_gram13_checked box12907_12_gram18_checked

def box12907_12_gram2 : Tree 12 := .split 1 0x8143 1 7 (50124754823910) box12907_12_gram3 box12907_12_gram12
private theorem box12907_12_gram2_checked : box12907_12_gram2.checkToFrom row12907Orientation.signs (fun _ => false) box12907_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box12907_12_gram2_run box12907_12_gram2_left_eq box12907_12_gram2_right_eq box12907_12_gram3_checked box12907_12_gram12_checked

private def box12907_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12907_12_gram1_right.bind (run row12907Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12907_12_gram19_run0 : Option (Grid 12) := box12907_12_gram19_run0Rows.map Grid.ofRows
private theorem box12907_12_gram19_run0_eq : (box12907_12_gram1_right.bind (run row12907Orientation.signs 2 0x43204031)) = box12907_12_gram19_run0 := by decide +kernel

private theorem box12907_12_gram19_run : box12907_12_gram1_right.bind (run row12907Orientation.signs 2 0x43204031) = box12907_12_gram19_run0 :=
  box12907_12_gram19_run0_eq

def box12907_12_gram19 : Tree 12 := .close 2 0x43204031
private theorem box12907_12_gram19_checked : box12907_12_gram19.checkToFrom row12907Orientation.signs (fun _ => false) box12907_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box12907_12_gram19_run (by decide +kernel)

def box12907_12_gram1 : Tree 12 := .split 0 0x0 3 4 (70153573028455) box12907_12_gram2 box12907_12_gram19
private theorem box12907_12_gram1_checked : box12907_12_gram1.checkToFrom row12907Orientation.signs (fun _ => false) box12907_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box12907_12_gram1_run box12907_12_gram1_left_eq box12907_12_gram1_right_eq box12907_12_gram2_checked box12907_12_gram19_checked

private def box12907_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12907_12_gram0_right.bind (run row12907Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12907_12_gram20_run0 : Option (Grid 12) := box12907_12_gram20_run0Rows.map Grid.ofRows
private theorem box12907_12_gram20_run0_eq : (box12907_12_gram0_right.bind (run row12907Orientation.signs 1 0x3041)) = box12907_12_gram20_run0 := by decide +kernel

private theorem box12907_12_gram20_run : box12907_12_gram0_right.bind (run row12907Orientation.signs 1 0x3041) = box12907_12_gram20_run0 :=
  box12907_12_gram20_run0_eq

def box12907_12_gram20 : Tree 12 := .close 1 0x3041
private theorem box12907_12_gram20_checked : box12907_12_gram20.checkToFrom row12907Orientation.signs (fun _ => false) box12907_12_gram0_right = true :=
  Tree.checkToFrom_close_eq box12907_12_gram20_run (by decide +kernel)

def box12907_12_gram0 : Tree 12 := .split 8 0x2130321021303210213032108295b083 3 4 (113718984572452) box12907_12_gram1 box12907_12_gram20
private theorem box12907_12_gram0_checked : box12907_12_gram0.checkToFrom row12907Orientation.signs (fun _ => false) box12907_12_start = true :=
  Tree.checkToFrom_split_eq box12907_12_gram0_run box12907_12_gram0_left_eq box12907_12_gram0_right_eq box12907_12_gram1_checked box12907_12_gram20_checked

def box12907_12 : CoherenceTree 12 := .box box12907_12_gram0

theorem box12907_12_checked : box12907_12.withAngles row12907Pattern row12907Orientation.signs row12907Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12907Pattern) (s := row12907Orientation.signs) (cuts := row12907Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box12907_12_gram0)
    box12907_12_start_eq box12907_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
