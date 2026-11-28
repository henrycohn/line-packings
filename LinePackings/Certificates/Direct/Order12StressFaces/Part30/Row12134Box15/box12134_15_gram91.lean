module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box15.Bounds

/-! # Gram checks for row 12134 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_15_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram39_right.bind (run row12134Orientation.signs 3 0xb89595ba91a4))).map Grid.toRows)
private def box12134_15_gram91_run0 : Option (Grid 12) := box12134_15_gram91_run0Rows.map Grid.ofRows
private theorem box12134_15_gram91_run0_eq : (box12134_15_gram39_right.bind (run row12134Orientation.signs 3 0xb89595ba91a4)) = box12134_15_gram91_run0 := by decide +kernel

private theorem box12134_15_gram91_run : box12134_15_gram39_right.bind (run row12134Orientation.signs 3 0xb89595ba91a4) = box12134_15_gram91_run0 :=
  box12134_15_gram91_run0_eq

private def box12134_15_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram91_run0 0 0 3 10 (-74831993377562) false).map Grid.toRows)
private def box12134_15_gram91_left : Option (Grid 12) := box12134_15_gram91_leftRows.map Grid.ofRows
private theorem box12134_15_gram91_left_eq : splitChild? row12134Orientation.signs box12134_15_gram91_run0 0 0 3 10 (-74831993377562) false = box12134_15_gram91_left := by decide +kernel

private def box12134_15_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram91_run0 0 0 3 10 (-74831993377562) true).map Grid.toRows)
private def box12134_15_gram91_right : Option (Grid 12) := box12134_15_gram91_rightRows.map Grid.ofRows
private theorem box12134_15_gram91_right_eq : splitChild? row12134Orientation.signs box12134_15_gram91_run0 0 0 3 10 (-74831993377562) true = box12134_15_gram91_right := by decide +kernel

private def box12134_15_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram91_left.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_15_gram92_run0 : Option (Grid 12) := box12134_15_gram92_run0Rows.map Grid.ofRows
private theorem box12134_15_gram92_run0_eq : (box12134_15_gram91_left.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_15_gram92_run0 := by decide +kernel

private theorem box12134_15_gram92_run : box12134_15_gram91_left.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_15_gram92_run0 :=
  box12134_15_gram92_run0_eq

private def box12134_15_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram92_run0 0 0 9 10 (164743236225479) false).map Grid.toRows)
private def box12134_15_gram92_left : Option (Grid 12) := box12134_15_gram92_leftRows.map Grid.ofRows
private theorem box12134_15_gram92_left_eq : splitChild? row12134Orientation.signs box12134_15_gram92_run0 0 0 9 10 (164743236225479) false = box12134_15_gram92_left := by decide +kernel

private def box12134_15_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram92_run0 0 0 9 10 (164743236225479) true).map Grid.toRows)
private def box12134_15_gram92_right : Option (Grid 12) := box12134_15_gram92_rightRows.map Grid.ofRows
private theorem box12134_15_gram92_right_eq : splitChild? row12134Orientation.signs box12134_15_gram92_run0 0 0 9 10 (164743236225479) true = box12134_15_gram92_right := by decide +kernel

private def box12134_15_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram92_left.bind (run row12134Orientation.signs 2 0x97bab4a9))).map Grid.toRows)
private def box12134_15_gram93_run0 : Option (Grid 12) := box12134_15_gram93_run0Rows.map Grid.ofRows
private theorem box12134_15_gram93_run0_eq : (box12134_15_gram92_left.bind (run row12134Orientation.signs 2 0x97bab4a9)) = box12134_15_gram93_run0 := by decide +kernel

private theorem box12134_15_gram93_run : box12134_15_gram92_left.bind (run row12134Orientation.signs 2 0x97bab4a9) = box12134_15_gram93_run0 :=
  box12134_15_gram93_run0_eq

private def box12134_15_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram93_run0 0 0 3 9 (74831993377561) false).map Grid.toRows)
private def box12134_15_gram93_left : Option (Grid 12) := box12134_15_gram93_leftRows.map Grid.ofRows
private theorem box12134_15_gram93_left_eq : splitChild? row12134Orientation.signs box12134_15_gram93_run0 0 0 3 9 (74831993377561) false = box12134_15_gram93_left := by decide +kernel

private def box12134_15_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram93_run0 0 0 3 9 (74831993377561) true).map Grid.toRows)
private def box12134_15_gram93_right : Option (Grid 12) := box12134_15_gram93_rightRows.map Grid.ofRows
private theorem box12134_15_gram93_right_eq : splitChild? row12134Orientation.signs box12134_15_gram93_run0 0 0 3 9 (74831993377561) true = box12134_15_gram93_right := by decide +kernel

private def box12134_15_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram93_left.bind (run row12134Orientation.signs 6 0x43bab39443bab39443bab394))).map Grid.toRows)
private def box12134_15_gram94_run0 : Option (Grid 12) := box12134_15_gram94_run0Rows.map Grid.ofRows
private theorem box12134_15_gram94_run0_eq : (box12134_15_gram93_left.bind (run row12134Orientation.signs 6 0x43bab39443bab39443bab394)) = box12134_15_gram94_run0 := by decide +kernel

private theorem box12134_15_gram94_run : box12134_15_gram93_left.bind (run row12134Orientation.signs 6 0x43bab39443bab39443bab394) = box12134_15_gram94_run0 :=
  box12134_15_gram94_run0_eq

private def box12134_15_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram94_run0 0 0 3 9 (52354182665581) false).map Grid.toRows)
private def box12134_15_gram94_left : Option (Grid 12) := box12134_15_gram94_leftRows.map Grid.ofRows
private theorem box12134_15_gram94_left_eq : splitChild? row12134Orientation.signs box12134_15_gram94_run0 0 0 3 9 (52354182665581) false = box12134_15_gram94_left := by decide +kernel

private def box12134_15_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram94_run0 0 0 3 9 (52354182665581) true).map Grid.toRows)
private def box12134_15_gram94_right : Option (Grid 12) := box12134_15_gram94_rightRows.map Grid.ofRows
private theorem box12134_15_gram94_right_eq : splitChild? row12134Orientation.signs box12134_15_gram94_run0 0 0 3 9 (52354182665581) true = box12134_15_gram94_right := by decide +kernel

private def box12134_15_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram94_left.bind (run row12134Orientation.signs 7 0xa3b9b3a9b394a39443ba43b9b394))).map Grid.toRows)
private def box12134_15_gram95_run0 : Option (Grid 12) := box12134_15_gram95_run0Rows.map Grid.ofRows
private theorem box12134_15_gram95_run0_eq : (box12134_15_gram94_left.bind (run row12134Orientation.signs 7 0xa3b9b3a9b394a39443ba43b9b394)) = box12134_15_gram95_run0 := by decide +kernel

private theorem box12134_15_gram95_run : box12134_15_gram94_left.bind (run row12134Orientation.signs 7 0xa3b9b3a9b394a39443ba43b9b394) = box12134_15_gram95_run0 :=
  box12134_15_gram95_run0_eq

def box12134_15_gram95 : Tree 12 := .close 7 0xa3b9b3a9b394a39443ba43b9b394
private theorem box12134_15_gram95_checked : box12134_15_gram95.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram94_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram95_run (by decide +kernel)

private theorem box12134_15_gram96_run : box12134_15_gram94_right.bind (run row12134Orientation.signs 0 0x0) = box12134_15_gram94_right :=
  run_from_zero row12134Orientation.signs 0 box12134_15_gram94_right

private def box12134_15_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram94_right 0 0 3 10 (-97309804089542) false).map Grid.toRows)
private def box12134_15_gram96_left : Option (Grid 12) := box12134_15_gram96_leftRows.map Grid.ofRows
private theorem box12134_15_gram96_left_eq : splitChild? row12134Orientation.signs box12134_15_gram94_right 0 0 3 10 (-97309804089542) false = box12134_15_gram96_left := by decide +kernel

private def box12134_15_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram94_right 0 0 3 10 (-97309804089542) true).map Grid.toRows)
private def box12134_15_gram96_right : Option (Grid 12) := box12134_15_gram96_rightRows.map Grid.ofRows
private theorem box12134_15_gram96_right_eq : splitChild? row12134Orientation.signs box12134_15_gram94_right 0 0 3 10 (-97309804089542) true = box12134_15_gram96_right := by decide +kernel

private def box12134_15_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram96_left.bind (run row12134Orientation.signs 10 0x43b9b3a9b3a793a7a397b79497a3978387a3a893))).map Grid.toRows)
private def box12134_15_gram97_run0 : Option (Grid 12) := box12134_15_gram97_run0Rows.map Grid.ofRows
private theorem box12134_15_gram97_run0_eq : (box12134_15_gram96_left.bind (run row12134Orientation.signs 10 0x43b9b3a9b3a793a7a397b79497a3978387a3a893)) = box12134_15_gram97_run0 := by decide +kernel

private theorem box12134_15_gram97_run : box12134_15_gram96_left.bind (run row12134Orientation.signs 10 0x43b9b3a9b3a793a7a397b79497a3978387a3a893) = box12134_15_gram97_run0 :=
  box12134_15_gram97_run0_eq

def box12134_15_gram97 : Tree 12 := .close 10 0x43b9b3a9b3a793a7a397b79497a3978387a3a893
private theorem box12134_15_gram97_checked : box12134_15_gram97.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram96_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram97_run (by decide +kernel)

private def box12134_15_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram96_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893))).map Grid.toRows)
private def box12134_15_gram98_run0 : Option (Grid 12) := box12134_15_gram98_run0Rows.map Grid.ofRows
private theorem box12134_15_gram98_run0_eq : (box12134_15_gram96_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893)) = box12134_15_gram98_run0 := by decide +kernel

private theorem box12134_15_gram98_run : box12134_15_gram96_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893) = box12134_15_gram98_run0 :=
  box12134_15_gram98_run0_eq

def box12134_15_gram98 : Tree 12 := .close 7 0x304143b9b3a7b794978387a3a893
private theorem box12134_15_gram98_checked : box12134_15_gram98.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram96_right = true :=
  Tree.checkToFrom_close_eq box12134_15_gram98_run (by decide +kernel)

def box12134_15_gram96 : Tree 12 := .split 0 0x0 3 10 (-97309804089542) box12134_15_gram97 box12134_15_gram98
private theorem box12134_15_gram96_checked : box12134_15_gram96.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram94_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram96_run box12134_15_gram96_left_eq box12134_15_gram96_right_eq box12134_15_gram97_checked box12134_15_gram98_checked

def box12134_15_gram94 : Tree 12 := .split 6 0x43bab39443bab39443bab394 3 9 (52354182665581) box12134_15_gram95 box12134_15_gram96
private theorem box12134_15_gram94_checked : box12134_15_gram94.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram93_left = true :=
  Tree.checkToFrom_split_eq box12134_15_gram94_run box12134_15_gram94_left_eq box12134_15_gram94_right_eq box12134_15_gram95_checked box12134_15_gram96_checked

private theorem box12134_15_gram99_run : box12134_15_gram93_right.bind (run row12134Orientation.signs 0 0x0) = box12134_15_gram93_right :=
  run_from_zero row12134Orientation.signs 0 box12134_15_gram93_right

private def box12134_15_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram93_right 0 0 3 9 (97309804089540) false).map Grid.toRows)
private def box12134_15_gram99_left : Option (Grid 12) := box12134_15_gram99_leftRows.map Grid.ofRows
private theorem box12134_15_gram99_left_eq : splitChild? row12134Orientation.signs box12134_15_gram93_right 0 0 3 9 (97309804089540) false = box12134_15_gram99_left := by decide +kernel

private def box12134_15_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram93_right 0 0 3 9 (97309804089540) true).map Grid.toRows)
private def box12134_15_gram99_right : Option (Grid 12) := box12134_15_gram99_rightRows.map Grid.ofRows
private theorem box12134_15_gram99_right_eq : splitChild? row12134Orientation.signs box12134_15_gram93_right 0 0 3 9 (97309804089540) true = box12134_15_gram99_right := by decide +kernel

private theorem box12134_15_gram100_run : box12134_15_gram99_left.bind (run row12134Orientation.signs 0 0x0) = box12134_15_gram99_left :=
  run_from_zero row12134Orientation.signs 0 box12134_15_gram99_left

private def box12134_15_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram99_left 0 0 3 10 (-97309804089542) false).map Grid.toRows)
private def box12134_15_gram100_left : Option (Grid 12) := box12134_15_gram100_leftRows.map Grid.ofRows
private theorem box12134_15_gram100_left_eq : splitChild? row12134Orientation.signs box12134_15_gram99_left 0 0 3 10 (-97309804089542) false = box12134_15_gram100_left := by decide +kernel

private def box12134_15_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram99_left 0 0 3 10 (-97309804089542) true).map Grid.toRows)
private def box12134_15_gram100_right : Option (Grid 12) := box12134_15_gram100_rightRows.map Grid.ofRows
private theorem box12134_15_gram100_right_eq : splitChild? row12134Orientation.signs box12134_15_gram99_left 0 0 3 10 (-97309804089542) true = box12134_15_gram100_right := by decide +kernel

private def box12134_15_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram100_left.bind (run row12134Orientation.signs 27 0x43b9b4a8b3a7b79497818471a85043ba8193a0939031b394917497ba43bab794b39497bab79497ba43bab79497839183817387a3a893))).map Grid.toRows)
private def box12134_15_gram101_run0 : Option (Grid 12) := box12134_15_gram101_run0Rows.map Grid.ofRows
private theorem box12134_15_gram101_run0_eq : (box12134_15_gram100_left.bind (run row12134Orientation.signs 27 0x43b9b4a8b3a7b79497818471a85043ba8193a0939031b394917497ba43bab794b39497bab79497ba43bab79497839183817387a3a893)) = box12134_15_gram101_run0 := by decide +kernel

private theorem box12134_15_gram101_run : box12134_15_gram100_left.bind (run row12134Orientation.signs 27 0x43b9b4a8b3a7b79497818471a85043ba8193a0939031b394917497ba43bab794b39497bab79497ba43bab79497839183817387a3a893) = box12134_15_gram101_run0 :=
  box12134_15_gram101_run0_eq

def box12134_15_gram101 : Tree 12 := .close 27 0x43b9b4a8b3a7b79497818471a85043ba8193a0939031b394917497ba43bab794b39497bab79497ba43bab79497839183817387a3a893
private theorem box12134_15_gram101_checked : box12134_15_gram101.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram100_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram101_run (by decide +kernel)

private def box12134_15_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram100_right.bind (run row12134Orientation.signs 27 0x304143b9b4a84398b3a7b794b3949783847187318193718391748193439197bab794917497ba91a4b7949783a1839183817387a3a893))).map Grid.toRows)
private def box12134_15_gram102_run0 : Option (Grid 12) := box12134_15_gram102_run0Rows.map Grid.ofRows
private theorem box12134_15_gram102_run0_eq : (box12134_15_gram100_right.bind (run row12134Orientation.signs 27 0x304143b9b4a84398b3a7b794b3949783847187318193718391748193439197bab794917497ba91a4b7949783a1839183817387a3a893)) = box12134_15_gram102_run0 := by decide +kernel

private theorem box12134_15_gram102_run : box12134_15_gram100_right.bind (run row12134Orientation.signs 27 0x304143b9b4a84398b3a7b794b3949783847187318193718391748193439197bab794917497ba91a4b7949783a1839183817387a3a893) = box12134_15_gram102_run0 :=
  box12134_15_gram102_run0_eq

def box12134_15_gram102 : Tree 12 := .close 27 0x304143b9b4a84398b3a7b794b3949783847187318193718391748193439197bab794917497ba91a4b7949783a1839183817387a3a893
private theorem box12134_15_gram102_checked : box12134_15_gram102.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram100_right = true :=
  Tree.checkToFrom_close_eq box12134_15_gram102_run (by decide +kernel)

def box12134_15_gram100 : Tree 12 := .split 0 0x0 3 10 (-97309804089542) box12134_15_gram101 box12134_15_gram102
private theorem box12134_15_gram100_checked : box12134_15_gram100.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram99_left = true :=
  Tree.checkToFrom_split_eq box12134_15_gram100_run box12134_15_gram100_left_eq box12134_15_gram100_right_eq box12134_15_gram101_checked box12134_15_gram102_checked

private def box12134_15_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram99_right.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_15_gram103_run0 : Option (Grid 12) := box12134_15_gram103_run0Rows.map Grid.ofRows
private theorem box12134_15_gram103_run0_eq : (box12134_15_gram99_right.bind (run row12134Orientation.signs 1 0x8193)) = box12134_15_gram103_run0 := by decide +kernel

private theorem box12134_15_gram103_run : box12134_15_gram99_right.bind (run row12134Orientation.signs 1 0x8193) = box12134_15_gram103_run0 :=
  box12134_15_gram103_run0_eq

private def box12134_15_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram103_run0 0 0 3 10 (-97309804089542) false).map Grid.toRows)
private def box12134_15_gram103_left : Option (Grid 12) := box12134_15_gram103_leftRows.map Grid.ofRows
private theorem box12134_15_gram103_left_eq : splitChild? row12134Orientation.signs box12134_15_gram103_run0 0 0 3 10 (-97309804089542) false = box12134_15_gram103_left := by decide +kernel

private def box12134_15_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram103_run0 0 0 3 10 (-97309804089542) true).map Grid.toRows)
private def box12134_15_gram103_right : Option (Grid 12) := box12134_15_gram103_rightRows.map Grid.ofRows
private theorem box12134_15_gram103_right_eq : splitChild? row12134Orientation.signs box12134_15_gram103_run0 0 0 3 10 (-97309804089542) true = box12134_15_gram103_right := by decide +kernel

private def box12134_15_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram103_left.bind (run row12134Orientation.signs 10 0x90a3a093a0739031a19491837083817387a3a893))).map Grid.toRows)
private def box12134_15_gram104_run0 : Option (Grid 12) := box12134_15_gram104_run0Rows.map Grid.ofRows
private theorem box12134_15_gram104_run0_eq : (box12134_15_gram103_left.bind (run row12134Orientation.signs 10 0x90a3a093a0739031a19491837083817387a3a893)) = box12134_15_gram104_run0 := by decide +kernel

private theorem box12134_15_gram104_run : box12134_15_gram103_left.bind (run row12134Orientation.signs 10 0x90a3a093a0739031a19491837083817387a3a893) = box12134_15_gram104_run0 :=
  box12134_15_gram104_run0_eq

private def box12134_15_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram104_run0 0 0 9 10 (142265425513499) false).map Grid.toRows)
private def box12134_15_gram104_left : Option (Grid 12) := box12134_15_gram104_leftRows.map Grid.ofRows
private theorem box12134_15_gram104_left_eq : splitChild? row12134Orientation.signs box12134_15_gram104_run0 0 0 9 10 (142265425513499) false = box12134_15_gram104_left := by decide +kernel

private def box12134_15_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram104_run0 0 0 9 10 (142265425513499) true).map Grid.toRows)
private def box12134_15_gram104_right : Option (Grid 12) := box12134_15_gram104_rightRows.map Grid.ofRows
private theorem box12134_15_gram104_right_eq : splitChild? row12134Orientation.signs box12134_15_gram104_run0 0 0 9 10 (142265425513499) true = box12134_15_gram104_right := by decide +kernel

private def box12134_15_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram104_left.bind (run row12134Orientation.signs 9 0x43ba43b9b3a9b3a7b794b394978343bab4a9))).map Grid.toRows)
private def box12134_15_gram105_run0 : Option (Grid 12) := box12134_15_gram105_run0Rows.map Grid.ofRows
private theorem box12134_15_gram105_run0_eq : (box12134_15_gram104_left.bind (run row12134Orientation.signs 9 0x43ba43b9b3a9b3a7b794b394978343bab4a9)) = box12134_15_gram105_run0 := by decide +kernel

private theorem box12134_15_gram105_run : box12134_15_gram104_left.bind (run row12134Orientation.signs 9 0x43ba43b9b3a9b3a7b794b394978343bab4a9) = box12134_15_gram105_run0 :=
  box12134_15_gram105_run0_eq

def box12134_15_gram105 : Tree 12 := .close 9 0x43ba43b9b3a9b3a7b794b394978343bab4a9
private theorem box12134_15_gram105_checked : box12134_15_gram105.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram104_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram105_run (by decide +kernel)

private def box12134_15_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram104_right.bind (run row12134Orientation.signs 7 0xa871a83181a7a194918381a0a890))).map Grid.toRows)
private def box12134_15_gram106_run0 : Option (Grid 12) := box12134_15_gram106_run0Rows.map Grid.ofRows
private theorem box12134_15_gram106_run0_eq : (box12134_15_gram104_right.bind (run row12134Orientation.signs 7 0xa871a83181a7a194918381a0a890)) = box12134_15_gram106_run0 := by decide +kernel

private theorem box12134_15_gram106_run : box12134_15_gram104_right.bind (run row12134Orientation.signs 7 0xa871a83181a7a194918381a0a890) = box12134_15_gram106_run0 :=
  box12134_15_gram106_run0_eq

def box12134_15_gram106 : Tree 12 := .close 7 0xa871a83181a7a194918381a0a890
private theorem box12134_15_gram106_checked : box12134_15_gram106.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram104_right = true :=
  Tree.checkToFrom_close_eq box12134_15_gram106_run (by decide +kernel)

def box12134_15_gram104 : Tree 12 := .split 10 0x90a3a093a0739031a19491837083817387a3a893 9 10 (142265425513499) box12134_15_gram105 box12134_15_gram106
private theorem box12134_15_gram104_checked : box12134_15_gram104.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram103_left = true :=
  Tree.checkToFrom_split_eq box12134_15_gram104_run box12134_15_gram104_left_eq box12134_15_gram104_right_eq box12134_15_gram105_checked box12134_15_gram106_checked

private def box12134_15_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram103_right.bind (run row12134Orientation.signs 5 0xa0739783708387a3a893))).map Grid.toRows)
private def box12134_15_gram107_run0 : Option (Grid 12) := box12134_15_gram107_run0Rows.map Grid.ofRows
private theorem box12134_15_gram107_run0_eq : (box12134_15_gram103_right.bind (run row12134Orientation.signs 5 0xa0739783708387a3a893)) = box12134_15_gram107_run0 := by decide +kernel

private theorem box12134_15_gram107_run : box12134_15_gram103_right.bind (run row12134Orientation.signs 5 0xa0739783708387a3a893) = box12134_15_gram107_run0 :=
  box12134_15_gram107_run0_eq

private def box12134_15_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram107_run0 0 0 9 10 (142265425513499) false).map Grid.toRows)
private def box12134_15_gram107_left : Option (Grid 12) := box12134_15_gram107_leftRows.map Grid.ofRows
private theorem box12134_15_gram107_left_eq : splitChild? row12134Orientation.signs box12134_15_gram107_run0 0 0 9 10 (142265425513499) false = box12134_15_gram107_left := by decide +kernel

private def box12134_15_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram107_run0 0 0 9 10 (142265425513499) true).map Grid.toRows)
private def box12134_15_gram107_right : Option (Grid 12) := box12134_15_gram107_rightRows.map Grid.ofRows
private theorem box12134_15_gram107_right_eq : splitChild? row12134Orientation.signs box12134_15_gram107_run0 0 0 9 10 (142265425513499) true = box12134_15_gram107_right := by decide +kernel

private def box12134_15_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram107_left.bind (run row12134Orientation.signs 7 0xa3b9b3a9b3a7b794b394b4a943a9))).map Grid.toRows)
private def box12134_15_gram108_run0 : Option (Grid 12) := box12134_15_gram108_run0Rows.map Grid.ofRows
private theorem box12134_15_gram108_run0_eq : (box12134_15_gram107_left.bind (run row12134Orientation.signs 7 0xa3b9b3a9b3a7b794b394b4a943a9)) = box12134_15_gram108_run0 := by decide +kernel

private theorem box12134_15_gram108_run : box12134_15_gram107_left.bind (run row12134Orientation.signs 7 0xa3b9b3a9b3a7b794b394b4a943a9) = box12134_15_gram108_run0 :=
  box12134_15_gram108_run0_eq

def box12134_15_gram108 : Tree 12 := .close 7 0xa3b9b3a9b3a7b794b394b4a943a9
private theorem box12134_15_gram108_checked : box12134_15_gram108.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram107_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram108_run (by decide +kernel)

private def box12134_15_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram107_right.bind (run row12134Orientation.signs 14 0xa031a194a094a093918381739031403143bab4a943a987a390a3a893))).map Grid.toRows)
private def box12134_15_gram109_run0 : Option (Grid 12) := box12134_15_gram109_run0Rows.map Grid.ofRows
private theorem box12134_15_gram109_run0_eq : (box12134_15_gram107_right.bind (run row12134Orientation.signs 14 0xa031a194a094a093918381739031403143bab4a943a987a390a3a893)) = box12134_15_gram109_run0 := by decide +kernel

private theorem box12134_15_gram109_run : box12134_15_gram107_right.bind (run row12134Orientation.signs 14 0xa031a194a094a093918381739031403143bab4a943a987a390a3a893) = box12134_15_gram109_run0 :=
  box12134_15_gram109_run0_eq

def box12134_15_gram109 : Tree 12 := .close 14 0xa031a194a094a093918381739031403143bab4a943a987a390a3a893
private theorem box12134_15_gram109_checked : box12134_15_gram109.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram107_right = true :=
  Tree.checkToFrom_close_eq box12134_15_gram109_run (by decide +kernel)

def box12134_15_gram107 : Tree 12 := .split 5 0xa0739783708387a3a893 9 10 (142265425513499) box12134_15_gram108 box12134_15_gram109
private theorem box12134_15_gram107_checked : box12134_15_gram107.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram103_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram107_run box12134_15_gram107_left_eq box12134_15_gram107_right_eq box12134_15_gram108_checked box12134_15_gram109_checked

def box12134_15_gram103 : Tree 12 := .split 1 0x8193 3 10 (-97309804089542) box12134_15_gram104 box12134_15_gram107
private theorem box12134_15_gram103_checked : box12134_15_gram103.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram99_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram103_run box12134_15_gram103_left_eq box12134_15_gram103_right_eq box12134_15_gram104_checked box12134_15_gram107_checked

def box12134_15_gram99 : Tree 12 := .split 0 0x0 3 9 (97309804089540) box12134_15_gram100 box12134_15_gram103
private theorem box12134_15_gram99_checked : box12134_15_gram99.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram93_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram99_run box12134_15_gram99_left_eq box12134_15_gram99_right_eq box12134_15_gram100_checked box12134_15_gram103_checked

def box12134_15_gram93 : Tree 12 := .split 2 0x97bab4a9 3 9 (74831993377561) box12134_15_gram94 box12134_15_gram99
private theorem box12134_15_gram93_checked : box12134_15_gram93.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram92_left = true :=
  Tree.checkToFrom_split_eq box12134_15_gram93_run box12134_15_gram93_left_eq box12134_15_gram93_right_eq box12134_15_gram94_checked box12134_15_gram99_checked

private def box12134_15_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram92_right.bind (run row12134Orientation.signs 22 0x931091a890a881a7a895a0959085a194917487a35083903197ba53a995a893a891a897a5a89595a491a4a194))).map Grid.toRows)
private def box12134_15_gram110_run0 : Option (Grid 12) := box12134_15_gram110_run0Rows.map Grid.ofRows
private theorem box12134_15_gram110_run0_eq : (box12134_15_gram92_right.bind (run row12134Orientation.signs 22 0x931091a890a881a7a895a0959085a194917487a35083903197ba53a995a893a891a897a5a89595a491a4a194)) = box12134_15_gram110_run0 := by decide +kernel

private theorem box12134_15_gram110_run : box12134_15_gram92_right.bind (run row12134Orientation.signs 22 0x931091a890a881a7a895a0959085a194917487a35083903197ba53a995a893a891a897a5a89595a491a4a194) = box12134_15_gram110_run0 :=
  box12134_15_gram110_run0_eq

def box12134_15_gram110 : Tree 12 := .close 22 0x931091a890a881a7a895a0959085a194917487a35083903197ba53a995a893a891a897a5a89595a491a4a194
private theorem box12134_15_gram110_checked : box12134_15_gram110.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram92_right = true :=
  Tree.checkToFrom_close_eq box12134_15_gram110_run (by decide +kernel)

def box12134_15_gram92 : Tree 12 := .split 1 0xb3a7 9 10 (164743236225479) box12134_15_gram93 box12134_15_gram110
private theorem box12134_15_gram92_checked : box12134_15_gram92.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram91_left = true :=
  Tree.checkToFrom_split_eq box12134_15_gram92_run box12134_15_gram92_left_eq box12134_15_gram92_right_eq box12134_15_gram93_checked box12134_15_gram110_checked

private theorem box12134_15_gram111_run : box12134_15_gram91_right.bind (run row12134Orientation.signs 0 0x0) = box12134_15_gram91_right :=
  run_from_zero row12134Orientation.signs 0 box12134_15_gram91_right

private def box12134_15_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram91_right 0 0 9 10 (164743236225479) false).map Grid.toRows)
private def box12134_15_gram111_left : Option (Grid 12) := box12134_15_gram111_leftRows.map Grid.ofRows
private theorem box12134_15_gram111_left_eq : splitChild? row12134Orientation.signs box12134_15_gram91_right 0 0 9 10 (164743236225479) false = box12134_15_gram111_left := by decide +kernel

private def box12134_15_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram91_right 0 0 9 10 (164743236225479) true).map Grid.toRows)
private def box12134_15_gram111_right : Option (Grid 12) := box12134_15_gram111_rightRows.map Grid.ofRows
private theorem box12134_15_gram111_right_eq : splitChild? row12134Orientation.signs box12134_15_gram91_right 0 0 9 10 (164743236225479) true = box12134_15_gram111_right := by decide +kernel

private def box12134_15_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram111_left.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_15_gram112_run0 : Option (Grid 12) := box12134_15_gram112_run0Rows.map Grid.ofRows
private theorem box12134_15_gram112_run0_eq : (box12134_15_gram111_left.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_15_gram112_run0 := by decide +kernel

private theorem box12134_15_gram112_run : box12134_15_gram111_left.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_15_gram112_run0 :=
  box12134_15_gram112_run0_eq

private def box12134_15_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram112_run0 0 0 3 9 (74831993377561) false).map Grid.toRows)
private def box12134_15_gram112_left : Option (Grid 12) := box12134_15_gram112_leftRows.map Grid.ofRows
private theorem box12134_15_gram112_left_eq : splitChild? row12134Orientation.signs box12134_15_gram112_run0 0 0 3 9 (74831993377561) false = box12134_15_gram112_left := by decide +kernel

private def box12134_15_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram112_run0 0 0 3 9 (74831993377561) true).map Grid.toRows)
private def box12134_15_gram112_right : Option (Grid 12) := box12134_15_gram112_rightRows.map Grid.ofRows
private theorem box12134_15_gram112_right_eq : splitChild? row12134Orientation.signs box12134_15_gram112_run0 0 0 3 9 (74831993377561) true = box12134_15_gram112_right := by decide +kernel

private def box12134_15_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram112_left.bind (run row12134Orientation.signs 3 0x43a9b3985398))).map Grid.toRows)
private def box12134_15_gram113_run0 : Option (Grid 12) := box12134_15_gram113_run0Rows.map Grid.ofRows
private theorem box12134_15_gram113_run0_eq : (box12134_15_gram112_left.bind (run row12134Orientation.signs 3 0x43a9b3985398)) = box12134_15_gram113_run0 := by decide +kernel

private theorem box12134_15_gram113_run : box12134_15_gram112_left.bind (run row12134Orientation.signs 3 0x43a9b3985398) = box12134_15_gram113_run0 :=
  box12134_15_gram113_run0_eq

private def box12134_15_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram113_run0 0 0 3 10 (-52354182665582) false).map Grid.toRows)
private def box12134_15_gram113_left : Option (Grid 12) := box12134_15_gram113_leftRows.map Grid.ofRows
private theorem box12134_15_gram113_left_eq : splitChild? row12134Orientation.signs box12134_15_gram113_run0 0 0 3 10 (-52354182665582) false = box12134_15_gram113_left := by decide +kernel

private def box12134_15_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram113_run0 0 0 3 10 (-52354182665582) true).map Grid.toRows)
private def box12134_15_gram113_right : Option (Grid 12) := box12134_15_gram113_rightRows.map Grid.ofRows
private theorem box12134_15_gram113_right_eq : splitChild? row12134Orientation.signs box12134_15_gram113_run0 0 0 3 10 (-52354182665582) true = box12134_15_gram113_right := by decide +kernel

private def box12134_15_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram113_left.bind (run row12134Orientation.signs 8 0xb3a9a9b3b39443ba43b9b3a7b76575a3))).map Grid.toRows)
private def box12134_15_gram114_run0 : Option (Grid 12) := box12134_15_gram114_run0Rows.map Grid.ofRows
private theorem box12134_15_gram114_run0_eq : (box12134_15_gram113_left.bind (run row12134Orientation.signs 8 0xb3a9a9b3b39443ba43b9b3a7b76575a3)) = box12134_15_gram114_run0 := by decide +kernel

private theorem box12134_15_gram114_run : box12134_15_gram113_left.bind (run row12134Orientation.signs 8 0xb3a9a9b3b39443ba43b9b3a7b76575a3) = box12134_15_gram114_run0 :=
  box12134_15_gram114_run0_eq

def box12134_15_gram114 : Tree 12 := .close 8 0xb3a9a9b3b39443ba43b9b3a7b76575a3
private theorem box12134_15_gram114_checked : box12134_15_gram114.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram113_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram114_run (by decide +kernel)

private def box12134_15_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram113_right.bind (run row12134Orientation.signs 17 0xa39443104031431043bab4a9b3a9b394a9834031431043a993a8b3a7a893a9834031))).map Grid.toRows)
private def box12134_15_gram115_run0 : Option (Grid 12) := box12134_15_gram115_run0Rows.map Grid.ofRows
private theorem box12134_15_gram115_run0_eq : (box12134_15_gram113_right.bind (run row12134Orientation.signs 17 0xa39443104031431043bab4a9b3a9b394a9834031431043a993a8b3a7a893a9834031)) = box12134_15_gram115_run0 := by decide +kernel

private theorem box12134_15_gram115_run : box12134_15_gram113_right.bind (run row12134Orientation.signs 17 0xa39443104031431043bab4a9b3a9b394a9834031431043a993a8b3a7a893a9834031) = box12134_15_gram115_run0 :=
  box12134_15_gram115_run0_eq

def box12134_15_gram115 : Tree 12 := .close 17 0xa39443104031431043bab4a9b3a9b394a9834031431043a993a8b3a7a893a9834031
private theorem box12134_15_gram115_checked : box12134_15_gram115.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram113_right = true :=
  Tree.checkToFrom_close_eq box12134_15_gram115_run (by decide +kernel)

def box12134_15_gram113 : Tree 12 := .split 3 0x43a9b3985398 3 10 (-52354182665582) box12134_15_gram114 box12134_15_gram115
private theorem box12134_15_gram113_checked : box12134_15_gram113.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram112_left = true :=
  Tree.checkToFrom_split_eq box12134_15_gram113_run box12134_15_gram113_left_eq box12134_15_gram113_right_eq box12134_15_gram114_checked box12134_15_gram115_checked

private theorem box12134_15_gram116_run : box12134_15_gram112_right.bind (run row12134Orientation.signs 0 0x0) = box12134_15_gram112_right :=
  run_from_zero row12134Orientation.signs 0 box12134_15_gram112_right

private def box12134_15_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram112_right 0 0 3 10 (-52354182665582) false).map Grid.toRows)
private def box12134_15_gram116_left : Option (Grid 12) := box12134_15_gram116_leftRows.map Grid.ofRows
private theorem box12134_15_gram116_left_eq : splitChild? row12134Orientation.signs box12134_15_gram112_right 0 0 3 10 (-52354182665582) false = box12134_15_gram116_left := by decide +kernel

private def box12134_15_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram112_right 0 0 3 10 (-52354182665582) true).map Grid.toRows)
private def box12134_15_gram116_right : Option (Grid 12) := box12134_15_gram116_rightRows.map Grid.ofRows
private theorem box12134_15_gram116_right_eq : splitChild? row12134Orientation.signs box12134_15_gram112_right 0 0 3 10 (-52354182665582) true = box12134_15_gram116_right := by decide +kernel

private theorem box12134_15_gram117_run : box12134_15_gram116_left.bind (run row12134Orientation.signs 0 0x0) = box12134_15_gram116_left :=
  run_from_zero row12134Orientation.signs 0 box12134_15_gram116_left

private def box12134_15_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram116_left 0 0 3 9 (97309804089540) false).map Grid.toRows)
private def box12134_15_gram117_left : Option (Grid 12) := box12134_15_gram117_leftRows.map Grid.ofRows
private theorem box12134_15_gram117_left_eq : splitChild? row12134Orientation.signs box12134_15_gram116_left 0 0 3 9 (97309804089540) false = box12134_15_gram117_left := by decide +kernel

private def box12134_15_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram116_left 0 0 3 9 (97309804089540) true).map Grid.toRows)
private def box12134_15_gram117_right : Option (Grid 12) := box12134_15_gram117_rightRows.map Grid.ofRows
private theorem box12134_15_gram117_right_eq : splitChild? row12134Orientation.signs box12134_15_gram116_left 0 0 3 9 (97309804089540) true = box12134_15_gram117_right := by decide +kernel

private def box12134_15_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram117_left.bind (run row12134Orientation.signs 9 0xa3b9b3a9b3a7b394431040314310403143a9))).map Grid.toRows)
private def box12134_15_gram118_run0 : Option (Grid 12) := box12134_15_gram118_run0Rows.map Grid.ofRows
private theorem box12134_15_gram118_run0_eq : (box12134_15_gram117_left.bind (run row12134Orientation.signs 9 0xa3b9b3a9b3a7b394431040314310403143a9)) = box12134_15_gram118_run0 := by decide +kernel

private theorem box12134_15_gram118_run : box12134_15_gram117_left.bind (run row12134Orientation.signs 9 0xa3b9b3a9b3a7b394431040314310403143a9) = box12134_15_gram118_run0 :=
  box12134_15_gram118_run0_eq

def box12134_15_gram118 : Tree 12 := .close 9 0xa3b9b3a9b3a7b394431040314310403143a9
private theorem box12134_15_gram118_checked : box12134_15_gram118.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram117_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram118_run (by decide +kernel)

private def box12134_15_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram117_right.bind (run row12134Orientation.signs 6 0x4031431040314310403143a9))).map Grid.toRows)
private def box12134_15_gram119_run0 : Option (Grid 12) := box12134_15_gram119_run0Rows.map Grid.ofRows
private theorem box12134_15_gram119_run0_eq : (box12134_15_gram117_right.bind (run row12134Orientation.signs 6 0x4031431040314310403143a9)) = box12134_15_gram119_run0 := by decide +kernel

private theorem box12134_15_gram119_run : box12134_15_gram117_right.bind (run row12134Orientation.signs 6 0x4031431040314310403143a9) = box12134_15_gram119_run0 :=
  box12134_15_gram119_run0_eq

private def box12134_15_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram119_run0 0 0 9 10 (142265425513499) false).map Grid.toRows)
private def box12134_15_gram119_left : Option (Grid 12) := box12134_15_gram119_leftRows.map Grid.ofRows
private theorem box12134_15_gram119_left_eq : splitChild? row12134Orientation.signs box12134_15_gram119_run0 0 0 9 10 (142265425513499) false = box12134_15_gram119_left := by decide +kernel

private def box12134_15_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram119_run0 0 0 9 10 (142265425513499) true).map Grid.toRows)
private def box12134_15_gram119_right : Option (Grid 12) := box12134_15_gram119_rightRows.map Grid.ofRows
private theorem box12134_15_gram119_right_eq : splitChild? row12134Orientation.signs box12134_15_gram119_run0 0 0 9 10 (142265425513499) true = box12134_15_gram119_right := by decide +kernel

private def box12134_15_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram119_left.bind (run row12134Orientation.signs 6 0x304143bab4a9b3a9b3a7b394))).map Grid.toRows)
private def box12134_15_gram120_run0 : Option (Grid 12) := box12134_15_gram120_run0Rows.map Grid.ofRows
private theorem box12134_15_gram120_run0_eq : (box12134_15_gram119_left.bind (run row12134Orientation.signs 6 0x304143bab4a9b3a9b3a7b394)) = box12134_15_gram120_run0 := by decide +kernel

private theorem box12134_15_gram120_run : box12134_15_gram119_left.bind (run row12134Orientation.signs 6 0x304143bab4a9b3a9b3a7b394) = box12134_15_gram120_run0 :=
  box12134_15_gram120_run0_eq

def box12134_15_gram120 : Tree 12 := .close 6 0x304143bab4a9b3a9b3a7b394
private theorem box12134_15_gram120_checked : box12134_15_gram120.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram119_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram120_run (by decide +kernel)

private def box12134_15_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram119_right.bind (run row12134Orientation.signs 12 0x93baa3b9b3a9b3a7b794978397bab4a9b39487a3a8934310))).map Grid.toRows)
private def box12134_15_gram121_run0 : Option (Grid 12) := box12134_15_gram121_run0Rows.map Grid.ofRows
private theorem box12134_15_gram121_run0_eq : (box12134_15_gram119_right.bind (run row12134Orientation.signs 12 0x93baa3b9b3a9b3a7b794978397bab4a9b39487a3a8934310)) = box12134_15_gram121_run0 := by decide +kernel

private theorem box12134_15_gram121_run : box12134_15_gram119_right.bind (run row12134Orientation.signs 12 0x93baa3b9b3a9b3a7b794978397bab4a9b39487a3a8934310) = box12134_15_gram121_run0 :=
  box12134_15_gram121_run0_eq

def box12134_15_gram121 : Tree 12 := .close 12 0x93baa3b9b3a9b3a7b794978397bab4a9b39487a3a8934310
private theorem box12134_15_gram121_checked : box12134_15_gram121.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram119_right = true :=
  Tree.checkToFrom_close_eq box12134_15_gram121_run (by decide +kernel)

def box12134_15_gram119 : Tree 12 := .split 6 0x4031431040314310403143a9 9 10 (142265425513499) box12134_15_gram120 box12134_15_gram121
private theorem box12134_15_gram119_checked : box12134_15_gram119.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram117_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram119_run box12134_15_gram119_left_eq box12134_15_gram119_right_eq box12134_15_gram120_checked box12134_15_gram121_checked

def box12134_15_gram117 : Tree 12 := .split 0 0x0 3 9 (97309804089540) box12134_15_gram118 box12134_15_gram119
private theorem box12134_15_gram117_checked : box12134_15_gram117.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram116_left = true :=
  Tree.checkToFrom_split_eq box12134_15_gram117_run box12134_15_gram117_left_eq box12134_15_gram117_right_eq box12134_15_gram118_checked box12134_15_gram119_checked

private def box12134_15_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram116_right.bind (run row12134Orientation.signs 14 0x4031431040314310403143104031431040314310403143a9b76575a3))).map Grid.toRows)
private def box12134_15_gram122_run0 : Option (Grid 12) := box12134_15_gram122_run0Rows.map Grid.ofRows
private theorem box12134_15_gram122_run0_eq : (box12134_15_gram116_right.bind (run row12134Orientation.signs 14 0x4031431040314310403143104031431040314310403143a9b76575a3)) = box12134_15_gram122_run0 := by decide +kernel

private theorem box12134_15_gram122_run : box12134_15_gram116_right.bind (run row12134Orientation.signs 14 0x4031431040314310403143104031431040314310403143a9b76575a3) = box12134_15_gram122_run0 :=
  box12134_15_gram122_run0_eq

private def box12134_15_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram122_run0 0 0 3 9 (97309804089540) false).map Grid.toRows)
private def box12134_15_gram122_left : Option (Grid 12) := box12134_15_gram122_leftRows.map Grid.ofRows
private theorem box12134_15_gram122_left_eq : splitChild? row12134Orientation.signs box12134_15_gram122_run0 0 0 3 9 (97309804089540) false = box12134_15_gram122_left := by decide +kernel

private def box12134_15_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram122_run0 0 0 3 9 (97309804089540) true).map Grid.toRows)
private def box12134_15_gram122_right : Option (Grid 12) := box12134_15_gram122_rightRows.map Grid.ofRows
private theorem box12134_15_gram122_right_eq : splitChild? row12134Orientation.signs box12134_15_gram122_run0 0 0 3 9 (97309804089540) true = box12134_15_gram122_right := by decide +kernel

private def box12134_15_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram122_left.bind (run row12134Orientation.signs 8 0xa3b9b3a7a39443bab3a9b3a7b394a394))).map Grid.toRows)
private def box12134_15_gram123_run0 : Option (Grid 12) := box12134_15_gram123_run0Rows.map Grid.ofRows
private theorem box12134_15_gram123_run0_eq : (box12134_15_gram122_left.bind (run row12134Orientation.signs 8 0xa3b9b3a7a39443bab3a9b3a7b394a394)) = box12134_15_gram123_run0 := by decide +kernel

private theorem box12134_15_gram123_run : box12134_15_gram122_left.bind (run row12134Orientation.signs 8 0xa3b9b3a7a39443bab3a9b3a7b394a394) = box12134_15_gram123_run0 :=
  box12134_15_gram123_run0_eq

def box12134_15_gram123 : Tree 12 := .close 8 0xa3b9b3a7a39443bab3a9b3a7b394a394
private theorem box12134_15_gram123_checked : box12134_15_gram123.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram122_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram123_run (by decide +kernel)

private def box12134_15_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram122_right.bind (run row12134Orientation.signs 19 0xa943431043bab3a9b3a7b765a39475a34031431043bab3a953a8b3a7b394a394a89340314310))).map Grid.toRows)
private def box12134_15_gram124_run0 : Option (Grid 12) := box12134_15_gram124_run0Rows.map Grid.ofRows
private theorem box12134_15_gram124_run0_eq : (box12134_15_gram122_right.bind (run row12134Orientation.signs 19 0xa943431043bab3a9b3a7b765a39475a34031431043bab3a953a8b3a7b394a394a89340314310)) = box12134_15_gram124_run0 := by decide +kernel

private theorem box12134_15_gram124_run : box12134_15_gram122_right.bind (run row12134Orientation.signs 19 0xa943431043bab3a9b3a7b765a39475a34031431043bab3a953a8b3a7b394a394a89340314310) = box12134_15_gram124_run0 :=
  box12134_15_gram124_run0_eq

def box12134_15_gram124 : Tree 12 := .close 19 0xa943431043bab3a9b3a7b765a39475a34031431043bab3a953a8b3a7b394a394a89340314310
private theorem box12134_15_gram124_checked : box12134_15_gram124.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram122_right = true :=
  Tree.checkToFrom_close_eq box12134_15_gram124_run (by decide +kernel)

def box12134_15_gram122 : Tree 12 := .split 14 0x4031431040314310403143104031431040314310403143a9b76575a3 3 9 (97309804089540) box12134_15_gram123 box12134_15_gram124
private theorem box12134_15_gram122_checked : box12134_15_gram122.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram116_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram122_run box12134_15_gram122_left_eq box12134_15_gram122_right_eq box12134_15_gram123_checked box12134_15_gram124_checked

def box12134_15_gram116 : Tree 12 := .split 0 0x0 3 10 (-52354182665582) box12134_15_gram117 box12134_15_gram122
private theorem box12134_15_gram116_checked : box12134_15_gram116.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram112_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram116_run box12134_15_gram116_left_eq box12134_15_gram116_right_eq box12134_15_gram117_checked box12134_15_gram122_checked

def box12134_15_gram112 : Tree 12 := .split 1 0xb4a9 3 9 (74831993377561) box12134_15_gram113 box12134_15_gram116
private theorem box12134_15_gram112_checked : box12134_15_gram112.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram111_left = true :=
  Tree.checkToFrom_split_eq box12134_15_gram112_run box12134_15_gram112_left_eq box12134_15_gram112_right_eq box12134_15_gram113_checked box12134_15_gram116_checked

private def box12134_15_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram111_right.bind (run row12134Orientation.signs 12 0x10939053903153a995a893a853a8a398a89595a491a4a194))).map Grid.toRows)
private def box12134_15_gram125_run0 : Option (Grid 12) := box12134_15_gram125_run0Rows.map Grid.ofRows
private theorem box12134_15_gram125_run0_eq : (box12134_15_gram111_right.bind (run row12134Orientation.signs 12 0x10939053903153a995a893a853a8a398a89595a491a4a194)) = box12134_15_gram125_run0 := by decide +kernel

private theorem box12134_15_gram125_run : box12134_15_gram111_right.bind (run row12134Orientation.signs 12 0x10939053903153a995a893a853a8a398a89595a491a4a194) = box12134_15_gram125_run0 :=
  box12134_15_gram125_run0_eq

def box12134_15_gram125 : Tree 12 := .close 12 0x10939053903153a995a893a853a8a398a89595a491a4a194
private theorem box12134_15_gram125_checked : box12134_15_gram125.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram111_right = true :=
  Tree.checkToFrom_close_eq box12134_15_gram125_run (by decide +kernel)

def box12134_15_gram111 : Tree 12 := .split 0 0x0 9 10 (164743236225479) box12134_15_gram112 box12134_15_gram125
private theorem box12134_15_gram111_checked : box12134_15_gram111.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram91_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram111_run box12134_15_gram111_left_eq box12134_15_gram111_right_eq box12134_15_gram112_checked box12134_15_gram125_checked

def box12134_15_gram91 : Tree 12 := .split 3 0xb89595ba91a4 3 10 (-74831993377562) box12134_15_gram92 box12134_15_gram111
theorem box12134_15_gram91_checked : box12134_15_gram91.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram39_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram91_run box12134_15_gram91_left_eq box12134_15_gram91_right_eq box12134_15_gram92_checked box12134_15_gram111_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
