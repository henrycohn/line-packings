module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box14.Bounds

/-! # Gram checks for row 12134 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_14_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram39_right.bind (run row12134Orientation.signs 6 0xb3985398b89597ba95ba91a4))).map Grid.toRows)
private def box12134_14_gram89_run0 : Option (Grid 12) := box12134_14_gram89_run0Rows.map Grid.ofRows
private theorem box12134_14_gram89_run0_eq : (box12134_14_gram39_right.bind (run row12134Orientation.signs 6 0xb3985398b89597ba95ba91a4)) = box12134_14_gram89_run0 := by decide +kernel

private theorem box12134_14_gram89_run : box12134_14_gram39_right.bind (run row12134Orientation.signs 6 0xb3985398b89597ba95ba91a4) = box12134_14_gram89_run0 :=
  box12134_14_gram89_run0_eq

private def box12134_14_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram89_run0 0 0 3 9 (73916127129659) false).map Grid.toRows)
private def box12134_14_gram89_left : Option (Grid 12) := box12134_14_gram89_leftRows.map Grid.ofRows
private theorem box12134_14_gram89_left_eq : splitChild? row12134Orientation.signs box12134_14_gram89_run0 0 0 3 9 (73916127129659) false = box12134_14_gram89_left := by decide +kernel

private def box12134_14_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram89_run0 0 0 3 9 (73916127129659) true).map Grid.toRows)
private def box12134_14_gram89_right : Option (Grid 12) := box12134_14_gram89_rightRows.map Grid.ofRows
private theorem box12134_14_gram89_right_eq : splitChild? row12134Orientation.signs box12134_14_gram89_run0 0 0 3 9 (73916127129659) true = box12134_14_gram89_right := by decide +kernel

private theorem box12134_14_gram90_run : box12134_14_gram89_left.bind (run row12134Orientation.signs 0 0x0) = box12134_14_gram89_left :=
  run_from_zero row12134Orientation.signs 0 box12134_14_gram89_left

private def box12134_14_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram89_left 0 0 3 10 (-73916127129659) false).map Grid.toRows)
private def box12134_14_gram90_left : Option (Grid 12) := box12134_14_gram90_leftRows.map Grid.ofRows
private theorem box12134_14_gram90_left_eq : splitChild? row12134Orientation.signs box12134_14_gram89_left 0 0 3 10 (-73916127129659) false = box12134_14_gram90_left := by decide +kernel

private def box12134_14_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram89_left 0 0 3 10 (-73916127129659) true).map Grid.toRows)
private def box12134_14_gram90_right : Option (Grid 12) := box12134_14_gram90_rightRows.map Grid.ofRows
private theorem box12134_14_gram90_right_eq : splitChild? row12134Orientation.signs box12134_14_gram89_left 0 0 3 10 (-73916127129659) true = box12134_14_gram90_right := by decide +kernel

private def box12134_14_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram90_left.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_14_gram91_run0 : Option (Grid 12) := box12134_14_gram91_run0Rows.map Grid.ofRows
private theorem box12134_14_gram91_run0_eq : (box12134_14_gram90_left.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_14_gram91_run0 := by decide +kernel

private theorem box12134_14_gram91_run : box12134_14_gram90_left.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_14_gram91_run0 :=
  box12134_14_gram91_run0_eq

private def box12134_14_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram91_run0 0 0 9 10 (164191656871557) false).map Grid.toRows)
private def box12134_14_gram91_left : Option (Grid 12) := box12134_14_gram91_leftRows.map Grid.ofRows
private theorem box12134_14_gram91_left_eq : splitChild? row12134Orientation.signs box12134_14_gram91_run0 0 0 9 10 (164191656871557) false = box12134_14_gram91_left := by decide +kernel

private def box12134_14_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram91_run0 0 0 9 10 (164191656871557) true).map Grid.toRows)
private def box12134_14_gram91_right : Option (Grid 12) := box12134_14_gram91_rightRows.map Grid.ofRows
private theorem box12134_14_gram91_right_eq : splitChild? row12134Orientation.signs box12134_14_gram91_run0 0 0 9 10 (164191656871557) true = box12134_14_gram91_right := by decide +kernel

private def box12134_14_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram91_left.bind (run row12134Orientation.signs 5 0x43bab39497ba43bab4a9))).map Grid.toRows)
private def box12134_14_gram92_run0 : Option (Grid 12) := box12134_14_gram92_run0Rows.map Grid.ofRows
private theorem box12134_14_gram92_run0_eq : (box12134_14_gram91_left.bind (run row12134Orientation.signs 5 0x43bab39497ba43bab4a9)) = box12134_14_gram92_run0 := by decide +kernel

private theorem box12134_14_gram92_run : box12134_14_gram91_left.bind (run row12134Orientation.signs 5 0x43bab39497ba43bab4a9) = box12134_14_gram92_run0 :=
  box12134_14_gram92_run0_eq

private def box12134_14_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram92_run0 0 0 3 9 (51347244694184) false).map Grid.toRows)
private def box12134_14_gram92_left : Option (Grid 12) := box12134_14_gram92_leftRows.map Grid.ofRows
private theorem box12134_14_gram92_left_eq : splitChild? row12134Orientation.signs box12134_14_gram92_run0 0 0 3 9 (51347244694184) false = box12134_14_gram92_left := by decide +kernel

private def box12134_14_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram92_run0 0 0 3 9 (51347244694184) true).map Grid.toRows)
private def box12134_14_gram92_right : Option (Grid 12) := box12134_14_gram92_rightRows.map Grid.ofRows
private theorem box12134_14_gram92_right_eq : splitChild? row12134Orientation.signs box12134_14_gram92_run0 0 0 3 9 (51347244694184) true = box12134_14_gram92_right := by decide +kernel

private def box12134_14_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram92_left.bind (run row12134Orientation.signs 7 0xa3b9b3a9b394a39443ba43b9b394))).map Grid.toRows)
private def box12134_14_gram93_run0 : Option (Grid 12) := box12134_14_gram93_run0Rows.map Grid.ofRows
private theorem box12134_14_gram93_run0_eq : (box12134_14_gram92_left.bind (run row12134Orientation.signs 7 0xa3b9b3a9b394a39443ba43b9b394)) = box12134_14_gram93_run0 := by decide +kernel

private theorem box12134_14_gram93_run : box12134_14_gram92_left.bind (run row12134Orientation.signs 7 0xa3b9b3a9b394a39443ba43b9b394) = box12134_14_gram93_run0 :=
  box12134_14_gram93_run0_eq

def box12134_14_gram93 : Tree 12 := .close 7 0xa3b9b3a9b394a39443ba43b9b394
private theorem box12134_14_gram93_checked : box12134_14_gram93.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram92_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram93_run (by decide +kernel)

private def box12134_14_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram92_right.bind (run row12134Orientation.signs 4 0x43bab39443bab394))).map Grid.toRows)
private def box12134_14_gram94_run0 : Option (Grid 12) := box12134_14_gram94_run0Rows.map Grid.ofRows
private theorem box12134_14_gram94_run0_eq : (box12134_14_gram92_right.bind (run row12134Orientation.signs 4 0x43bab39443bab394)) = box12134_14_gram94_run0 := by decide +kernel

private theorem box12134_14_gram94_run : box12134_14_gram92_right.bind (run row12134Orientation.signs 4 0x43bab39443bab394) = box12134_14_gram94_run0 :=
  box12134_14_gram94_run0_eq

private def box12134_14_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram94_run0 0 0 3 10 (-96485009565134) false).map Grid.toRows)
private def box12134_14_gram94_left : Option (Grid 12) := box12134_14_gram94_leftRows.map Grid.ofRows
private theorem box12134_14_gram94_left_eq : splitChild? row12134Orientation.signs box12134_14_gram94_run0 0 0 3 10 (-96485009565134) false = box12134_14_gram94_left := by decide +kernel

private def box12134_14_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram94_run0 0 0 3 10 (-96485009565134) true).map Grid.toRows)
private def box12134_14_gram94_right : Option (Grid 12) := box12134_14_gram94_rightRows.map Grid.ofRows
private theorem box12134_14_gram94_right_eq : splitChild? row12134Orientation.signs box12134_14_gram94_run0 0 0 3 10 (-96485009565134) true = box12134_14_gram94_right := by decide +kernel

private def box12134_14_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram94_left.bind (run row12134Orientation.signs 10 0x43b9b3a9b3a793a7a397b79497a3978387a3a893))).map Grid.toRows)
private def box12134_14_gram95_run0 : Option (Grid 12) := box12134_14_gram95_run0Rows.map Grid.ofRows
private theorem box12134_14_gram95_run0_eq : (box12134_14_gram94_left.bind (run row12134Orientation.signs 10 0x43b9b3a9b3a793a7a397b79497a3978387a3a893)) = box12134_14_gram95_run0 := by decide +kernel

private theorem box12134_14_gram95_run : box12134_14_gram94_left.bind (run row12134Orientation.signs 10 0x43b9b3a9b3a793a7a397b79497a3978387a3a893) = box12134_14_gram95_run0 :=
  box12134_14_gram95_run0_eq

def box12134_14_gram95 : Tree 12 := .close 10 0x43b9b3a9b3a793a7a397b79497a3978387a3a893
private theorem box12134_14_gram95_checked : box12134_14_gram95.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram94_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram95_run (by decide +kernel)

private def box12134_14_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram94_right.bind (run row12134Orientation.signs 11 0x43b9b3a9b3a7b794b394978343ba43a9b39487a3a893))).map Grid.toRows)
private def box12134_14_gram96_run0 : Option (Grid 12) := box12134_14_gram96_run0Rows.map Grid.ofRows
private theorem box12134_14_gram96_run0_eq : (box12134_14_gram94_right.bind (run row12134Orientation.signs 11 0x43b9b3a9b3a7b794b394978343ba43a9b39487a3a893)) = box12134_14_gram96_run0 := by decide +kernel

private theorem box12134_14_gram96_run : box12134_14_gram94_right.bind (run row12134Orientation.signs 11 0x43b9b3a9b3a7b794b394978343ba43a9b39487a3a893) = box12134_14_gram96_run0 :=
  box12134_14_gram96_run0_eq

def box12134_14_gram96 : Tree 12 := .close 11 0x43b9b3a9b3a7b794b394978343ba43a9b39487a3a893
private theorem box12134_14_gram96_checked : box12134_14_gram96.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram94_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram96_run (by decide +kernel)

def box12134_14_gram94 : Tree 12 := .split 4 0x43bab39443bab394 3 10 (-96485009565134) box12134_14_gram95 box12134_14_gram96
private theorem box12134_14_gram94_checked : box12134_14_gram94.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram92_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram94_run box12134_14_gram94_left_eq box12134_14_gram94_right_eq box12134_14_gram95_checked box12134_14_gram96_checked

def box12134_14_gram92 : Tree 12 := .split 5 0x43bab39497ba43bab4a9 3 9 (51347244694184) box12134_14_gram93 box12134_14_gram94
private theorem box12134_14_gram92_checked : box12134_14_gram92.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram91_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram92_run box12134_14_gram92_left_eq box12134_14_gram92_right_eq box12134_14_gram93_checked box12134_14_gram94_checked

private def box12134_14_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram91_right.bind (run row12134Orientation.signs 1 0xa398))).map Grid.toRows)
private def box12134_14_gram97_run0 : Option (Grid 12) := box12134_14_gram97_run0Rows.map Grid.ofRows
private theorem box12134_14_gram97_run0_eq : (box12134_14_gram91_right.bind (run row12134Orientation.signs 1 0xa398)) = box12134_14_gram97_run0 := by decide +kernel

private theorem box12134_14_gram97_run : box12134_14_gram91_right.bind (run row12134Orientation.signs 1 0xa398) = box12134_14_gram97_run0 :=
  box12134_14_gram97_run0_eq

def box12134_14_gram97 : Tree 12 := .close 1 0xa398
private theorem box12134_14_gram97_checked : box12134_14_gram97.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram91_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram97_run (by decide +kernel)

def box12134_14_gram91 : Tree 12 := .split 1 0xb3a7 9 10 (164191656871557) box12134_14_gram92 box12134_14_gram97
private theorem box12134_14_gram91_checked : box12134_14_gram91.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram90_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram91_run box12134_14_gram91_left_eq box12134_14_gram91_right_eq box12134_14_gram92_checked box12134_14_gram97_checked

private def box12134_14_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram90_right.bind (run row12134Orientation.signs 4 0xb76575a3b3a7a983))).map Grid.toRows)
private def box12134_14_gram98_run0 : Option (Grid 12) := box12134_14_gram98_run0Rows.map Grid.ofRows
private theorem box12134_14_gram98_run0_eq : (box12134_14_gram90_right.bind (run row12134Orientation.signs 4 0xb76575a3b3a7a983)) = box12134_14_gram98_run0 := by decide +kernel

private theorem box12134_14_gram98_run : box12134_14_gram90_right.bind (run row12134Orientation.signs 4 0xb76575a3b3a7a983) = box12134_14_gram98_run0 :=
  box12134_14_gram98_run0_eq

private def box12134_14_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram98_run0 0 0 9 10 (149793230497687) false).map Grid.toRows)
private def box12134_14_gram98_left : Option (Grid 12) := box12134_14_gram98_leftRows.map Grid.ofRows
private theorem box12134_14_gram98_left_eq : splitChild? row12134Orientation.signs box12134_14_gram98_run0 0 0 9 10 (149793230497687) false = box12134_14_gram98_left := by decide +kernel

private def box12134_14_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram98_run0 0 0 9 10 (149793230497687) true).map Grid.toRows)
private def box12134_14_gram98_right : Option (Grid 12) := box12134_14_gram98_rightRows.map Grid.ofRows
private theorem box12134_14_gram98_right_eq : splitChild? row12134Orientation.signs box12134_14_gram98_run0 0 0 9 10 (149793230497687) true = box12134_14_gram98_right := by decide +kernel

private def box12134_14_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram98_left.bind (run row12134Orientation.signs 20 0xa3b9b3a7b765a39475a353404310403143104031431043bab3a9b3944031431053984031b4a943a9))).map Grid.toRows)
private def box12134_14_gram99_run0 : Option (Grid 12) := box12134_14_gram99_run0Rows.map Grid.ofRows
private theorem box12134_14_gram99_run0_eq : (box12134_14_gram98_left.bind (run row12134Orientation.signs 20 0xa3b9b3a7b765a39475a353404310403143104031431043bab3a9b3944031431053984031b4a943a9)) = box12134_14_gram99_run0 := by decide +kernel

private theorem box12134_14_gram99_run : box12134_14_gram98_left.bind (run row12134Orientation.signs 20 0xa3b9b3a7b765a39475a353404310403143104031431043bab3a9b3944031431053984031b4a943a9) = box12134_14_gram99_run0 :=
  box12134_14_gram99_run0_eq

def box12134_14_gram99 : Tree 12 := .close 20 0xa3b9b3a7b765a39475a353404310403143104031431043bab3a9b3944031431053984031b4a943a9
private theorem box12134_14_gram99_checked : box12134_14_gram99.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram98_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram99_run (by decide +kernel)

private def box12134_14_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram98_right.bind (run row12134Orientation.signs 12 0x879497a387a38493a98397ba84bab4a943a993a8a398a893))).map Grid.toRows)
private def box12134_14_gram100_run0 : Option (Grid 12) := box12134_14_gram100_run0Rows.map Grid.ofRows
private theorem box12134_14_gram100_run0_eq : (box12134_14_gram98_right.bind (run row12134Orientation.signs 12 0x879497a387a38493a98397ba84bab4a943a993a8a398a893)) = box12134_14_gram100_run0 := by decide +kernel

private theorem box12134_14_gram100_run : box12134_14_gram98_right.bind (run row12134Orientation.signs 12 0x879497a387a38493a98397ba84bab4a943a993a8a398a893) = box12134_14_gram100_run0 :=
  box12134_14_gram100_run0_eq

def box12134_14_gram100 : Tree 12 := .close 12 0x879497a387a38493a98397ba84bab4a943a993a8a398a893
private theorem box12134_14_gram100_checked : box12134_14_gram100.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram98_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram100_run (by decide +kernel)

def box12134_14_gram98 : Tree 12 := .split 4 0xb76575a3b3a7a983 9 10 (149793230497687) box12134_14_gram99 box12134_14_gram100
private theorem box12134_14_gram98_checked : box12134_14_gram98.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram90_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram98_run box12134_14_gram98_left_eq box12134_14_gram98_right_eq box12134_14_gram99_checked box12134_14_gram100_checked

def box12134_14_gram90 : Tree 12 := .split 0 0x0 3 10 (-73916127129659) box12134_14_gram91 box12134_14_gram98
private theorem box12134_14_gram90_checked : box12134_14_gram90.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram89_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram90_run box12134_14_gram90_left_eq box12134_14_gram90_right_eq box12134_14_gram91_checked box12134_14_gram98_checked

private theorem box12134_14_gram101_run : box12134_14_gram89_right.bind (run row12134Orientation.signs 0 0x0) = box12134_14_gram89_right :=
  run_from_zero row12134Orientation.signs 0 box12134_14_gram89_right

private def box12134_14_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram89_right 0 0 3 10 (-73916127129659) false).map Grid.toRows)
private def box12134_14_gram101_left : Option (Grid 12) := box12134_14_gram101_leftRows.map Grid.ofRows
private theorem box12134_14_gram101_left_eq : splitChild? row12134Orientation.signs box12134_14_gram89_right 0 0 3 10 (-73916127129659) false = box12134_14_gram101_left := by decide +kernel

private def box12134_14_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram89_right 0 0 3 10 (-73916127129659) true).map Grid.toRows)
private def box12134_14_gram101_right : Option (Grid 12) := box12134_14_gram101_rightRows.map Grid.ofRows
private theorem box12134_14_gram101_right_eq : splitChild? row12134Orientation.signs box12134_14_gram89_right 0 0 3 10 (-73916127129659) true = box12134_14_gram101_right := by decide +kernel

private theorem box12134_14_gram102_run : box12134_14_gram101_left.bind (run row12134Orientation.signs 0 0x0) = box12134_14_gram101_left :=
  run_from_zero row12134Orientation.signs 0 box12134_14_gram101_left

private def box12134_14_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram101_left 0 0 9 10 (164191656871557) false).map Grid.toRows)
private def box12134_14_gram102_left : Option (Grid 12) := box12134_14_gram102_leftRows.map Grid.ofRows
private theorem box12134_14_gram102_left_eq : splitChild? row12134Orientation.signs box12134_14_gram101_left 0 0 9 10 (164191656871557) false = box12134_14_gram102_left := by decide +kernel

private def box12134_14_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram101_left 0 0 9 10 (164191656871557) true).map Grid.toRows)
private def box12134_14_gram102_right : Option (Grid 12) := box12134_14_gram102_rightRows.map Grid.ofRows
private theorem box12134_14_gram102_right_eq : splitChild? row12134Orientation.signs box12134_14_gram101_left 0 0 9 10 (164191656871557) true = box12134_14_gram102_right := by decide +kernel

private def box12134_14_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram102_left.bind (run row12134Orientation.signs 2 0x97bab4a9))).map Grid.toRows)
private def box12134_14_gram103_run0 : Option (Grid 12) := box12134_14_gram103_run0Rows.map Grid.ofRows
private theorem box12134_14_gram103_run0_eq : (box12134_14_gram102_left.bind (run row12134Orientation.signs 2 0x97bab4a9)) = box12134_14_gram103_run0 := by decide +kernel

private theorem box12134_14_gram103_run : box12134_14_gram102_left.bind (run row12134Orientation.signs 2 0x97bab4a9) = box12134_14_gram103_run0 :=
  box12134_14_gram103_run0_eq

private def box12134_14_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram103_run0 0 0 3 9 (96485009565133) false).map Grid.toRows)
private def box12134_14_gram103_left : Option (Grid 12) := box12134_14_gram103_leftRows.map Grid.ofRows
private theorem box12134_14_gram103_left_eq : splitChild? row12134Orientation.signs box12134_14_gram103_run0 0 0 3 9 (96485009565133) false = box12134_14_gram103_left := by decide +kernel

private def box12134_14_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram103_run0 0 0 3 9 (96485009565133) true).map Grid.toRows)
private def box12134_14_gram103_right : Option (Grid 12) := box12134_14_gram103_rightRows.map Grid.ofRows
private theorem box12134_14_gram103_right_eq : splitChild? row12134Orientation.signs box12134_14_gram103_run0 0 0 3 9 (96485009565133) true = box12134_14_gram103_right := by decide +kernel

private theorem box12134_14_gram104_run : box12134_14_gram103_left.bind (run row12134Orientation.signs 0 0x0) = box12134_14_gram103_left :=
  run_from_zero row12134Orientation.signs 0 box12134_14_gram103_left

private def box12134_14_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram103_left 0 0 3 10 (-96485009565134) false).map Grid.toRows)
private def box12134_14_gram104_left : Option (Grid 12) := box12134_14_gram104_leftRows.map Grid.ofRows
private theorem box12134_14_gram104_left_eq : splitChild? row12134Orientation.signs box12134_14_gram103_left 0 0 3 10 (-96485009565134) false = box12134_14_gram104_left := by decide +kernel

private def box12134_14_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram103_left 0 0 3 10 (-96485009565134) true).map Grid.toRows)
private def box12134_14_gram104_right : Option (Grid 12) := box12134_14_gram104_rightRows.map Grid.ofRows
private theorem box12134_14_gram104_right_eq : splitChild? row12134Orientation.signs box12134_14_gram103_left 0 0 3 10 (-96485009565134) true = box12134_14_gram104_right := by decide +kernel

private def box12134_14_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram104_left.bind (run row12134Orientation.signs 22 0x43b9b4a8b3a7b79497818471a8508193a0939031917497ba43bab794b39497839183817343bab3a787a3a893))).map Grid.toRows)
private def box12134_14_gram105_run0 : Option (Grid 12) := box12134_14_gram105_run0Rows.map Grid.ofRows
private theorem box12134_14_gram105_run0_eq : (box12134_14_gram104_left.bind (run row12134Orientation.signs 22 0x43b9b4a8b3a7b79497818471a8508193a0939031917497ba43bab794b39497839183817343bab3a787a3a893)) = box12134_14_gram105_run0 := by decide +kernel

private theorem box12134_14_gram105_run : box12134_14_gram104_left.bind (run row12134Orientation.signs 22 0x43b9b4a8b3a7b79497818471a8508193a0939031917497ba43bab794b39497839183817343bab3a787a3a893) = box12134_14_gram105_run0 :=
  box12134_14_gram105_run0_eq

def box12134_14_gram105 : Tree 12 := .close 22 0x43b9b4a8b3a7b79497818471a8508193a0939031917497ba43bab794b39497839183817343bab3a787a3a893
private theorem box12134_14_gram105_checked : box12134_14_gram105.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram104_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram105_run (by decide +kernel)

private def box12134_14_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram104_right.bind (run row12134Orientation.signs 15 0x304143b94398b3a7b794978184718193917497bab7949783817387a3a893))).map Grid.toRows)
private def box12134_14_gram106_run0 : Option (Grid 12) := box12134_14_gram106_run0Rows.map Grid.ofRows
private theorem box12134_14_gram106_run0_eq : (box12134_14_gram104_right.bind (run row12134Orientation.signs 15 0x304143b94398b3a7b794978184718193917497bab7949783817387a3a893)) = box12134_14_gram106_run0 := by decide +kernel

private theorem box12134_14_gram106_run : box12134_14_gram104_right.bind (run row12134Orientation.signs 15 0x304143b94398b3a7b794978184718193917497bab7949783817387a3a893) = box12134_14_gram106_run0 :=
  box12134_14_gram106_run0_eq

def box12134_14_gram106 : Tree 12 := .close 15 0x304143b94398b3a7b794978184718193917497bab7949783817387a3a893
private theorem box12134_14_gram106_checked : box12134_14_gram106.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram104_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram106_run (by decide +kernel)

def box12134_14_gram104 : Tree 12 := .split 0 0x0 3 10 (-96485009565134) box12134_14_gram105 box12134_14_gram106
private theorem box12134_14_gram104_checked : box12134_14_gram104.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram103_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram104_run box12134_14_gram104_left_eq box12134_14_gram104_right_eq box12134_14_gram105_checked box12134_14_gram106_checked

private def box12134_14_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram103_right.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_14_gram107_run0 : Option (Grid 12) := box12134_14_gram107_run0Rows.map Grid.ofRows
private theorem box12134_14_gram107_run0_eq : (box12134_14_gram103_right.bind (run row12134Orientation.signs 1 0x8193)) = box12134_14_gram107_run0 := by decide +kernel

private theorem box12134_14_gram107_run : box12134_14_gram103_right.bind (run row12134Orientation.signs 1 0x8193) = box12134_14_gram107_run0 :=
  box12134_14_gram107_run0_eq

private def box12134_14_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram107_run0 0 0 3 10 (-96485009565134) false).map Grid.toRows)
private def box12134_14_gram107_left : Option (Grid 12) := box12134_14_gram107_leftRows.map Grid.ofRows
private theorem box12134_14_gram107_left_eq : splitChild? row12134Orientation.signs box12134_14_gram107_run0 0 0 3 10 (-96485009565134) false = box12134_14_gram107_left := by decide +kernel

private def box12134_14_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram107_run0 0 0 3 10 (-96485009565134) true).map Grid.toRows)
private def box12134_14_gram107_right : Option (Grid 12) := box12134_14_gram107_rightRows.map Grid.ofRows
private theorem box12134_14_gram107_right_eq : splitChild? row12134Orientation.signs box12134_14_gram107_run0 0 0 3 10 (-96485009565134) true = box12134_14_gram107_right := by decide +kernel

private def box12134_14_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram107_left.bind (run row12134Orientation.signs 10 0x90a3a093a0739031a19491837083817387a3a893))).map Grid.toRows)
private def box12134_14_gram108_run0 : Option (Grid 12) := box12134_14_gram108_run0Rows.map Grid.ofRows
private theorem box12134_14_gram108_run0_eq : (box12134_14_gram107_left.bind (run row12134Orientation.signs 10 0x90a3a093a0739031a19491837083817387a3a893)) = box12134_14_gram108_run0 := by decide +kernel

private theorem box12134_14_gram108_run : box12134_14_gram107_left.bind (run row12134Orientation.signs 10 0x90a3a093a0739031a19491837083817387a3a893) = box12134_14_gram108_run0 :=
  box12134_14_gram108_run0_eq

private def box12134_14_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram108_run0 0 0 9 10 (141622774436082) false).map Grid.toRows)
private def box12134_14_gram108_left : Option (Grid 12) := box12134_14_gram108_leftRows.map Grid.ofRows
private theorem box12134_14_gram108_left_eq : splitChild? row12134Orientation.signs box12134_14_gram108_run0 0 0 9 10 (141622774436082) false = box12134_14_gram108_left := by decide +kernel

private def box12134_14_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram108_run0 0 0 9 10 (141622774436082) true).map Grid.toRows)
private def box12134_14_gram108_right : Option (Grid 12) := box12134_14_gram108_rightRows.map Grid.ofRows
private theorem box12134_14_gram108_right_eq : splitChild? row12134Orientation.signs box12134_14_gram108_run0 0 0 9 10 (141622774436082) true = box12134_14_gram108_right := by decide +kernel

private def box12134_14_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram108_left.bind (run row12134Orientation.signs 9 0xa3b9b3a9b3a7b794b394978397bab4a943a9))).map Grid.toRows)
private def box12134_14_gram109_run0 : Option (Grid 12) := box12134_14_gram109_run0Rows.map Grid.ofRows
private theorem box12134_14_gram109_run0_eq : (box12134_14_gram108_left.bind (run row12134Orientation.signs 9 0xa3b9b3a9b3a7b794b394978397bab4a943a9)) = box12134_14_gram109_run0 := by decide +kernel

private theorem box12134_14_gram109_run : box12134_14_gram108_left.bind (run row12134Orientation.signs 9 0xa3b9b3a9b3a7b794b394978397bab4a943a9) = box12134_14_gram109_run0 :=
  box12134_14_gram109_run0_eq

def box12134_14_gram109 : Tree 12 := .close 9 0xa3b9b3a9b3a7b794b394978397bab4a943a9
private theorem box12134_14_gram109_checked : box12134_14_gram109.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram108_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram109_run (by decide +kernel)

private def box12134_14_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram108_right.bind (run row12134Orientation.signs 7 0xa871a83181a7a194918381a0a890))).map Grid.toRows)
private def box12134_14_gram110_run0 : Option (Grid 12) := box12134_14_gram110_run0Rows.map Grid.ofRows
private theorem box12134_14_gram110_run0_eq : (box12134_14_gram108_right.bind (run row12134Orientation.signs 7 0xa871a83181a7a194918381a0a890)) = box12134_14_gram110_run0 := by decide +kernel

private theorem box12134_14_gram110_run : box12134_14_gram108_right.bind (run row12134Orientation.signs 7 0xa871a83181a7a194918381a0a890) = box12134_14_gram110_run0 :=
  box12134_14_gram110_run0_eq

def box12134_14_gram110 : Tree 12 := .close 7 0xa871a83181a7a194918381a0a890
private theorem box12134_14_gram110_checked : box12134_14_gram110.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram108_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram110_run (by decide +kernel)

def box12134_14_gram108 : Tree 12 := .split 10 0x90a3a093a0739031a19491837083817387a3a893 9 10 (141622774436082) box12134_14_gram109 box12134_14_gram110
private theorem box12134_14_gram108_checked : box12134_14_gram108.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram107_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram108_run box12134_14_gram108_left_eq box12134_14_gram108_right_eq box12134_14_gram109_checked box12134_14_gram110_checked

private def box12134_14_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram107_right.bind (run row12134Orientation.signs 6 0x978391838173b3a787a3a893))).map Grid.toRows)
private def box12134_14_gram111_run0 : Option (Grid 12) := box12134_14_gram111_run0Rows.map Grid.ofRows
private theorem box12134_14_gram111_run0_eq : (box12134_14_gram107_right.bind (run row12134Orientation.signs 6 0x978391838173b3a787a3a893)) = box12134_14_gram111_run0 := by decide +kernel

private theorem box12134_14_gram111_run : box12134_14_gram107_right.bind (run row12134Orientation.signs 6 0x978391838173b3a787a3a893) = box12134_14_gram111_run0 :=
  box12134_14_gram111_run0_eq

private def box12134_14_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram111_run0 0 0 9 10 (141622774436082) false).map Grid.toRows)
private def box12134_14_gram111_left : Option (Grid 12) := box12134_14_gram111_leftRows.map Grid.ofRows
private theorem box12134_14_gram111_left_eq : splitChild? row12134Orientation.signs box12134_14_gram111_run0 0 0 9 10 (141622774436082) false = box12134_14_gram111_left := by decide +kernel

private def box12134_14_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram111_run0 0 0 9 10 (141622774436082) true).map Grid.toRows)
private def box12134_14_gram111_right : Option (Grid 12) := box12134_14_gram111_rightRows.map Grid.ofRows
private theorem box12134_14_gram111_right_eq : splitChild? row12134Orientation.signs box12134_14_gram111_run0 0 0 9 10 (141622774436082) true = box12134_14_gram111_right := by decide +kernel

private def box12134_14_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram111_left.bind (run row12134Orientation.signs 7 0x43b9b3a7b79497ba43bab4a943a9))).map Grid.toRows)
private def box12134_14_gram112_run0 : Option (Grid 12) := box12134_14_gram112_run0Rows.map Grid.ofRows
private theorem box12134_14_gram112_run0_eq : (box12134_14_gram111_left.bind (run row12134Orientation.signs 7 0x43b9b3a7b79497ba43bab4a943a9)) = box12134_14_gram112_run0 := by decide +kernel

private theorem box12134_14_gram112_run : box12134_14_gram111_left.bind (run row12134Orientation.signs 7 0x43b9b3a7b79497ba43bab4a943a9) = box12134_14_gram112_run0 :=
  box12134_14_gram112_run0_eq

def box12134_14_gram112 : Tree 12 := .close 7 0x43b9b3a7b79497ba43bab4a943a9
private theorem box12134_14_gram112_checked : box12134_14_gram112.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram111_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram112_run (by decide +kernel)

private def box12134_14_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram111_right.bind (run row12134Orientation.signs 13 0x319881a7a194917481a397839183817397ba91a4a19487a3a893))).map Grid.toRows)
private def box12134_14_gram113_run0 : Option (Grid 12) := box12134_14_gram113_run0Rows.map Grid.ofRows
private theorem box12134_14_gram113_run0_eq : (box12134_14_gram111_right.bind (run row12134Orientation.signs 13 0x319881a7a194917481a397839183817397ba91a4a19487a3a893)) = box12134_14_gram113_run0 := by decide +kernel

private theorem box12134_14_gram113_run : box12134_14_gram111_right.bind (run row12134Orientation.signs 13 0x319881a7a194917481a397839183817397ba91a4a19487a3a893) = box12134_14_gram113_run0 :=
  box12134_14_gram113_run0_eq

def box12134_14_gram113 : Tree 12 := .close 13 0x319881a7a194917481a397839183817397ba91a4a19487a3a893
private theorem box12134_14_gram113_checked : box12134_14_gram113.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram111_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram113_run (by decide +kernel)

def box12134_14_gram111 : Tree 12 := .split 6 0x978391838173b3a787a3a893 9 10 (141622774436082) box12134_14_gram112 box12134_14_gram113
private theorem box12134_14_gram111_checked : box12134_14_gram111.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram107_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram111_run box12134_14_gram111_left_eq box12134_14_gram111_right_eq box12134_14_gram112_checked box12134_14_gram113_checked

def box12134_14_gram107 : Tree 12 := .split 1 0x8193 3 10 (-96485009565134) box12134_14_gram108 box12134_14_gram111
private theorem box12134_14_gram107_checked : box12134_14_gram107.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram103_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram107_run box12134_14_gram107_left_eq box12134_14_gram107_right_eq box12134_14_gram108_checked box12134_14_gram111_checked

def box12134_14_gram103 : Tree 12 := .split 2 0x97bab4a9 3 9 (96485009565133) box12134_14_gram104 box12134_14_gram107
private theorem box12134_14_gram103_checked : box12134_14_gram103.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram102_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram103_run box12134_14_gram103_left_eq box12134_14_gram103_right_eq box12134_14_gram104_checked box12134_14_gram107_checked

private def box12134_14_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram102_right.bind (run row12134Orientation.signs 32 0x951095a890a850a85198a09881a75197a895a085a194917487a35193903197ba95a891a897a5a895b76591745183817397ba95ba75a953a997a895a8a89595a491a4a19487a3a893))).map Grid.toRows)
private def box12134_14_gram114_run0 : Option (Grid 12) := box12134_14_gram114_run0Rows.map Grid.ofRows
private theorem box12134_14_gram114_run0_eq : (box12134_14_gram102_right.bind (run row12134Orientation.signs 32 0x951095a890a850a85198a09881a75197a895a085a194917487a35193903197ba95a891a897a5a895b76591745183817397ba95ba75a953a997a895a8a89595a491a4a19487a3a893)) = box12134_14_gram114_run0 := by decide +kernel

private def box12134_14_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram114_run0.bind (run row12134Orientation.signs 4 0x951095a890a850a8))).map Grid.toRows)
private def box12134_14_gram114_run32 : Option (Grid 12) := box12134_14_gram114_run32Rows.map Grid.ofRows
private theorem box12134_14_gram114_run32_eq : (box12134_14_gram114_run0.bind (run row12134Orientation.signs 4 0x951095a890a850a8)) = box12134_14_gram114_run32 := by decide +kernel

private theorem box12134_14_gram114_run : box12134_14_gram102_right.bind (run row12134Orientation.signs 36 0x951095a890a850a85198a09881a75197a895a085a194917487a35193903197ba95a891a897a5a895b76591745183817397ba95ba75a953a997a895a8a89595a491a4a19487a3a893) = box12134_14_gram114_run32 :=
  run_from_eq row12134Orientation.signs 32 4 0x951095a890a850a85198a09881a75197a895a085a194917487a35193903197ba95a891a897a5a895b76591745183817397ba95ba75a953a997a895a8a89595a491a4a19487a3a893 box12134_14_gram114_run0_eq (box12134_14_gram114_run32_eq)

def box12134_14_gram114 : Tree 12 := .close 36 0x951095a890a850a85198a09881a75197a895a085a194917487a35193903197ba95a891a897a5a895b76591745183817397ba95ba75a953a997a895a8a89595a491a4a19487a3a893
private theorem box12134_14_gram114_checked : box12134_14_gram114.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram102_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram114_run (by decide +kernel)

def box12134_14_gram102 : Tree 12 := .split 0 0x0 9 10 (164191656871557) box12134_14_gram103 box12134_14_gram114
private theorem box12134_14_gram102_checked : box12134_14_gram102.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram101_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram102_run box12134_14_gram102_left_eq box12134_14_gram102_right_eq box12134_14_gram103_checked box12134_14_gram114_checked

private def box12134_14_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram101_right.bind (run row12134Orientation.signs 2 0xb76575a3))).map Grid.toRows)
private def box12134_14_gram115_run0 : Option (Grid 12) := box12134_14_gram115_run0Rows.map Grid.ofRows
private theorem box12134_14_gram115_run0_eq : (box12134_14_gram101_right.bind (run row12134Orientation.signs 2 0xb76575a3)) = box12134_14_gram115_run0 := by decide +kernel

private theorem box12134_14_gram115_run : box12134_14_gram101_right.bind (run row12134Orientation.signs 2 0xb76575a3) = box12134_14_gram115_run0 :=
  box12134_14_gram115_run0_eq

private def box12134_14_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram115_run0 0 0 9 10 (162113685057760) false).map Grid.toRows)
private def box12134_14_gram115_left : Option (Grid 12) := box12134_14_gram115_leftRows.map Grid.ofRows
private theorem box12134_14_gram115_left_eq : splitChild? row12134Orientation.signs box12134_14_gram115_run0 0 0 9 10 (162113685057760) false = box12134_14_gram115_left := by decide +kernel

private def box12134_14_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram115_run0 0 0 9 10 (162113685057760) true).map Grid.toRows)
private def box12134_14_gram115_right : Option (Grid 12) := box12134_14_gram115_rightRows.map Grid.ofRows
private theorem box12134_14_gram115_right_eq : splitChild? row12134Orientation.signs box12134_14_gram115_run0 0 0 9 10 (162113685057760) true = box12134_14_gram115_right := by decide +kernel

private def box12134_14_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram115_left.bind (run row12134Orientation.signs 7 0x40314310403143104031b4a943a9))).map Grid.toRows)
private def box12134_14_gram116_run0 : Option (Grid 12) := box12134_14_gram116_run0Rows.map Grid.ofRows
private theorem box12134_14_gram116_run0_eq : (box12134_14_gram115_left.bind (run row12134Orientation.signs 7 0x40314310403143104031b4a943a9)) = box12134_14_gram116_run0 := by decide +kernel

private theorem box12134_14_gram116_run : box12134_14_gram115_left.bind (run row12134Orientation.signs 7 0x40314310403143104031b4a943a9) = box12134_14_gram116_run0 :=
  box12134_14_gram116_run0_eq

private def box12134_14_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram116_run0 0 0 3 9 (96485009565133) false).map Grid.toRows)
private def box12134_14_gram116_left : Option (Grid 12) := box12134_14_gram116_leftRows.map Grid.ofRows
private theorem box12134_14_gram116_left_eq : splitChild? row12134Orientation.signs box12134_14_gram116_run0 0 0 3 9 (96485009565133) false = box12134_14_gram116_left := by decide +kernel

private def box12134_14_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram116_run0 0 0 3 9 (96485009565133) true).map Grid.toRows)
private def box12134_14_gram116_right : Option (Grid 12) := box12134_14_gram116_rightRows.map Grid.ofRows
private theorem box12134_14_gram116_right_eq : splitChild? row12134Orientation.signs box12134_14_gram116_run0 0 0 3 9 (96485009565133) true = box12134_14_gram116_right := by decide +kernel

private def box12134_14_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram116_left.bind (run row12134Orientation.signs 26 0xa3b9b3a7b765a39475a353404310403143bab3a9b3a7b765a39443104031431040314310b39475a34031431043a9539840314310))).map Grid.toRows)
private def box12134_14_gram117_run0 : Option (Grid 12) := box12134_14_gram117_run0Rows.map Grid.ofRows
private theorem box12134_14_gram117_run0_eq : (box12134_14_gram116_left.bind (run row12134Orientation.signs 26 0xa3b9b3a7b765a39475a353404310403143bab3a9b3a7b765a39443104031431040314310b39475a34031431043a9539840314310)) = box12134_14_gram117_run0 := by decide +kernel

private theorem box12134_14_gram117_run : box12134_14_gram116_left.bind (run row12134Orientation.signs 26 0xa3b9b3a7b765a39475a353404310403143bab3a9b3a7b765a39443104031431040314310b39475a34031431043a9539840314310) = box12134_14_gram117_run0 :=
  box12134_14_gram117_run0_eq

def box12134_14_gram117 : Tree 12 := .close 26 0xa3b9b3a7b765a39475a353404310403143bab3a9b3a7b765a39443104031431040314310b39475a34031431043a9539840314310
private theorem box12134_14_gram117_checked : box12134_14_gram117.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram116_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram117_run (by decide +kernel)

private def box12134_14_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram116_right.bind (run row12134Orientation.signs 12 0xa394403143104031431040314310b39440314310403143a9))).map Grid.toRows)
private def box12134_14_gram118_run0 : Option (Grid 12) := box12134_14_gram118_run0Rows.map Grid.ofRows
private theorem box12134_14_gram118_run0_eq : (box12134_14_gram116_right.bind (run row12134Orientation.signs 12 0xa394403143104031431040314310b39440314310403143a9)) = box12134_14_gram118_run0 := by decide +kernel

private theorem box12134_14_gram118_run : box12134_14_gram116_right.bind (run row12134Orientation.signs 12 0xa394403143104031431040314310b39440314310403143a9) = box12134_14_gram118_run0 :=
  box12134_14_gram118_run0_eq

private def box12134_14_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram118_run0 0 0 9 10 (140583788529184) false).map Grid.toRows)
private def box12134_14_gram118_left : Option (Grid 12) := box12134_14_gram118_leftRows.map Grid.ofRows
private theorem box12134_14_gram118_left_eq : splitChild? row12134Orientation.signs box12134_14_gram118_run0 0 0 9 10 (140583788529184) false = box12134_14_gram118_left := by decide +kernel

private def box12134_14_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram118_run0 0 0 9 10 (140583788529184) true).map Grid.toRows)
private def box12134_14_gram118_right : Option (Grid 12) := box12134_14_gram118_rightRows.map Grid.ofRows
private theorem box12134_14_gram118_right_eq : splitChild? row12134Orientation.signs box12134_14_gram118_run0 0 0 9 10 (140583788529184) true = box12134_14_gram118_right := by decide +kernel

private def box12134_14_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram118_left.bind (run row12134Orientation.signs 9 0x304143bab4a9b3a9b3a7b765a39475a35340))).map Grid.toRows)
private def box12134_14_gram119_run0 : Option (Grid 12) := box12134_14_gram119_run0Rows.map Grid.ofRows
private theorem box12134_14_gram119_run0_eq : (box12134_14_gram118_left.bind (run row12134Orientation.signs 9 0x304143bab4a9b3a9b3a7b765a39475a35340)) = box12134_14_gram119_run0 := by decide +kernel

private theorem box12134_14_gram119_run : box12134_14_gram118_left.bind (run row12134Orientation.signs 9 0x304143bab4a9b3a9b3a7b765a39475a35340) = box12134_14_gram119_run0 :=
  box12134_14_gram119_run0_eq

def box12134_14_gram119 : Tree 12 := .close 9 0x304143bab4a9b3a9b3a7b765a39475a35340
private theorem box12134_14_gram119_checked : box12134_14_gram119.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram118_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram119_run (by decide +kernel)

private def box12134_14_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram118_right.bind (run row12134Orientation.signs 32 0xb0a9b0766095b0a490a4a0947084605487a390a38493a07364524031849095804310421093ba43ba5098b3a7b76575b490a4a394708487a3a8938493a043403195ba54ba43ba64b954b9b4a9b3a9b3a7a085b765a39475a3a89353404310))).map Grid.toRows)
private def box12134_14_gram120_run0 : Option (Grid 12) := box12134_14_gram120_run0Rows.map Grid.ofRows
private theorem box12134_14_gram120_run0_eq : (box12134_14_gram118_right.bind (run row12134Orientation.signs 32 0xb0a9b0766095b0a490a4a0947084605487a390a38493a07364524031849095804310421093ba43ba5098b3a7b76575b490a4a394708487a3a8938493a043403195ba54ba43ba64b954b9b4a9b3a9b3a7a085b765a39475a3a89353404310)) = box12134_14_gram120_run0 := by decide +kernel

private def box12134_14_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram120_run0.bind (run row12134Orientation.signs 15 0xb0a9b0766095b0a490a4a0947084605487a390a38493a073645240318490))).map Grid.toRows)
private def box12134_14_gram120_run32 : Option (Grid 12) := box12134_14_gram120_run32Rows.map Grid.ofRows
private theorem box12134_14_gram120_run32_eq : (box12134_14_gram120_run0.bind (run row12134Orientation.signs 15 0xb0a9b0766095b0a490a4a0947084605487a390a38493a073645240318490)) = box12134_14_gram120_run32 := by decide +kernel

private theorem box12134_14_gram120_run : box12134_14_gram118_right.bind (run row12134Orientation.signs 47 0xb0a9b0766095b0a490a4a0947084605487a390a38493a07364524031849095804310421093ba43ba5098b3a7b76575b490a4a394708487a3a8938493a043403195ba54ba43ba64b954b9b4a9b3a9b3a7a085b765a39475a3a89353404310) = box12134_14_gram120_run32 :=
  run_from_eq row12134Orientation.signs 32 15 0xb0a9b0766095b0a490a4a0947084605487a390a38493a07364524031849095804310421093ba43ba5098b3a7b76575b490a4a394708487a3a8938493a043403195ba54ba43ba64b954b9b4a9b3a9b3a7a085b765a39475a3a89353404310 box12134_14_gram120_run0_eq (box12134_14_gram120_run32_eq)

def box12134_14_gram120 : Tree 12 := .close 47 0xb0a9b0766095b0a490a4a0947084605487a390a38493a07364524031849095804310421093ba43ba5098b3a7b76575b490a4a394708487a3a8938493a043403195ba54ba43ba64b954b9b4a9b3a9b3a7a085b765a39475a3a89353404310
private theorem box12134_14_gram120_checked : box12134_14_gram120.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram118_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram120_run (by decide +kernel)

def box12134_14_gram118 : Tree 12 := .split 12 0xa394403143104031431040314310b39440314310403143a9 9 10 (140583788529184) box12134_14_gram119 box12134_14_gram120
private theorem box12134_14_gram118_checked : box12134_14_gram118.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram116_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram118_run box12134_14_gram118_left_eq box12134_14_gram118_right_eq box12134_14_gram119_checked box12134_14_gram120_checked

def box12134_14_gram116 : Tree 12 := .split 7 0x40314310403143104031b4a943a9 3 9 (96485009565133) box12134_14_gram117 box12134_14_gram118
private theorem box12134_14_gram116_checked : box12134_14_gram116.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram115_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram116_run box12134_14_gram116_left_eq box12134_14_gram116_right_eq box12134_14_gram117_checked box12134_14_gram118_checked

private def box12134_14_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram115_right.bind (run row12134Orientation.signs 11 0xa095958050989031917497ba95ba97a595a491a4a194))).map Grid.toRows)
private def box12134_14_gram121_run0 : Option (Grid 12) := box12134_14_gram121_run0Rows.map Grid.ofRows
private theorem box12134_14_gram121_run0_eq : (box12134_14_gram115_right.bind (run row12134Orientation.signs 11 0xa095958050989031917497ba95ba97a595a491a4a194)) = box12134_14_gram121_run0 := by decide +kernel

private theorem box12134_14_gram121_run : box12134_14_gram115_right.bind (run row12134Orientation.signs 11 0xa095958050989031917497ba95ba97a595a491a4a194) = box12134_14_gram121_run0 :=
  box12134_14_gram121_run0_eq

def box12134_14_gram121 : Tree 12 := .close 11 0xa095958050989031917497ba95ba97a595a491a4a194
private theorem box12134_14_gram121_checked : box12134_14_gram121.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram115_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram121_run (by decide +kernel)

def box12134_14_gram115 : Tree 12 := .split 2 0xb76575a3 9 10 (162113685057760) box12134_14_gram116 box12134_14_gram121
private theorem box12134_14_gram115_checked : box12134_14_gram115.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram101_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram115_run box12134_14_gram115_left_eq box12134_14_gram115_right_eq box12134_14_gram116_checked box12134_14_gram121_checked

def box12134_14_gram101 : Tree 12 := .split 0 0x0 3 10 (-73916127129659) box12134_14_gram102 box12134_14_gram115
private theorem box12134_14_gram101_checked : box12134_14_gram101.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram89_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram101_run box12134_14_gram101_left_eq box12134_14_gram101_right_eq box12134_14_gram102_checked box12134_14_gram115_checked

def box12134_14_gram89 : Tree 12 := .split 6 0xb3985398b89597ba95ba91a4 3 9 (73916127129659) box12134_14_gram90 box12134_14_gram101
theorem box12134_14_gram89_checked : box12134_14_gram89.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram39_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram89_run box12134_14_gram89_left_eq box12134_14_gram89_right_eq box12134_14_gram90_checked box12134_14_gram101_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
