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
private theorem box12134_14_gram62_run : box12134_14_gram40_right.bind (run row12134Orientation.signs 0 0x0) = box12134_14_gram40_right :=
  run_from_zero row12134Orientation.signs 0 box12134_14_gram40_right

private def box12134_14_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram40_right 0 0 3 10 (-73916127129659) false).map Grid.toRows)
private def box12134_14_gram62_left : Option (Grid 12) := box12134_14_gram62_leftRows.map Grid.ofRows
private theorem box12134_14_gram62_left_eq : splitChild? row12134Orientation.signs box12134_14_gram40_right 0 0 3 10 (-73916127129659) false = box12134_14_gram62_left := by decide +kernel

private def box12134_14_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram40_right 0 0 3 10 (-73916127129659) true).map Grid.toRows)
private def box12134_14_gram62_right : Option (Grid 12) := box12134_14_gram62_rightRows.map Grid.ofRows
private theorem box12134_14_gram62_right_eq : splitChild? row12134Orientation.signs box12134_14_gram40_right 0 0 3 10 (-73916127129659) true = box12134_14_gram62_right := by decide +kernel

private theorem box12134_14_gram63_run : box12134_14_gram62_left.bind (run row12134Orientation.signs 0 0x0) = box12134_14_gram62_left :=
  run_from_zero row12134Orientation.signs 0 box12134_14_gram62_left

private def box12134_14_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram62_left 0 0 9 10 (73916127129659) false).map Grid.toRows)
private def box12134_14_gram63_left : Option (Grid 12) := box12134_14_gram63_leftRows.map Grid.ofRows
private theorem box12134_14_gram63_left_eq : splitChild? row12134Orientation.signs box12134_14_gram62_left 0 0 9 10 (73916127129659) false = box12134_14_gram63_left := by decide +kernel

private def box12134_14_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram62_left 0 0 9 10 (73916127129659) true).map Grid.toRows)
private def box12134_14_gram63_right : Option (Grid 12) := box12134_14_gram63_rightRows.map Grid.ofRows
private theorem box12134_14_gram63_right_eq : splitChild? row12134Orientation.signs box12134_14_gram62_left 0 0 9 10 (73916127129659) true = box12134_14_gram63_right := by decide +kernel

private def box12134_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram63_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_14_gram64_run0 : Option (Grid 12) := box12134_14_gram64_run0Rows.map Grid.ofRows
private theorem box12134_14_gram64_run0_eq : (box12134_14_gram63_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_14_gram64_run0 := by decide +kernel

private theorem box12134_14_gram64_run : box12134_14_gram63_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_14_gram64_run0 :=
  box12134_14_gram64_run0_eq

def box12134_14_gram64 : Tree 12 := .close 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9
private theorem box12134_14_gram64_checked : box12134_14_gram64.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram63_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram64_run (by decide +kernel)

private def box12134_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram63_right.bind (run row12134Orientation.signs 1 0x97ba))).map Grid.toRows)
private def box12134_14_gram65_run0 : Option (Grid 12) := box12134_14_gram65_run0Rows.map Grid.ofRows
private theorem box12134_14_gram65_run0_eq : (box12134_14_gram63_right.bind (run row12134Orientation.signs 1 0x97ba)) = box12134_14_gram65_run0 := by decide +kernel

private theorem box12134_14_gram65_run : box12134_14_gram63_right.bind (run row12134Orientation.signs 1 0x97ba) = box12134_14_gram65_run0 :=
  box12134_14_gram65_run0_eq

private def box12134_14_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram65_run0 0 0 3 9 (96485009565133) false).map Grid.toRows)
private def box12134_14_gram65_left : Option (Grid 12) := box12134_14_gram65_leftRows.map Grid.ofRows
private theorem box12134_14_gram65_left_eq : splitChild? row12134Orientation.signs box12134_14_gram65_run0 0 0 3 9 (96485009565133) false = box12134_14_gram65_left := by decide +kernel

private def box12134_14_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram65_run0 0 0 3 9 (96485009565133) true).map Grid.toRows)
private def box12134_14_gram65_right : Option (Grid 12) := box12134_14_gram65_rightRows.map Grid.ofRows
private theorem box12134_14_gram65_right_eq : splitChild? row12134Orientation.signs box12134_14_gram65_run0 0 0 3 9 (96485009565133) true = box12134_14_gram65_right := by decide +kernel

private theorem box12134_14_gram66_run : box12134_14_gram65_left.bind (run row12134Orientation.signs 0 0x0) = box12134_14_gram65_left :=
  run_from_zero row12134Orientation.signs 0 box12134_14_gram65_left

private def box12134_14_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram65_left 0 0 3 10 (-96485009565134) false).map Grid.toRows)
private def box12134_14_gram66_left : Option (Grid 12) := box12134_14_gram66_leftRows.map Grid.ofRows
private theorem box12134_14_gram66_left_eq : splitChild? row12134Orientation.signs box12134_14_gram65_left 0 0 3 10 (-96485009565134) false = box12134_14_gram66_left := by decide +kernel

private def box12134_14_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram65_left 0 0 3 10 (-96485009565134) true).map Grid.toRows)
private def box12134_14_gram66_right : Option (Grid 12) := box12134_14_gram66_rightRows.map Grid.ofRows
private theorem box12134_14_gram66_right_eq : splitChild? row12134Orientation.signs box12134_14_gram65_left 0 0 3 10 (-96485009565134) true = box12134_14_gram66_right := by decide +kernel

private def box12134_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram66_left.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893))).map Grid.toRows)
private def box12134_14_gram67_run0 : Option (Grid 12) := box12134_14_gram67_run0Rows.map Grid.ofRows
private theorem box12134_14_gram67_run0_eq : (box12134_14_gram66_left.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893)) = box12134_14_gram67_run0 := by decide +kernel

private theorem box12134_14_gram67_run : box12134_14_gram66_left.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893) = box12134_14_gram67_run0 :=
  box12134_14_gram67_run0_eq

def box12134_14_gram67 : Tree 12 := .close 7 0x304143b9b3a7b794978387a3a893
private theorem box12134_14_gram67_checked : box12134_14_gram67.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram66_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram67_run (by decide +kernel)

private def box12134_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram66_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893))).map Grid.toRows)
private def box12134_14_gram68_run0 : Option (Grid 12) := box12134_14_gram68_run0Rows.map Grid.ofRows
private theorem box12134_14_gram68_run0_eq : (box12134_14_gram66_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893)) = box12134_14_gram68_run0 := by decide +kernel

private theorem box12134_14_gram68_run : box12134_14_gram66_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893) = box12134_14_gram68_run0 :=
  box12134_14_gram68_run0_eq

def box12134_14_gram68 : Tree 12 := .close 7 0x304143b9b3a7b794978387a3a893
private theorem box12134_14_gram68_checked : box12134_14_gram68.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram66_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram68_run (by decide +kernel)

def box12134_14_gram66 : Tree 12 := .split 0 0x0 3 10 (-96485009565134) box12134_14_gram67 box12134_14_gram68
private theorem box12134_14_gram66_checked : box12134_14_gram66.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram65_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram66_run box12134_14_gram66_left_eq box12134_14_gram66_right_eq box12134_14_gram67_checked box12134_14_gram68_checked

private theorem box12134_14_gram69_run : box12134_14_gram65_right.bind (run row12134Orientation.signs 0 0x0) = box12134_14_gram65_right :=
  run_from_zero row12134Orientation.signs 0 box12134_14_gram65_right

private def box12134_14_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram65_right 0 0 3 10 (-96485009565134) false).map Grid.toRows)
private def box12134_14_gram69_left : Option (Grid 12) := box12134_14_gram69_leftRows.map Grid.ofRows
private theorem box12134_14_gram69_left_eq : splitChild? row12134Orientation.signs box12134_14_gram65_right 0 0 3 10 (-96485009565134) false = box12134_14_gram69_left := by decide +kernel

private def box12134_14_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram65_right 0 0 3 10 (-96485009565134) true).map Grid.toRows)
private def box12134_14_gram69_right : Option (Grid 12) := box12134_14_gram69_rightRows.map Grid.ofRows
private theorem box12134_14_gram69_right_eq : splitChild? row12134Orientation.signs box12134_14_gram65_right 0 0 3 10 (-96485009565134) true = box12134_14_gram69_right := by decide +kernel

private def box12134_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram69_left.bind (run row12134Orientation.signs 3 0x978387a3a893))).map Grid.toRows)
private def box12134_14_gram70_run0 : Option (Grid 12) := box12134_14_gram70_run0Rows.map Grid.ofRows
private theorem box12134_14_gram70_run0_eq : (box12134_14_gram69_left.bind (run row12134Orientation.signs 3 0x978387a3a893)) = box12134_14_gram70_run0 := by decide +kernel

private theorem box12134_14_gram70_run : box12134_14_gram69_left.bind (run row12134Orientation.signs 3 0x978387a3a893) = box12134_14_gram70_run0 :=
  box12134_14_gram70_run0_eq

private def box12134_14_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram70_run0 0 0 9 10 (96485009565133) false).map Grid.toRows)
private def box12134_14_gram70_left : Option (Grid 12) := box12134_14_gram70_leftRows.map Grid.ofRows
private theorem box12134_14_gram70_left_eq : splitChild? row12134Orientation.signs box12134_14_gram70_run0 0 0 9 10 (96485009565133) false = box12134_14_gram70_left := by decide +kernel

private def box12134_14_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram70_run0 0 0 9 10 (96485009565133) true).map Grid.toRows)
private def box12134_14_gram70_right : Option (Grid 12) := box12134_14_gram70_rightRows.map Grid.ofRows
private theorem box12134_14_gram70_right_eq : splitChild? row12134Orientation.signs box12134_14_gram70_run0 0 0 9 10 (96485009565133) true = box12134_14_gram70_right := by decide +kernel

private def box12134_14_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram70_left.bind (run row12134Orientation.signs 8 0x43b943a9b3a793a7a39797a4b79497a3))).map Grid.toRows)
private def box12134_14_gram71_run0 : Option (Grid 12) := box12134_14_gram71_run0Rows.map Grid.ofRows
private theorem box12134_14_gram71_run0_eq : (box12134_14_gram70_left.bind (run row12134Orientation.signs 8 0x43b943a9b3a793a7a39797a4b79497a3)) = box12134_14_gram71_run0 := by decide +kernel

private theorem box12134_14_gram71_run : box12134_14_gram70_left.bind (run row12134Orientation.signs 8 0x43b943a9b3a793a7a39797a4b79497a3) = box12134_14_gram71_run0 :=
  box12134_14_gram71_run0_eq

def box12134_14_gram71 : Tree 12 := .close 8 0x43b943a9b3a793a7a39797a4b79497a3
private theorem box12134_14_gram71_checked : box12134_14_gram71.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram70_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram71_run (by decide +kernel)

private def box12134_14_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram70_right.bind (run row12134Orientation.signs 10 0xa3b9b3a9b3a7b794b3949783b4a943a987a3a893))).map Grid.toRows)
private def box12134_14_gram72_run0 : Option (Grid 12) := box12134_14_gram72_run0Rows.map Grid.ofRows
private theorem box12134_14_gram72_run0_eq : (box12134_14_gram70_right.bind (run row12134Orientation.signs 10 0xa3b9b3a9b3a7b794b3949783b4a943a987a3a893)) = box12134_14_gram72_run0 := by decide +kernel

private theorem box12134_14_gram72_run : box12134_14_gram70_right.bind (run row12134Orientation.signs 10 0xa3b9b3a9b3a7b794b3949783b4a943a987a3a893) = box12134_14_gram72_run0 :=
  box12134_14_gram72_run0_eq

def box12134_14_gram72 : Tree 12 := .close 10 0xa3b9b3a9b3a7b794b3949783b4a943a987a3a893
private theorem box12134_14_gram72_checked : box12134_14_gram72.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram70_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram72_run (by decide +kernel)

def box12134_14_gram70 : Tree 12 := .split 3 0x978387a3a893 9 10 (96485009565133) box12134_14_gram71 box12134_14_gram72
private theorem box12134_14_gram70_checked : box12134_14_gram70.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram69_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram70_run box12134_14_gram70_left_eq box12134_14_gram70_right_eq box12134_14_gram71_checked box12134_14_gram72_checked

private def box12134_14_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram69_right.bind (run row12134Orientation.signs 3 0x978387a3a893))).map Grid.toRows)
private def box12134_14_gram73_run0 : Option (Grid 12) := box12134_14_gram73_run0Rows.map Grid.ofRows
private theorem box12134_14_gram73_run0_eq : (box12134_14_gram69_right.bind (run row12134Orientation.signs 3 0x978387a3a893)) = box12134_14_gram73_run0 := by decide +kernel

private theorem box12134_14_gram73_run : box12134_14_gram69_right.bind (run row12134Orientation.signs 3 0x978387a3a893) = box12134_14_gram73_run0 :=
  box12134_14_gram73_run0_eq

private def box12134_14_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram73_run0 0 0 9 10 (96485009565133) false).map Grid.toRows)
private def box12134_14_gram73_left : Option (Grid 12) := box12134_14_gram73_leftRows.map Grid.ofRows
private theorem box12134_14_gram73_left_eq : splitChild? row12134Orientation.signs box12134_14_gram73_run0 0 0 9 10 (96485009565133) false = box12134_14_gram73_left := by decide +kernel

private def box12134_14_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram73_run0 0 0 9 10 (96485009565133) true).map Grid.toRows)
private def box12134_14_gram73_right : Option (Grid 12) := box12134_14_gram73_rightRows.map Grid.ofRows
private theorem box12134_14_gram73_right_eq : splitChild? row12134Orientation.signs box12134_14_gram73_run0 0 0 9 10 (96485009565133) true = box12134_14_gram73_right := by decide +kernel

private def box12134_14_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram73_left.bind (run row12134Orientation.signs 5 0x304143b9b3a7b79497a3))).map Grid.toRows)
private def box12134_14_gram74_run0 : Option (Grid 12) := box12134_14_gram74_run0Rows.map Grid.ofRows
private theorem box12134_14_gram74_run0_eq : (box12134_14_gram73_left.bind (run row12134Orientation.signs 5 0x304143b9b3a7b79497a3)) = box12134_14_gram74_run0 := by decide +kernel

private theorem box12134_14_gram74_run : box12134_14_gram73_left.bind (run row12134Orientation.signs 5 0x304143b9b3a7b79497a3) = box12134_14_gram74_run0 :=
  box12134_14_gram74_run0_eq

def box12134_14_gram74 : Tree 12 := .close 5 0x304143b9b3a7b79497a3
private theorem box12134_14_gram74_checked : box12134_14_gram74.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram73_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram74_run (by decide +kernel)

private def box12134_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram73_right.bind (run row12134Orientation.signs 9 0xa3b9b3a9b3a7b794b394978343a987a3a893))).map Grid.toRows)
private def box12134_14_gram75_run0 : Option (Grid 12) := box12134_14_gram75_run0Rows.map Grid.ofRows
private theorem box12134_14_gram75_run0_eq : (box12134_14_gram73_right.bind (run row12134Orientation.signs 9 0xa3b9b3a9b3a7b794b394978343a987a3a893)) = box12134_14_gram75_run0 := by decide +kernel

private theorem box12134_14_gram75_run : box12134_14_gram73_right.bind (run row12134Orientation.signs 9 0xa3b9b3a9b3a7b794b394978343a987a3a893) = box12134_14_gram75_run0 :=
  box12134_14_gram75_run0_eq

def box12134_14_gram75 : Tree 12 := .close 9 0xa3b9b3a9b3a7b794b394978343a987a3a893
private theorem box12134_14_gram75_checked : box12134_14_gram75.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram73_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram75_run (by decide +kernel)

def box12134_14_gram73 : Tree 12 := .split 3 0x978387a3a893 9 10 (96485009565133) box12134_14_gram74 box12134_14_gram75
private theorem box12134_14_gram73_checked : box12134_14_gram73.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram69_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram73_run box12134_14_gram73_left_eq box12134_14_gram73_right_eq box12134_14_gram74_checked box12134_14_gram75_checked

def box12134_14_gram69 : Tree 12 := .split 0 0x0 3 10 (-96485009565134) box12134_14_gram70 box12134_14_gram73
private theorem box12134_14_gram69_checked : box12134_14_gram69.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram65_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram69_run box12134_14_gram69_left_eq box12134_14_gram69_right_eq box12134_14_gram70_checked box12134_14_gram73_checked

def box12134_14_gram65 : Tree 12 := .split 1 0x97ba 3 9 (96485009565133) box12134_14_gram66 box12134_14_gram69
private theorem box12134_14_gram65_checked : box12134_14_gram65.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram63_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram65_run box12134_14_gram65_left_eq box12134_14_gram65_right_eq box12134_14_gram66_checked box12134_14_gram69_checked

def box12134_14_gram63 : Tree 12 := .split 0 0x0 9 10 (73916127129659) box12134_14_gram64 box12134_14_gram65
private theorem box12134_14_gram63_checked : box12134_14_gram63.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram62_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram63_run box12134_14_gram63_left_eq box12134_14_gram63_right_eq box12134_14_gram64_checked box12134_14_gram65_checked

private theorem box12134_14_gram76_run : box12134_14_gram62_right.bind (run row12134Orientation.signs 0 0x0) = box12134_14_gram62_right :=
  run_from_zero row12134Orientation.signs 0 box12134_14_gram62_right

private def box12134_14_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram62_right 0 0 9 10 (73916127129659) false).map Grid.toRows)
private def box12134_14_gram76_left : Option (Grid 12) := box12134_14_gram76_leftRows.map Grid.ofRows
private theorem box12134_14_gram76_left_eq : splitChild? row12134Orientation.signs box12134_14_gram62_right 0 0 9 10 (73916127129659) false = box12134_14_gram76_left := by decide +kernel

private def box12134_14_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram62_right 0 0 9 10 (73916127129659) true).map Grid.toRows)
private def box12134_14_gram76_right : Option (Grid 12) := box12134_14_gram76_rightRows.map Grid.ofRows
private theorem box12134_14_gram76_right_eq : splitChild? row12134Orientation.signs box12134_14_gram62_right 0 0 9 10 (73916127129659) true = box12134_14_gram76_right := by decide +kernel

private def box12134_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram76_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_14_gram77_run0 : Option (Grid 12) := box12134_14_gram77_run0Rows.map Grid.ofRows
private theorem box12134_14_gram77_run0_eq : (box12134_14_gram76_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_14_gram77_run0 := by decide +kernel

private theorem box12134_14_gram77_run : box12134_14_gram76_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_14_gram77_run0 :=
  box12134_14_gram77_run0_eq

def box12134_14_gram77 : Tree 12 := .close 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9
private theorem box12134_14_gram77_checked : box12134_14_gram77.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram76_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram77_run (by decide +kernel)

private def box12134_14_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram76_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_14_gram78_run0 : Option (Grid 12) := box12134_14_gram78_run0Rows.map Grid.ofRows
private theorem box12134_14_gram78_run0_eq : (box12134_14_gram76_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_14_gram78_run0 := by decide +kernel

private theorem box12134_14_gram78_run : box12134_14_gram76_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_14_gram78_run0 :=
  box12134_14_gram78_run0_eq

private def box12134_14_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram78_run0 0 0 3 9 (96485009565133) false).map Grid.toRows)
private def box12134_14_gram78_left : Option (Grid 12) := box12134_14_gram78_leftRows.map Grid.ofRows
private theorem box12134_14_gram78_left_eq : splitChild? row12134Orientation.signs box12134_14_gram78_run0 0 0 3 9 (96485009565133) false = box12134_14_gram78_left := by decide +kernel

private def box12134_14_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram78_run0 0 0 3 9 (96485009565133) true).map Grid.toRows)
private def box12134_14_gram78_right : Option (Grid 12) := box12134_14_gram78_rightRows.map Grid.ofRows
private theorem box12134_14_gram78_right_eq : splitChild? row12134Orientation.signs box12134_14_gram78_run0 0 0 3 9 (96485009565133) true = box12134_14_gram78_right := by decide +kernel

private def box12134_14_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram78_left.bind (run row12134Orientation.signs 2 0x403143a9))).map Grid.toRows)
private def box12134_14_gram79_run0 : Option (Grid 12) := box12134_14_gram79_run0Rows.map Grid.ofRows
private theorem box12134_14_gram79_run0_eq : (box12134_14_gram78_left.bind (run row12134Orientation.signs 2 0x403143a9)) = box12134_14_gram79_run0 := by decide +kernel

private theorem box12134_14_gram79_run : box12134_14_gram78_left.bind (run row12134Orientation.signs 2 0x403143a9) = box12134_14_gram79_run0 :=
  box12134_14_gram79_run0_eq

private def box12134_14_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram79_run0 0 0 3 10 (-51347244694185) false).map Grid.toRows)
private def box12134_14_gram79_left : Option (Grid 12) := box12134_14_gram79_leftRows.map Grid.ofRows
private theorem box12134_14_gram79_left_eq : splitChild? row12134Orientation.signs box12134_14_gram79_run0 0 0 3 10 (-51347244694185) false = box12134_14_gram79_left := by decide +kernel

private def box12134_14_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram79_run0 0 0 3 10 (-51347244694185) true).map Grid.toRows)
private def box12134_14_gram79_right : Option (Grid 12) := box12134_14_gram79_rightRows.map Grid.ofRows
private theorem box12134_14_gram79_right_eq : splitChild? row12134Orientation.signs box12134_14_gram79_run0 0 0 3 10 (-51347244694185) true = box12134_14_gram79_right := by decide +kernel

private def box12134_14_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram79_left.bind (run row12134Orientation.signs 21 0xa3b9b3a7b794b4934310a3b9b3a9b3a7b794b39497834031431097ba43b9b3a7b39487a3a89340314310))).map Grid.toRows)
private def box12134_14_gram80_run0 : Option (Grid 12) := box12134_14_gram80_run0Rows.map Grid.ofRows
private theorem box12134_14_gram80_run0_eq : (box12134_14_gram79_left.bind (run row12134Orientation.signs 21 0xa3b9b3a7b794b4934310a3b9b3a9b3a7b794b39497834031431097ba43b9b3a7b39487a3a89340314310)) = box12134_14_gram80_run0 := by decide +kernel

private theorem box12134_14_gram80_run : box12134_14_gram79_left.bind (run row12134Orientation.signs 21 0xa3b9b3a7b794b4934310a3b9b3a9b3a7b794b39497834031431097ba43b9b3a7b39487a3a89340314310) = box12134_14_gram80_run0 :=
  box12134_14_gram80_run0_eq

def box12134_14_gram80 : Tree 12 := .close 21 0xa3b9b3a7b794b4934310a3b9b3a9b3a7b794b39497834031431097ba43b9b3a7b39487a3a89340314310
private theorem box12134_14_gram80_checked : box12134_14_gram80.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram79_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram80_run (by decide +kernel)

private def box12134_14_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram79_right.bind (run row12134Orientation.signs 16 0x90314031431053984031431095b8b8a34031431043bab3a9b3a7b39440314310))).map Grid.toRows)
private def box12134_14_gram81_run0 : Option (Grid 12) := box12134_14_gram81_run0Rows.map Grid.ofRows
private theorem box12134_14_gram81_run0_eq : (box12134_14_gram79_right.bind (run row12134Orientation.signs 16 0x90314031431053984031431095b8b8a34031431043bab3a9b3a7b39440314310)) = box12134_14_gram81_run0 := by decide +kernel

private theorem box12134_14_gram81_run : box12134_14_gram79_right.bind (run row12134Orientation.signs 16 0x90314031431053984031431095b8b8a34031431043bab3a9b3a7b39440314310) = box12134_14_gram81_run0 :=
  box12134_14_gram81_run0_eq

private def box12134_14_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram81_run0 0 0 9 10 (96485009565133) false).map Grid.toRows)
private def box12134_14_gram81_left : Option (Grid 12) := box12134_14_gram81_leftRows.map Grid.ofRows
private theorem box12134_14_gram81_left_eq : splitChild? row12134Orientation.signs box12134_14_gram81_run0 0 0 9 10 (96485009565133) false = box12134_14_gram81_left := by decide +kernel

private def box12134_14_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram81_run0 0 0 9 10 (96485009565133) true).map Grid.toRows)
private def box12134_14_gram81_right : Option (Grid 12) := box12134_14_gram81_rightRows.map Grid.ofRows
private theorem box12134_14_gram81_right_eq : splitChild? row12134Orientation.signs box12134_14_gram81_run0 0 0 9 10 (96485009565133) true = box12134_14_gram81_right := by decide +kernel

private def box12134_14_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram81_left.bind (run row12134Orientation.signs 32 0xb076b0a4a09460746054b7a3b4a354a390a37043645260524231403154a05340324021304310421043ba64b95098b3a796b590a4a39442a3a0434031958032404310421043ba95b8b3a7a394b8a3b7a342a34031431043bab3a7b3a4a394b7a340314310b3a4a394a094403143109043403143104031431043a9))).map Grid.toRows)
private def box12134_14_gram82_run0 : Option (Grid 12) := box12134_14_gram82_run0Rows.map Grid.ofRows
private theorem box12134_14_gram82_run0_eq : (box12134_14_gram81_left.bind (run row12134Orientation.signs 32 0xb076b0a4a09460746054b7a3b4a354a390a37043645260524231403154a05340324021304310421043ba64b95098b3a796b590a4a39442a3a0434031958032404310421043ba95b8b3a7a394b8a3b7a342a34031431043bab3a7b3a4a394b7a340314310b3a4a394a094403143109043403143104031431043a9)) = box12134_14_gram82_run0 := by decide +kernel

private def box12134_14_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram82_run0.bind (run row12134Orientation.signs 29 0xb076b0a4a09460746054b7a3b4a354a390a37043645260524231403154a05340324021304310421043ba64b95098b3a796b590a4a39442a3a043))).map Grid.toRows)
private def box12134_14_gram82_run32 : Option (Grid 12) := box12134_14_gram82_run32Rows.map Grid.ofRows
private theorem box12134_14_gram82_run32_eq : (box12134_14_gram82_run0.bind (run row12134Orientation.signs 29 0xb076b0a4a09460746054b7a3b4a354a390a37043645260524231403154a05340324021304310421043ba64b95098b3a796b590a4a39442a3a043)) = box12134_14_gram82_run32 := by decide +kernel

private theorem box12134_14_gram82_run : box12134_14_gram81_left.bind (run row12134Orientation.signs 61 0xb076b0a4a09460746054b7a3b4a354a390a37043645260524231403154a05340324021304310421043ba64b95098b3a796b590a4a39442a3a0434031958032404310421043ba95b8b3a7a394b8a3b7a342a34031431043bab3a7b3a4a394b7a340314310b3a4a394a094403143109043403143104031431043a9) = box12134_14_gram82_run32 :=
  run_from_eq row12134Orientation.signs 32 29 0xb076b0a4a09460746054b7a3b4a354a390a37043645260524231403154a05340324021304310421043ba64b95098b3a796b590a4a39442a3a0434031958032404310421043ba95b8b3a7a394b8a3b7a342a34031431043bab3a7b3a4a394b7a340314310b3a4a394a094403143109043403143104031431043a9 box12134_14_gram82_run0_eq (box12134_14_gram82_run32_eq)

def box12134_14_gram82 : Tree 12 := .close 61 0xb076b0a4a09460746054b7a3b4a354a390a37043645260524231403154a05340324021304310421043ba64b95098b3a796b590a4a39442a3a0434031958032404310421043ba95b8b3a7a394b8a3b7a342a34031431043bab3a7b3a4a394b7a340314310b3a4a394a094403143109043403143104031431043a9
private theorem box12134_14_gram82_checked : box12134_14_gram82.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram81_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram82_run (by decide +kernel)

private def box12134_14_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram81_right.bind (run row12134Orientation.signs 8 0xa3b9b3a7b76593a4a39475a353404310))).map Grid.toRows)
private def box12134_14_gram83_run0 : Option (Grid 12) := box12134_14_gram83_run0Rows.map Grid.ofRows
private theorem box12134_14_gram83_run0_eq : (box12134_14_gram81_right.bind (run row12134Orientation.signs 8 0xa3b9b3a7b76593a4a39475a353404310)) = box12134_14_gram83_run0 := by decide +kernel

private theorem box12134_14_gram83_run : box12134_14_gram81_right.bind (run row12134Orientation.signs 8 0xa3b9b3a7b76593a4a39475a353404310) = box12134_14_gram83_run0 :=
  box12134_14_gram83_run0_eq

def box12134_14_gram83 : Tree 12 := .close 8 0xa3b9b3a7b76593a4a39475a353404310
private theorem box12134_14_gram83_checked : box12134_14_gram83.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram81_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram83_run (by decide +kernel)

def box12134_14_gram81 : Tree 12 := .split 16 0x90314031431053984031431095b8b8a34031431043bab3a9b3a7b39440314310 9 10 (96485009565133) box12134_14_gram82 box12134_14_gram83
private theorem box12134_14_gram81_checked : box12134_14_gram81.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram79_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram81_run box12134_14_gram81_left_eq box12134_14_gram81_right_eq box12134_14_gram82_checked box12134_14_gram83_checked

def box12134_14_gram79 : Tree 12 := .split 2 0x403143a9 3 10 (-51347244694185) box12134_14_gram80 box12134_14_gram81
private theorem box12134_14_gram79_checked : box12134_14_gram79.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram78_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram79_run box12134_14_gram79_left_eq box12134_14_gram79_right_eq box12134_14_gram80_checked box12134_14_gram81_checked

private def box12134_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram78_right.bind (run row12134Orientation.signs 8 0xb39443104031431040314310403143a9))).map Grid.toRows)
private def box12134_14_gram84_run0 : Option (Grid 12) := box12134_14_gram84_run0Rows.map Grid.ofRows
private theorem box12134_14_gram84_run0_eq : (box12134_14_gram78_right.bind (run row12134Orientation.signs 8 0xb39443104031431040314310403143a9)) = box12134_14_gram84_run0 := by decide +kernel

private theorem box12134_14_gram84_run : box12134_14_gram78_right.bind (run row12134Orientation.signs 8 0xb39443104031431040314310403143a9) = box12134_14_gram84_run0 :=
  box12134_14_gram84_run0_eq

private def box12134_14_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram84_run0 0 0 3 10 (-51347244694185) false).map Grid.toRows)
private def box12134_14_gram84_left : Option (Grid 12) := box12134_14_gram84_leftRows.map Grid.ofRows
private theorem box12134_14_gram84_left_eq : splitChild? row12134Orientation.signs box12134_14_gram84_run0 0 0 3 10 (-51347244694185) false = box12134_14_gram84_left := by decide +kernel

private def box12134_14_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram84_run0 0 0 3 10 (-51347244694185) true).map Grid.toRows)
private def box12134_14_gram84_right : Option (Grid 12) := box12134_14_gram84_rightRows.map Grid.ofRows
private theorem box12134_14_gram84_right_eq : splitChild? row12134Orientation.signs box12134_14_gram84_run0 0 0 3 10 (-51347244694185) true = box12134_14_gram84_right := by decide +kernel

private def box12134_14_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram84_left.bind (run row12134Orientation.signs 32 0xa073a043704370424231403132402130431043bab3a772a4b794b394b4a342a3b49342314031324021304310421043bab3a7b794b394978340318740324021304310421043bab3a7b794b394708484939783804340318740324043104210708442a384934031431043bab3a7b7949783403197ba43bab3a9b3a7b76587a375a3a893))).map Grid.toRows)
private def box12134_14_gram85_run0 : Option (Grid 12) := box12134_14_gram85_run0Rows.map Grid.ofRows
private theorem box12134_14_gram85_run0_eq : (box12134_14_gram84_left.bind (run row12134Orientation.signs 32 0xa073a043704370424231403132402130431043bab3a772a4b794b394b4a342a3b49342314031324021304310421043bab3a7b794b394978340318740324021304310421043bab3a7b794b394708484939783804340318740324043104210708442a384934031431043bab3a7b7949783403197ba43bab3a9b3a7b76587a375a3a893)) = box12134_14_gram85_run0 := by decide +kernel

private def box12134_14_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram85_run0.bind (run row12134Orientation.signs 32 0xa073a043704370424231403132402130431043bab3a772a4b794b394b4a342a3b49342314031324021304310421043bab3a7b794b394978340318740324021304310))).map Grid.toRows)
private def box12134_14_gram85_run32 : Option (Grid 12) := box12134_14_gram85_run32Rows.map Grid.ofRows
private theorem box12134_14_gram85_run32_eq : (box12134_14_gram85_run0.bind (run row12134Orientation.signs 32 0xa073a043704370424231403132402130431043bab3a772a4b794b394b4a342a3b49342314031324021304310421043bab3a7b794b394978340318740324021304310)) = box12134_14_gram85_run32 := by decide +kernel

private def box12134_14_gram85_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram85_run32.bind (run row12134Orientation.signs 1 0xa073))).map Grid.toRows)
private def box12134_14_gram85_run64 : Option (Grid 12) := box12134_14_gram85_run64Rows.map Grid.ofRows
private theorem box12134_14_gram85_run64_eq : (box12134_14_gram85_run32.bind (run row12134Orientation.signs 1 0xa073)) = box12134_14_gram85_run64 := by decide +kernel

private theorem box12134_14_gram85_run : box12134_14_gram84_left.bind (run row12134Orientation.signs 65 0xa073a043704370424231403132402130431043bab3a772a4b794b394b4a342a3b49342314031324021304310421043bab3a7b794b394978340318740324021304310421043bab3a7b794b394708484939783804340318740324043104210708442a384934031431043bab3a7b7949783403197ba43bab3a9b3a7b76587a375a3a893) = box12134_14_gram85_run64 :=
  run_from_eq row12134Orientation.signs 32 33 0xa073a043704370424231403132402130431043bab3a772a4b794b394b4a342a3b49342314031324021304310421043bab3a7b794b394978340318740324021304310421043bab3a7b794b394708484939783804340318740324043104210708442a384934031431043bab3a7b7949783403197ba43bab3a9b3a7b76587a375a3a893 box12134_14_gram85_run0_eq (run_from_eq row12134Orientation.signs 32 1 0xa073a043704370424231403132402130431043bab3a772a4b794b394b4a342a3b49342314031324021304310421043bab3a7b794b394978340318740324021304310 box12134_14_gram85_run32_eq (box12134_14_gram85_run64_eq))

def box12134_14_gram85 : Tree 12 := .close 65 0xa073a043704370424231403132402130431043bab3a772a4b794b394b4a342a3b49342314031324021304310421043bab3a7b794b394978340318740324021304310421043bab3a7b794b394708484939783804340318740324043104210708442a384934031431043bab3a7b7949783403197ba43bab3a9b3a7b76587a375a3a893
private theorem box12134_14_gram85_checked : box12134_14_gram85.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram84_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram85_run (by decide +kernel)

private def box12134_14_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram84_right.bind (run row12134Orientation.signs 32 0x43bab3a7b394a3944031431043bab3a7b765b394a39475a3b4a340315340431053984031431043ba95b8b394a394b8a34031431043baa3944031431043bab394a394403143104031431043bab394b4a3403143104031431040314310403143bab3a9b3a7))).map Grid.toRows)
private def box12134_14_gram86_run0 : Option (Grid 12) := box12134_14_gram86_run0Rows.map Grid.ofRows
private theorem box12134_14_gram86_run0_eq : (box12134_14_gram84_right.bind (run row12134Orientation.signs 32 0x43bab3a7b394a3944031431043bab3a7b765b394a39475a3b4a340315340431053984031431043ba95b8b394a394b8a34031431043baa3944031431043bab394a394403143104031431043bab394b4a3403143104031431040314310403143bab3a9b3a7)) = box12134_14_gram86_run0 := by decide +kernel

private def box12134_14_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram86_run0.bind (run row12134Orientation.signs 18 0x43bab3a7b394a3944031431043bab3a7b765b394a39475a3b4a340315340431053984031))).map Grid.toRows)
private def box12134_14_gram86_run32 : Option (Grid 12) := box12134_14_gram86_run32Rows.map Grid.ofRows
private theorem box12134_14_gram86_run32_eq : (box12134_14_gram86_run0.bind (run row12134Orientation.signs 18 0x43bab3a7b394a3944031431043bab3a7b765b394a39475a3b4a340315340431053984031)) = box12134_14_gram86_run32 := by decide +kernel

private theorem box12134_14_gram86_run : box12134_14_gram84_right.bind (run row12134Orientation.signs 50 0x43bab3a7b394a3944031431043bab3a7b765b394a39475a3b4a340315340431053984031431043ba95b8b394a394b8a34031431043baa3944031431043bab394a394403143104031431043bab394b4a3403143104031431040314310403143bab3a9b3a7) = box12134_14_gram86_run32 :=
  run_from_eq row12134Orientation.signs 32 18 0x43bab3a7b394a3944031431043bab3a7b765b394a39475a3b4a340315340431053984031431043ba95b8b394a394b8a34031431043baa3944031431043bab394a394403143104031431043bab394b4a3403143104031431040314310403143bab3a9b3a7 box12134_14_gram86_run0_eq (box12134_14_gram86_run32_eq)

private def box12134_14_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram86_run32 0 0 9 10 (96485009565133) false).map Grid.toRows)
private def box12134_14_gram86_left : Option (Grid 12) := box12134_14_gram86_leftRows.map Grid.ofRows
private theorem box12134_14_gram86_left_eq : splitChild? row12134Orientation.signs box12134_14_gram86_run32 0 0 9 10 (96485009565133) false = box12134_14_gram86_left := by decide +kernel

private def box12134_14_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram86_run32 0 0 9 10 (96485009565133) true).map Grid.toRows)
private def box12134_14_gram86_right : Option (Grid 12) := box12134_14_gram86_rightRows.map Grid.ofRows
private theorem box12134_14_gram86_right_eq : splitChild? row12134Orientation.signs box12134_14_gram86_run32 0 0 9 10 (96485009565133) true = box12134_14_gram86_right := by decide +kernel

private def box12134_14_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram86_left.bind (run row12134Orientation.signs 6 0x93a443104031431043a94031))).map Grid.toRows)
private def box12134_14_gram87_run0 : Option (Grid 12) := box12134_14_gram87_run0Rows.map Grid.ofRows
private theorem box12134_14_gram87_run0_eq : (box12134_14_gram86_left.bind (run row12134Orientation.signs 6 0x93a443104031431043a94031)) = box12134_14_gram87_run0 := by decide +kernel

private theorem box12134_14_gram87_run : box12134_14_gram86_left.bind (run row12134Orientation.signs 6 0x93a443104031431043a94031) = box12134_14_gram87_run0 :=
  box12134_14_gram87_run0_eq

def box12134_14_gram87 : Tree 12 := .close 6 0x93a443104031431043a94031
private theorem box12134_14_gram87_checked : box12134_14_gram87.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram86_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram87_run (by decide +kernel)

private def box12134_14_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram86_right.bind (run row12134Orientation.signs 3 0xa394a9434310))).map Grid.toRows)
private def box12134_14_gram88_run0 : Option (Grid 12) := box12134_14_gram88_run0Rows.map Grid.ofRows
private theorem box12134_14_gram88_run0_eq : (box12134_14_gram86_right.bind (run row12134Orientation.signs 3 0xa394a9434310)) = box12134_14_gram88_run0 := by decide +kernel

private theorem box12134_14_gram88_run : box12134_14_gram86_right.bind (run row12134Orientation.signs 3 0xa394a9434310) = box12134_14_gram88_run0 :=
  box12134_14_gram88_run0_eq

def box12134_14_gram88 : Tree 12 := .close 3 0xa394a9434310
private theorem box12134_14_gram88_checked : box12134_14_gram88.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram86_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram88_run (by decide +kernel)

def box12134_14_gram86 : Tree 12 := .split 50 0x43bab3a7b394a3944031431043bab3a7b765b394a39475a3b4a340315340431053984031431043ba95b8b394a394b8a34031431043baa3944031431043bab394a394403143104031431043bab394b4a3403143104031431040314310403143bab3a9b3a7 9 10 (96485009565133) box12134_14_gram87 box12134_14_gram88
private theorem box12134_14_gram86_checked : box12134_14_gram86.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram84_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram86_run box12134_14_gram86_left_eq box12134_14_gram86_right_eq box12134_14_gram87_checked box12134_14_gram88_checked

def box12134_14_gram84 : Tree 12 := .split 8 0xb39443104031431040314310403143a9 3 10 (-51347244694185) box12134_14_gram85 box12134_14_gram86
private theorem box12134_14_gram84_checked : box12134_14_gram84.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram78_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram84_run box12134_14_gram84_left_eq box12134_14_gram84_right_eq box12134_14_gram85_checked box12134_14_gram86_checked

def box12134_14_gram78 : Tree 12 := .split 1 0xb4a9 3 9 (96485009565133) box12134_14_gram79 box12134_14_gram84
private theorem box12134_14_gram78_checked : box12134_14_gram78.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram76_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram78_run box12134_14_gram78_left_eq box12134_14_gram78_right_eq box12134_14_gram79_checked box12134_14_gram84_checked

def box12134_14_gram76 : Tree 12 := .split 0 0x0 9 10 (73916127129659) box12134_14_gram77 box12134_14_gram78
private theorem box12134_14_gram76_checked : box12134_14_gram76.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram62_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram76_run box12134_14_gram76_left_eq box12134_14_gram76_right_eq box12134_14_gram77_checked box12134_14_gram78_checked

def box12134_14_gram62 : Tree 12 := .split 0 0x0 3 10 (-73916127129659) box12134_14_gram63 box12134_14_gram76
theorem box12134_14_gram62_checked : box12134_14_gram62.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram40_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram62_run box12134_14_gram62_left_eq box12134_14_gram62_right_eq box12134_14_gram63_checked box12134_14_gram76_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
