module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

/-! # Gram checks for row 30328 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_25_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram166_right.bind (run row30328Orientation.signs 5 0x65a772b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_25_gram182_run0 : Option (Grid 12) := box30328_25_gram182_run0Rows.map Grid.ofRows
private theorem box30328_25_gram182_run0_eq : (box30328_25_gram166_right.bind (run row30328Orientation.signs 5 0x65a772b5a1b5b2a5ba75)) = box30328_25_gram182_run0 := by decide +kernel

private theorem box30328_25_gram182_run : box30328_25_gram166_right.bind (run row30328Orientation.signs 5 0x65a772b5a1b5b2a5ba75) = box30328_25_gram182_run0 :=
  box30328_25_gram182_run0_eq

private def box30328_25_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram182_run0 0 0 0 5 (140544712837054) false).map Grid.toRows)
private def box30328_25_gram182_left : Option (Grid 12) := box30328_25_gram182_leftRows.map Grid.ofRows
private theorem box30328_25_gram182_left_eq : splitChild? row30328Orientation.signs box30328_25_gram182_run0 0 0 0 5 (140544712837054) false = box30328_25_gram182_left := by decide +kernel

private def box30328_25_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram182_run0 0 0 0 5 (140544712837054) true).map Grid.toRows)
private def box30328_25_gram182_right : Option (Grid 12) := box30328_25_gram182_rightRows.map Grid.ofRows
private theorem box30328_25_gram182_right_eq : splitChild? row30328Orientation.signs box30328_25_gram182_run0 0 0 0 5 (140544712837054) true = box30328_25_gram182_right := by decide +kernel

private def box30328_25_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram182_left.bind (run row30328Orientation.signs 5 0x72a0a0b5b052a0512150))).map Grid.toRows)
private def box30328_25_gram183_run0 : Option (Grid 12) := box30328_25_gram183_run0Rows.map Grid.ofRows
private theorem box30328_25_gram183_run0_eq : (box30328_25_gram182_left.bind (run row30328Orientation.signs 5 0x72a0a0b5b052a0512150)) = box30328_25_gram183_run0 := by decide +kernel

private theorem box30328_25_gram183_run : box30328_25_gram182_left.bind (run row30328Orientation.signs 5 0x72a0a0b5b052a0512150) = box30328_25_gram183_run0 :=
  box30328_25_gram183_run0_eq

private def box30328_25_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram183_run0 0 0 0 7 (49816930048273) false).map Grid.toRows)
private def box30328_25_gram183_left : Option (Grid 12) := box30328_25_gram183_leftRows.map Grid.ofRows
private theorem box30328_25_gram183_left_eq : splitChild? row30328Orientation.signs box30328_25_gram183_run0 0 0 0 7 (49816930048273) false = box30328_25_gram183_left := by decide +kernel

private def box30328_25_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram183_run0 0 0 0 7 (49816930048273) true).map Grid.toRows)
private def box30328_25_gram183_right : Option (Grid 12) := box30328_25_gram183_rightRows.map Grid.ofRows
private theorem box30328_25_gram183_right_eq : splitChild? row30328Orientation.signs box30328_25_gram183_run0 0 0 0 7 (49816930048273) true = box30328_25_gram183_right := by decide +kernel

private def box30328_25_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram183_left.bind (run row30328Orientation.signs 7 0x70a5a075a051a120a0b7b0a7a072))).map Grid.toRows)
private def box30328_25_gram184_run0 : Option (Grid 12) := box30328_25_gram184_run0Rows.map Grid.ofRows
private theorem box30328_25_gram184_run0_eq : (box30328_25_gram183_left.bind (run row30328Orientation.signs 7 0x70a5a075a051a120a0b7b0a7a072)) = box30328_25_gram184_run0 := by decide +kernel

private theorem box30328_25_gram184_run : box30328_25_gram183_left.bind (run row30328Orientation.signs 7 0x70a5a075a051a120a0b7b0a7a072) = box30328_25_gram184_run0 :=
  box30328_25_gram184_run0_eq

def box30328_25_gram184 : Tree 12 := .close 7 0x70a5a075a051a120a0b7b0a7a072
private theorem box30328_25_gram184_checked : box30328_25_gram184.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram183_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram184_run (by decide +kernel)

private theorem box30328_25_gram185_run : box30328_25_gram183_right.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram183_right :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram183_right

private def box30328_25_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram183_right 0 0 5 7 (-147067109458813) false).map Grid.toRows)
private def box30328_25_gram185_left : Option (Grid 12) := box30328_25_gram185_leftRows.map Grid.ofRows
private theorem box30328_25_gram185_left_eq : splitChild? row30328Orientation.signs box30328_25_gram183_right 0 0 5 7 (-147067109458813) false = box30328_25_gram185_left := by decide +kernel

private def box30328_25_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram183_right 0 0 5 7 (-147067109458813) true).map Grid.toRows)
private def box30328_25_gram185_right : Option (Grid 12) := box30328_25_gram185_rightRows.map Grid.ofRows
private theorem box30328_25_gram185_right_eq : splitChild? row30328Orientation.signs box30328_25_gram183_right 0 0 5 7 (-147067109458813) true = box30328_25_gram185_right := by decide +kernel

private def box30328_25_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram185_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_25_gram186_run0 : Option (Grid 12) := box30328_25_gram186_run0Rows.map Grid.ofRows
private theorem box30328_25_gram186_run0_eq : (box30328_25_gram185_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75)) = box30328_25_gram186_run0 := by decide +kernel

private theorem box30328_25_gram186_run : box30328_25_gram185_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75) = box30328_25_gram186_run0 :=
  box30328_25_gram186_run0_eq

def box30328_25_gram186 : Tree 12 := .close 8 0xa075a072a051725072b5a1b5b2a5ba75
private theorem box30328_25_gram186_checked : box30328_25_gram186.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram185_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram186_run (by decide +kernel)

private def box30328_25_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram185_right.bind (run row30328Orientation.signs 7 0x70517150712072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_25_gram187_run0 : Option (Grid 12) := box30328_25_gram187_run0Rows.map Grid.ofRows
private theorem box30328_25_gram187_run0_eq : (box30328_25_gram185_right.bind (run row30328Orientation.signs 7 0x70517150712072b5b2a571a5ba75)) = box30328_25_gram187_run0 := by decide +kernel

private theorem box30328_25_gram187_run : box30328_25_gram185_right.bind (run row30328Orientation.signs 7 0x70517150712072b5b2a571a5ba75) = box30328_25_gram187_run0 :=
  box30328_25_gram187_run0_eq

def box30328_25_gram187 : Tree 12 := .close 7 0x70517150712072b5b2a571a5ba75
private theorem box30328_25_gram187_checked : box30328_25_gram187.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram185_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram187_run (by decide +kernel)

def box30328_25_gram185 : Tree 12 := .split 0 0x0 5 7 (-147067109458813) box30328_25_gram186 box30328_25_gram187
private theorem box30328_25_gram185_checked : box30328_25_gram185.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram183_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram185_run box30328_25_gram185_left_eq box30328_25_gram185_right_eq box30328_25_gram186_checked box30328_25_gram187_checked

def box30328_25_gram183 : Tree 12 := .split 5 0x72a0a0b5b052a0512150 0 7 (49816930048273) box30328_25_gram184 box30328_25_gram185
private theorem box30328_25_gram183_checked : box30328_25_gram183.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram182_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram183_run box30328_25_gram183_left_eq box30328_25_gram183_right_eq box30328_25_gram184_checked box30328_25_gram185_checked

private def box30328_25_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram182_right.bind (run row30328Orientation.signs 2 0x60522150))).map Grid.toRows)
private def box30328_25_gram188_run0 : Option (Grid 12) := box30328_25_gram188_run0Rows.map Grid.ofRows
private theorem box30328_25_gram188_run0_eq : (box30328_25_gram182_right.bind (run row30328Orientation.signs 2 0x60522150)) = box30328_25_gram188_run0 := by decide +kernel

private theorem box30328_25_gram188_run : box30328_25_gram182_right.bind (run row30328Orientation.signs 2 0x60522150) = box30328_25_gram188_run0 :=
  box30328_25_gram188_run0_eq

private def box30328_25_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram188_run0 0 0 0 7 (49816930048273) false).map Grid.toRows)
private def box30328_25_gram188_left : Option (Grid 12) := box30328_25_gram188_leftRows.map Grid.ofRows
private theorem box30328_25_gram188_left_eq : splitChild? row30328Orientation.signs box30328_25_gram188_run0 0 0 0 7 (49816930048273) false = box30328_25_gram188_left := by decide +kernel

private def box30328_25_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram188_run0 0 0 0 7 (49816930048273) true).map Grid.toRows)
private def box30328_25_gram188_right : Option (Grid 12) := box30328_25_gram188_rightRows.map Grid.ofRows
private theorem box30328_25_gram188_right_eq : splitChild? row30328Orientation.signs box30328_25_gram188_run0 0 0 0 7 (49816930048273) true = box30328_25_gram188_right := by decide +kernel

private def box30328_25_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram188_left.bind (run row30328Orientation.signs 1 0x7120))).map Grid.toRows)
private def box30328_25_gram189_run0 : Option (Grid 12) := box30328_25_gram189_run0Rows.map Grid.ofRows
private theorem box30328_25_gram189_run0_eq : (box30328_25_gram188_left.bind (run row30328Orientation.signs 1 0x7120)) = box30328_25_gram189_run0 := by decide +kernel

private theorem box30328_25_gram189_run : box30328_25_gram188_left.bind (run row30328Orientation.signs 1 0x7120) = box30328_25_gram189_run0 :=
  box30328_25_gram189_run0_eq

private def box30328_25_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram189_run0 0 0 5 7 (-147067109458813) false).map Grid.toRows)
private def box30328_25_gram189_left : Option (Grid 12) := box30328_25_gram189_leftRows.map Grid.ofRows
private theorem box30328_25_gram189_left_eq : splitChild? row30328Orientation.signs box30328_25_gram189_run0 0 0 5 7 (-147067109458813) false = box30328_25_gram189_left := by decide +kernel

private def box30328_25_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram189_run0 0 0 5 7 (-147067109458813) true).map Grid.toRows)
private def box30328_25_gram189_right : Option (Grid 12) := box30328_25_gram189_rightRows.map Grid.ofRows
private theorem box30328_25_gram189_right_eq : splitChild? row30328Orientation.signs box30328_25_gram189_run0 0 0 5 7 (-147067109458813) true = box30328_25_gram189_right := by decide +kernel

private def box30328_25_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram189_left.bind (run row30328Orientation.signs 7 0x70517150712072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_25_gram190_run0 : Option (Grid 12) := box30328_25_gram190_run0Rows.map Grid.ofRows
private theorem box30328_25_gram190_run0_eq : (box30328_25_gram189_left.bind (run row30328Orientation.signs 7 0x70517150712072b5b2a571a5ba75)) = box30328_25_gram190_run0 := by decide +kernel

private theorem box30328_25_gram190_run : box30328_25_gram189_left.bind (run row30328Orientation.signs 7 0x70517150712072b5b2a571a5ba75) = box30328_25_gram190_run0 :=
  box30328_25_gram190_run0_eq

def box30328_25_gram190 : Tree 12 := .close 7 0x70517150712072b5b2a571a5ba75
private theorem box30328_25_gram190_checked : box30328_25_gram190.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram189_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram190_run (by decide +kernel)

private def box30328_25_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram189_right.bind (run row30328Orientation.signs 6 0x107671a5a165615260526570))).map Grid.toRows)
private def box30328_25_gram191_run0 : Option (Grid 12) := box30328_25_gram191_run0Rows.map Grid.ofRows
private theorem box30328_25_gram191_run0_eq : (box30328_25_gram189_right.bind (run row30328Orientation.signs 6 0x107671a5a165615260526570)) = box30328_25_gram191_run0 := by decide +kernel

private theorem box30328_25_gram191_run : box30328_25_gram189_right.bind (run row30328Orientation.signs 6 0x107671a5a165615260526570) = box30328_25_gram191_run0 :=
  box30328_25_gram191_run0_eq

def box30328_25_gram191 : Tree 12 := .close 6 0x107671a5a165615260526570
private theorem box30328_25_gram191_checked : box30328_25_gram191.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram189_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram191_run (by decide +kernel)

def box30328_25_gram189 : Tree 12 := .split 1 0x7120 5 7 (-147067109458813) box30328_25_gram190 box30328_25_gram191
private theorem box30328_25_gram189_checked : box30328_25_gram189.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram188_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram189_run box30328_25_gram189_left_eq box30328_25_gram189_right_eq box30328_25_gram190_checked box30328_25_gram191_checked

private theorem box30328_25_gram192_run : box30328_25_gram188_right.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram188_right :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram188_right

private def box30328_25_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram188_right 0 0 5 7 (-147067109458813) false).map Grid.toRows)
private def box30328_25_gram192_left : Option (Grid 12) := box30328_25_gram192_leftRows.map Grid.ofRows
private theorem box30328_25_gram192_left_eq : splitChild? row30328Orientation.signs box30328_25_gram188_right 0 0 5 7 (-147067109458813) false = box30328_25_gram192_left := by decide +kernel

private def box30328_25_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram188_right 0 0 5 7 (-147067109458813) true).map Grid.toRows)
private def box30328_25_gram192_right : Option (Grid 12) := box30328_25_gram192_rightRows.map Grid.ofRows
private theorem box30328_25_gram192_right_eq : splitChild? row30328Orientation.signs box30328_25_gram188_right 0 0 5 7 (-147067109458813) true = box30328_25_gram192_right := by decide +kernel

private def box30328_25_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram192_left.bind (run row30328Orientation.signs 14 0xb0a7b075a075b052a051a1b0b2a0a0b7b0a7b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_25_gram193_run0 : Option (Grid 12) := box30328_25_gram193_run0Rows.map Grid.ofRows
private theorem box30328_25_gram193_run0_eq : (box30328_25_gram192_left.bind (run row30328Orientation.signs 14 0xb0a7b075a075b052a051a1b0b2a0a0b7b0a7b052a051a1b5b2a5ba75)) = box30328_25_gram193_run0 := by decide +kernel

private theorem box30328_25_gram193_run : box30328_25_gram192_left.bind (run row30328Orientation.signs 14 0xb0a7b075a075b052a051a1b0b2a0a0b7b0a7b052a051a1b5b2a5ba75) = box30328_25_gram193_run0 :=
  box30328_25_gram193_run0_eq

def box30328_25_gram193 : Tree 12 := .close 14 0xb0a7b075a075b052a051a1b0b2a0a0b7b0a7b052a051a1b5b2a5ba75
private theorem box30328_25_gram193_checked : box30328_25_gram193.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram192_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram193_run (by decide +kernel)

private def box30328_25_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram192_right.bind (run row30328Orientation.signs 12 0x70a5a075a051a1b7a0b7a072b052712072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_25_gram194_run0 : Option (Grid 12) := box30328_25_gram194_run0Rows.map Grid.ofRows
private theorem box30328_25_gram194_run0_eq : (box30328_25_gram192_right.bind (run row30328Orientation.signs 12 0x70a5a075a051a1b7a0b7a072b052712072b5b2a571a5ba75)) = box30328_25_gram194_run0 := by decide +kernel

private theorem box30328_25_gram194_run : box30328_25_gram192_right.bind (run row30328Orientation.signs 12 0x70a5a075a051a1b7a0b7a072b052712072b5b2a571a5ba75) = box30328_25_gram194_run0 :=
  box30328_25_gram194_run0_eq

def box30328_25_gram194 : Tree 12 := .close 12 0x70a5a075a051a1b7a0b7a072b052712072b5b2a571a5ba75
private theorem box30328_25_gram194_checked : box30328_25_gram194.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram192_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram194_run (by decide +kernel)

def box30328_25_gram192 : Tree 12 := .split 0 0x0 5 7 (-147067109458813) box30328_25_gram193 box30328_25_gram194
private theorem box30328_25_gram192_checked : box30328_25_gram192.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram188_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram192_run box30328_25_gram192_left_eq box30328_25_gram192_right_eq box30328_25_gram193_checked box30328_25_gram194_checked

def box30328_25_gram188 : Tree 12 := .split 2 0x60522150 0 7 (49816930048273) box30328_25_gram189 box30328_25_gram192
private theorem box30328_25_gram188_checked : box30328_25_gram188.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram182_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram188_run box30328_25_gram188_left_eq box30328_25_gram188_right_eq box30328_25_gram189_checked box30328_25_gram192_checked

def box30328_25_gram182 : Tree 12 := .split 5 0x65a772b5a1b5b2a5ba75 0 5 (140544712837054) box30328_25_gram183 box30328_25_gram188
theorem box30328_25_gram182_checked : box30328_25_gram182.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram166_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram182_run box30328_25_gram182_left_eq box30328_25_gram182_right_eq box30328_25_gram183_checked box30328_25_gram188_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
