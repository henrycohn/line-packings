module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

/-! # Gram checks for row 30328 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_26_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram178_right.bind (run row30328Orientation.signs 4 0x72b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_26_gram198_run0 : Option (Grid 12) := box30328_26_gram198_run0Rows.map Grid.ofRows
private theorem box30328_26_gram198_run0_eq : (box30328_26_gram178_right.bind (run row30328Orientation.signs 4 0x72b5a1b5b2a5ba75)) = box30328_26_gram198_run0 := by decide +kernel

private theorem box30328_26_gram198_run : box30328_26_gram178_right.bind (run row30328Orientation.signs 4 0x72b5a1b5b2a5ba75) = box30328_26_gram198_run0 :=
  box30328_26_gram198_run0_eq

private def box30328_26_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram198_run0 0 0 0 5 (140865401964689) false).map Grid.toRows)
private def box30328_26_gram198_left : Option (Grid 12) := box30328_26_gram198_leftRows.map Grid.ofRows
private theorem box30328_26_gram198_left_eq : splitChild? row30328Orientation.signs box30328_26_gram198_run0 0 0 0 5 (140865401964689) false = box30328_26_gram198_left := by decide +kernel

private def box30328_26_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram198_run0 0 0 0 5 (140865401964689) true).map Grid.toRows)
private def box30328_26_gram198_right : Option (Grid 12) := box30328_26_gram198_rightRows.map Grid.ofRows
private theorem box30328_26_gram198_right_eq : splitChild? row30328Orientation.signs box30328_26_gram198_run0 0 0 0 5 (140865401964689) true = box30328_26_gram198_right := by decide +kernel

private def box30328_26_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram198_left.bind (run row30328Orientation.signs 5 0x72a0a0b5b052a0512150))).map Grid.toRows)
private def box30328_26_gram199_run0 : Option (Grid 12) := box30328_26_gram199_run0Rows.map Grid.ofRows
private theorem box30328_26_gram199_run0_eq : (box30328_26_gram198_left.bind (run row30328Orientation.signs 5 0x72a0a0b5b052a0512150)) = box30328_26_gram199_run0 := by decide +kernel

private theorem box30328_26_gram199_run : box30328_26_gram198_left.bind (run row30328Orientation.signs 5 0x72a0a0b5b052a0512150) = box30328_26_gram199_run0 :=
  box30328_26_gram199_run0_eq

private def box30328_26_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram199_run0 0 0 0 7 (50318914074800) false).map Grid.toRows)
private def box30328_26_gram199_left : Option (Grid 12) := box30328_26_gram199_leftRows.map Grid.ofRows
private theorem box30328_26_gram199_left_eq : splitChild? row30328Orientation.signs box30328_26_gram199_run0 0 0 0 7 (50318914074800) false = box30328_26_gram199_left := by decide +kernel

private def box30328_26_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram199_run0 0 0 0 7 (50318914074800) true).map Grid.toRows)
private def box30328_26_gram199_right : Option (Grid 12) := box30328_26_gram199_rightRows.map Grid.ofRows
private theorem box30328_26_gram199_right_eq : splitChild? row30328Orientation.signs box30328_26_gram199_run0 0 0 0 7 (50318914074800) true = box30328_26_gram199_right := by decide +kernel

private def box30328_26_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram199_left.bind (run row30328Orientation.signs 7 0x70a5a075a051a120a0b7b0a7a072))).map Grid.toRows)
private def box30328_26_gram200_run0 : Option (Grid 12) := box30328_26_gram200_run0Rows.map Grid.ofRows
private theorem box30328_26_gram200_run0_eq : (box30328_26_gram199_left.bind (run row30328Orientation.signs 7 0x70a5a075a051a120a0b7b0a7a072)) = box30328_26_gram200_run0 := by decide +kernel

private theorem box30328_26_gram200_run : box30328_26_gram199_left.bind (run row30328Orientation.signs 7 0x70a5a075a051a120a0b7b0a7a072) = box30328_26_gram200_run0 :=
  box30328_26_gram200_run0_eq

def box30328_26_gram200 : Tree 12 := .close 7 0x70a5a075a051a120a0b7b0a7a072
private theorem box30328_26_gram200_checked : box30328_26_gram200.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram199_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram200_run (by decide +kernel)

private theorem box30328_26_gram201_run : box30328_26_gram199_right.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram199_right :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram199_right

private def box30328_26_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram199_right 0 0 5 7 (-147645824329605) false).map Grid.toRows)
private def box30328_26_gram201_left : Option (Grid 12) := box30328_26_gram201_leftRows.map Grid.ofRows
private theorem box30328_26_gram201_left_eq : splitChild? row30328Orientation.signs box30328_26_gram199_right 0 0 5 7 (-147645824329605) false = box30328_26_gram201_left := by decide +kernel

private def box30328_26_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram199_right 0 0 5 7 (-147645824329605) true).map Grid.toRows)
private def box30328_26_gram201_right : Option (Grid 12) := box30328_26_gram201_rightRows.map Grid.ofRows
private theorem box30328_26_gram201_right_eq : splitChild? row30328Orientation.signs box30328_26_gram199_right 0 0 5 7 (-147645824329605) true = box30328_26_gram201_right := by decide +kernel

private def box30328_26_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram201_left.bind (run row30328Orientation.signs 11 0xa075a0727251a0517150712072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_26_gram202_run0 : Option (Grid 12) := box30328_26_gram202_run0Rows.map Grid.ofRows
private theorem box30328_26_gram202_run0_eq : (box30328_26_gram201_left.bind (run row30328Orientation.signs 11 0xa075a0727251a0517150712072b5a1b5b2a571a5ba75)) = box30328_26_gram202_run0 := by decide +kernel

private theorem box30328_26_gram202_run : box30328_26_gram201_left.bind (run row30328Orientation.signs 11 0xa075a0727251a0517150712072b5a1b5b2a571a5ba75) = box30328_26_gram202_run0 :=
  box30328_26_gram202_run0_eq

def box30328_26_gram202 : Tree 12 := .close 11 0xa075a0727251a0517150712072b5a1b5b2a571a5ba75
private theorem box30328_26_gram202_checked : box30328_26_gram202.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram201_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram202_run (by decide +kernel)

private def box30328_26_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram201_right.bind (run row30328Orientation.signs 7 0x70517150712072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_26_gram203_run0 : Option (Grid 12) := box30328_26_gram203_run0Rows.map Grid.ofRows
private theorem box30328_26_gram203_run0_eq : (box30328_26_gram201_right.bind (run row30328Orientation.signs 7 0x70517150712072b5b2a571a5ba75)) = box30328_26_gram203_run0 := by decide +kernel

private theorem box30328_26_gram203_run : box30328_26_gram201_right.bind (run row30328Orientation.signs 7 0x70517150712072b5b2a571a5ba75) = box30328_26_gram203_run0 :=
  box30328_26_gram203_run0_eq

def box30328_26_gram203 : Tree 12 := .close 7 0x70517150712072b5b2a571a5ba75
private theorem box30328_26_gram203_checked : box30328_26_gram203.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram201_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram203_run (by decide +kernel)

def box30328_26_gram201 : Tree 12 := .split 0 0x0 5 7 (-147645824329605) box30328_26_gram202 box30328_26_gram203
private theorem box30328_26_gram201_checked : box30328_26_gram201.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram199_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram201_run box30328_26_gram201_left_eq box30328_26_gram201_right_eq box30328_26_gram202_checked box30328_26_gram203_checked

def box30328_26_gram199 : Tree 12 := .split 5 0x72a0a0b5b052a0512150 0 7 (50318914074800) box30328_26_gram200 box30328_26_gram201
private theorem box30328_26_gram199_checked : box30328_26_gram199.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram198_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram199_run box30328_26_gram199_left_eq box30328_26_gram199_right_eq box30328_26_gram200_checked box30328_26_gram201_checked

private def box30328_26_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram198_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_26_gram204_run0 : Option (Grid 12) := box30328_26_gram204_run0Rows.map Grid.ofRows
private theorem box30328_26_gram204_run0_eq : (box30328_26_gram198_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_26_gram204_run0 := by decide +kernel

private theorem box30328_26_gram204_run : box30328_26_gram198_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_26_gram204_run0 :=
  box30328_26_gram204_run0_eq

private def box30328_26_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram204_run0 0 0 0 7 (50318914074800) false).map Grid.toRows)
private def box30328_26_gram204_left : Option (Grid 12) := box30328_26_gram204_leftRows.map Grid.ofRows
private theorem box30328_26_gram204_left_eq : splitChild? row30328Orientation.signs box30328_26_gram204_run0 0 0 0 7 (50318914074800) false = box30328_26_gram204_left := by decide +kernel

private def box30328_26_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram204_run0 0 0 0 7 (50318914074800) true).map Grid.toRows)
private def box30328_26_gram204_right : Option (Grid 12) := box30328_26_gram204_rightRows.map Grid.ofRows
private theorem box30328_26_gram204_right_eq : splitChild? row30328Orientation.signs box30328_26_gram204_run0 0 0 0 7 (50318914074800) true = box30328_26_gram204_right := by decide +kernel

private def box30328_26_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram204_left.bind (run row30328Orientation.signs 1 0x7120))).map Grid.toRows)
private def box30328_26_gram205_run0 : Option (Grid 12) := box30328_26_gram205_run0Rows.map Grid.ofRows
private theorem box30328_26_gram205_run0_eq : (box30328_26_gram204_left.bind (run row30328Orientation.signs 1 0x7120)) = box30328_26_gram205_run0 := by decide +kernel

private theorem box30328_26_gram205_run : box30328_26_gram204_left.bind (run row30328Orientation.signs 1 0x7120) = box30328_26_gram205_run0 :=
  box30328_26_gram205_run0_eq

private def box30328_26_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram205_run0 0 0 5 7 (-147645824329605) false).map Grid.toRows)
private def box30328_26_gram205_left : Option (Grid 12) := box30328_26_gram205_leftRows.map Grid.ofRows
private theorem box30328_26_gram205_left_eq : splitChild? row30328Orientation.signs box30328_26_gram205_run0 0 0 5 7 (-147645824329605) false = box30328_26_gram205_left := by decide +kernel

private def box30328_26_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram205_run0 0 0 5 7 (-147645824329605) true).map Grid.toRows)
private def box30328_26_gram205_right : Option (Grid 12) := box30328_26_gram205_rightRows.map Grid.ofRows
private theorem box30328_26_gram205_right_eq : splitChild? row30328Orientation.signs box30328_26_gram205_run0 0 0 5 7 (-147645824329605) true = box30328_26_gram205_right := by decide +kernel

private def box30328_26_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram205_left.bind (run row30328Orientation.signs 13 0xa072a271a0512170725071507120721072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_26_gram206_run0 : Option (Grid 12) := box30328_26_gram206_run0Rows.map Grid.ofRows
private theorem box30328_26_gram206_run0_eq : (box30328_26_gram205_left.bind (run row30328Orientation.signs 13 0xa072a271a0512170725071507120721072b5a1b5b2a571a5ba75)) = box30328_26_gram206_run0 := by decide +kernel

private theorem box30328_26_gram206_run : box30328_26_gram205_left.bind (run row30328Orientation.signs 13 0xa072a271a0512170725071507120721072b5a1b5b2a571a5ba75) = box30328_26_gram206_run0 :=
  box30328_26_gram206_run0_eq

def box30328_26_gram206 : Tree 12 := .close 13 0xa072a271a0512170725071507120721072b5a1b5b2a571a5ba75
private theorem box30328_26_gram206_checked : box30328_26_gram206.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram205_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram206_run (by decide +kernel)

private def box30328_26_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram205_right.bind (run row30328Orientation.signs 7 0x51707150712072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_26_gram207_run0 : Option (Grid 12) := box30328_26_gram207_run0Rows.map Grid.ofRows
private theorem box30328_26_gram207_run0_eq : (box30328_26_gram205_right.bind (run row30328Orientation.signs 7 0x51707150712072b5b2a571a5ba75)) = box30328_26_gram207_run0 := by decide +kernel

private theorem box30328_26_gram207_run : box30328_26_gram205_right.bind (run row30328Orientation.signs 7 0x51707150712072b5b2a571a5ba75) = box30328_26_gram207_run0 :=
  box30328_26_gram207_run0_eq

def box30328_26_gram207 : Tree 12 := .close 7 0x51707150712072b5b2a571a5ba75
private theorem box30328_26_gram207_checked : box30328_26_gram207.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram205_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram207_run (by decide +kernel)

def box30328_26_gram205 : Tree 12 := .split 1 0x7120 5 7 (-147645824329605) box30328_26_gram206 box30328_26_gram207
private theorem box30328_26_gram205_checked : box30328_26_gram205.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram204_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram205_run box30328_26_gram205_left_eq box30328_26_gram205_right_eq box30328_26_gram206_checked box30328_26_gram207_checked

private theorem box30328_26_gram208_run : box30328_26_gram204_right.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram204_right :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram204_right

private def box30328_26_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram204_right 0 0 5 7 (-147645824329605) false).map Grid.toRows)
private def box30328_26_gram208_left : Option (Grid 12) := box30328_26_gram208_leftRows.map Grid.ofRows
private theorem box30328_26_gram208_left_eq : splitChild? row30328Orientation.signs box30328_26_gram204_right 0 0 5 7 (-147645824329605) false = box30328_26_gram208_left := by decide +kernel

private def box30328_26_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram204_right 0 0 5 7 (-147645824329605) true).map Grid.toRows)
private def box30328_26_gram208_right : Option (Grid 12) := box30328_26_gram208_rightRows.map Grid.ofRows
private theorem box30328_26_gram208_right_eq : splitChild? row30328Orientation.signs box30328_26_gram204_right 0 0 5 7 (-147645824329605) true = box30328_26_gram208_right := by decide +kernel

private def box30328_26_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram208_left.bind (run row30328Orientation.signs 14 0xb0a7b075a075b052a051a1b0b2a0a0b7b0a7b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_26_gram209_run0 : Option (Grid 12) := box30328_26_gram209_run0Rows.map Grid.ofRows
private theorem box30328_26_gram209_run0_eq : (box30328_26_gram208_left.bind (run row30328Orientation.signs 14 0xb0a7b075a075b052a051a1b0b2a0a0b7b0a7b052a051a1b5b2a5ba75)) = box30328_26_gram209_run0 := by decide +kernel

private theorem box30328_26_gram209_run : box30328_26_gram208_left.bind (run row30328Orientation.signs 14 0xb0a7b075a075b052a051a1b0b2a0a0b7b0a7b052a051a1b5b2a5ba75) = box30328_26_gram209_run0 :=
  box30328_26_gram209_run0_eq

def box30328_26_gram209 : Tree 12 := .close 14 0xb0a7b075a075b052a051a1b0b2a0a0b7b0a7b052a051a1b5b2a5ba75
private theorem box30328_26_gram209_checked : box30328_26_gram209.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram208_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram209_run (by decide +kernel)

private def box30328_26_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram208_right.bind (run row30328Orientation.signs 10 0x70a5a075a051a120a0b7b0a7b052a051b2a5ba75))).map Grid.toRows)
private def box30328_26_gram210_run0 : Option (Grid 12) := box30328_26_gram210_run0Rows.map Grid.ofRows
private theorem box30328_26_gram210_run0_eq : (box30328_26_gram208_right.bind (run row30328Orientation.signs 10 0x70a5a075a051a120a0b7b0a7b052a051b2a5ba75)) = box30328_26_gram210_run0 := by decide +kernel

private theorem box30328_26_gram210_run : box30328_26_gram208_right.bind (run row30328Orientation.signs 10 0x70a5a075a051a120a0b7b0a7b052a051b2a5ba75) = box30328_26_gram210_run0 :=
  box30328_26_gram210_run0_eq

def box30328_26_gram210 : Tree 12 := .close 10 0x70a5a075a051a120a0b7b0a7b052a051b2a5ba75
private theorem box30328_26_gram210_checked : box30328_26_gram210.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram208_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram210_run (by decide +kernel)

def box30328_26_gram208 : Tree 12 := .split 0 0x0 5 7 (-147645824329605) box30328_26_gram209 box30328_26_gram210
private theorem box30328_26_gram208_checked : box30328_26_gram208.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram204_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram208_run box30328_26_gram208_left_eq box30328_26_gram208_right_eq box30328_26_gram209_checked box30328_26_gram210_checked

def box30328_26_gram204 : Tree 12 := .split 1 0x2150 0 7 (50318914074800) box30328_26_gram205 box30328_26_gram208
private theorem box30328_26_gram204_checked : box30328_26_gram204.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram198_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram204_run box30328_26_gram204_left_eq box30328_26_gram204_right_eq box30328_26_gram205_checked box30328_26_gram208_checked

def box30328_26_gram198 : Tree 12 := .split 4 0x72b5a1b5b2a5ba75 0 5 (140865401964689) box30328_26_gram199 box30328_26_gram204
theorem box30328_26_gram198_checked : box30328_26_gram198.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram178_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram198_run box30328_26_gram198_left_eq box30328_26_gram198_right_eq box30328_26_gram199_checked box30328_26_gram204_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
