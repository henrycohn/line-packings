module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.Bounds

/-! # Gram checks for row 19941 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_31_gram196_run : box19941_31_gram2_right.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram2_right :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram2_right

private def box19941_31_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram2_right 0 0 4 11 (164880669269076) false).map Grid.toRows)
private def box19941_31_gram196_left : Option (Grid 12) := box19941_31_gram196_leftRows.map Grid.ofRows
private theorem box19941_31_gram196_left_eq : splitChild? row19941Orientation.signs box19941_31_gram2_right 0 0 4 11 (164880669269076) false = box19941_31_gram196_left := by decide +kernel

private def box19941_31_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram2_right 0 0 4 11 (164880669269076) true).map Grid.toRows)
private def box19941_31_gram196_right : Option (Grid 12) := box19941_31_gram196_rightRows.map Grid.ofRows
private theorem box19941_31_gram196_right_eq : splitChild? row19941Orientation.signs box19941_31_gram2_right 0 0 4 11 (164880669269076) true = box19941_31_gram196_right := by decide +kernel

private theorem box19941_31_gram197_run : box19941_31_gram196_left.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram196_left :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram196_left

private def box19941_31_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram196_left 0 0 1 11 (75244292508352) false).map Grid.toRows)
private def box19941_31_gram197_left : Option (Grid 12) := box19941_31_gram197_leftRows.map Grid.ofRows
private theorem box19941_31_gram197_left_eq : splitChild? row19941Orientation.signs box19941_31_gram196_left 0 0 1 11 (75244292508352) false = box19941_31_gram197_left := by decide +kernel

private def box19941_31_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram196_left 0 0 1 11 (75244292508352) true).map Grid.toRows)
private def box19941_31_gram197_right : Option (Grid 12) := box19941_31_gram197_rightRows.map Grid.ofRows
private theorem box19941_31_gram197_right_eq : splitChild? row19941Orientation.signs box19941_31_gram196_left 0 0 1 11 (75244292508352) true = box19941_31_gram197_right := by decide +kernel

private theorem box19941_31_gram198_run : box19941_31_gram197_left.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram197_left :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram197_left

private def box19941_31_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram197_left 0 0 3 11 (-164880669269077) false).map Grid.toRows)
private def box19941_31_gram198_left : Option (Grid 12) := box19941_31_gram198_leftRows.map Grid.ofRows
private theorem box19941_31_gram198_left_eq : splitChild? row19941Orientation.signs box19941_31_gram197_left 0 0 3 11 (-164880669269077) false = box19941_31_gram198_left := by decide +kernel

private def box19941_31_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram197_left 0 0 3 11 (-164880669269077) true).map Grid.toRows)
private def box19941_31_gram198_right : Option (Grid 12) := box19941_31_gram198_rightRows.map Grid.ofRows
private theorem box19941_31_gram198_right_eq : splitChild? row19941Orientation.signs box19941_31_gram197_left 0 0 3 11 (-164880669269077) true = box19941_31_gram198_right := by decide +kernel

private def box19941_31_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram198_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_31_gram199_run0 : Option (Grid 12) := box19941_31_gram199_run0Rows.map Grid.ofRows
private theorem box19941_31_gram199_run0_eq : (box19941_31_gram198_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_31_gram199_run0 := by decide +kernel

private theorem box19941_31_gram199_run : box19941_31_gram198_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_31_gram199_run0 :=
  box19941_31_gram199_run0_eq

def box19941_31_gram199 : Tree 12 := .close 1 0xb031
private theorem box19941_31_gram199_checked : box19941_31_gram199.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram198_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram199_run (by decide +kernel)

private theorem box19941_31_gram200_run : box19941_31_gram198_right.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram198_right :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram198_right

private def box19941_31_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram198_right 0 0 1 11 (52835198318171) false).map Grid.toRows)
private def box19941_31_gram200_left : Option (Grid 12) := box19941_31_gram200_leftRows.map Grid.ofRows
private theorem box19941_31_gram200_left_eq : splitChild? row19941Orientation.signs box19941_31_gram198_right 0 0 1 11 (52835198318171) false = box19941_31_gram200_left := by decide +kernel

private def box19941_31_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram198_right 0 0 1 11 (52835198318171) true).map Grid.toRows)
private def box19941_31_gram200_right : Option (Grid 12) := box19941_31_gram200_rightRows.map Grid.ofRows
private theorem box19941_31_gram200_right_eq : splitChild? row19941Orientation.signs box19941_31_gram198_right 0 0 1 11 (52835198318171) true = box19941_31_gram200_right := by decide +kernel

private def box19941_31_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram200_left.bind (run row19941Orientation.signs 4 0x74baa1b454b1b731))).map Grid.toRows)
private def box19941_31_gram201_run0 : Option (Grid 12) := box19941_31_gram201_run0Rows.map Grid.ofRows
private theorem box19941_31_gram201_run0_eq : (box19941_31_gram200_left.bind (run row19941Orientation.signs 4 0x74baa1b454b1b731)) = box19941_31_gram201_run0 := by decide +kernel

private theorem box19941_31_gram201_run : box19941_31_gram200_left.bind (run row19941Orientation.signs 4 0x74baa1b454b1b731) = box19941_31_gram201_run0 :=
  box19941_31_gram201_run0_eq

private def box19941_31_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram201_run0 0 0 3 11 (-142471575078896) false).map Grid.toRows)
private def box19941_31_gram201_left : Option (Grid 12) := box19941_31_gram201_leftRows.map Grid.ofRows
private theorem box19941_31_gram201_left_eq : splitChild? row19941Orientation.signs box19941_31_gram201_run0 0 0 3 11 (-142471575078896) false = box19941_31_gram201_left := by decide +kernel

private def box19941_31_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram201_run0 0 0 3 11 (-142471575078896) true).map Grid.toRows)
private def box19941_31_gram201_right : Option (Grid 12) := box19941_31_gram201_rightRows.map Grid.ofRows
private theorem box19941_31_gram201_right_eq : splitChild? row19941Orientation.signs box19941_31_gram201_run0 0 0 3 11 (-142471575078896) true = box19941_31_gram201_right := by decide +kernel

private def box19941_31_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram201_left.bind (run row19941Orientation.signs 6 0x72517541723174ba71bab731))).map Grid.toRows)
private def box19941_31_gram202_run0 : Option (Grid 12) := box19941_31_gram202_run0Rows.map Grid.ofRows
private theorem box19941_31_gram202_run0_eq : (box19941_31_gram201_left.bind (run row19941Orientation.signs 6 0x72517541723174ba71bab731)) = box19941_31_gram202_run0 := by decide +kernel

private theorem box19941_31_gram202_run : box19941_31_gram201_left.bind (run row19941Orientation.signs 6 0x72517541723174ba71bab731) = box19941_31_gram202_run0 :=
  box19941_31_gram202_run0_eq

def box19941_31_gram202 : Tree 12 := .close 6 0x72517541723174ba71bab731
private theorem box19941_31_gram202_checked : box19941_31_gram202.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram201_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram202_run (by decide +kernel)

private theorem box19941_31_gram203_run : box19941_31_gram201_right.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram201_right :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram201_right

private def box19941_31_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram201_right 0 0 4 11 (142471575078895) false).map Grid.toRows)
private def box19941_31_gram203_left : Option (Grid 12) := box19941_31_gram203_leftRows.map Grid.ofRows
private theorem box19941_31_gram203_left_eq : splitChild? row19941Orientation.signs box19941_31_gram201_right 0 0 4 11 (142471575078895) false = box19941_31_gram203_left := by decide +kernel

private def box19941_31_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram201_right 0 0 4 11 (142471575078895) true).map Grid.toRows)
private def box19941_31_gram203_right : Option (Grid 12) := box19941_31_gram203_rightRows.map Grid.ofRows
private theorem box19941_31_gram203_right_eq : splitChild? row19941Orientation.signs box19941_31_gram201_right 0 0 4 11 (142471575078895) true = box19941_31_gram203_right := by decide +kernel

private def box19941_31_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram203_left.bind (run row19941Orientation.signs 3 0xb1a7a1b4b741))).map Grid.toRows)
private def box19941_31_gram204_run0 : Option (Grid 12) := box19941_31_gram204_run0Rows.map Grid.ofRows
private theorem box19941_31_gram204_run0_eq : (box19941_31_gram203_left.bind (run row19941Orientation.signs 3 0xb1a7a1b4b741)) = box19941_31_gram204_run0 := by decide +kernel

private theorem box19941_31_gram204_run : box19941_31_gram203_left.bind (run row19941Orientation.signs 3 0xb1a7a1b4b741) = box19941_31_gram204_run0 :=
  box19941_31_gram204_run0_eq

def box19941_31_gram204 : Tree 12 := .close 3 0xb1a7a1b4b741
private theorem box19941_31_gram204_checked : box19941_31_gram204.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram203_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram204_run (by decide +kernel)

private def box19941_31_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram203_right.bind (run row19941Orientation.signs 4 0xb7a1b74174baa1b4))).map Grid.toRows)
private def box19941_31_gram205_run0 : Option (Grid 12) := box19941_31_gram205_run0Rows.map Grid.ofRows
private theorem box19941_31_gram205_run0_eq : (box19941_31_gram203_right.bind (run row19941Orientation.signs 4 0xb7a1b74174baa1b4)) = box19941_31_gram205_run0 := by decide +kernel

private theorem box19941_31_gram205_run : box19941_31_gram203_right.bind (run row19941Orientation.signs 4 0xb7a1b74174baa1b4) = box19941_31_gram205_run0 :=
  box19941_31_gram205_run0_eq

def box19941_31_gram205 : Tree 12 := .close 4 0xb7a1b74174baa1b4
private theorem box19941_31_gram205_checked : box19941_31_gram205.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram203_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram205_run (by decide +kernel)

def box19941_31_gram203 : Tree 12 := .split 0 0x0 4 11 (142471575078895) box19941_31_gram204 box19941_31_gram205
private theorem box19941_31_gram203_checked : box19941_31_gram203.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram201_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram203_run box19941_31_gram203_left_eq box19941_31_gram203_right_eq box19941_31_gram204_checked box19941_31_gram205_checked

def box19941_31_gram201 : Tree 12 := .split 4 0x74baa1b454b1b731 3 11 (-142471575078896) box19941_31_gram202 box19941_31_gram203
private theorem box19941_31_gram201_checked : box19941_31_gram201.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram200_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram201_run box19941_31_gram201_left_eq box19941_31_gram201_right_eq box19941_31_gram202_checked box19941_31_gram203_checked

private def box19941_31_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram200_right.bind (run row19941Orientation.signs 8 0x74b1b7a1b471b74174ba71baa1b4b731))).map Grid.toRows)
private def box19941_31_gram206_run0 : Option (Grid 12) := box19941_31_gram206_run0Rows.map Grid.ofRows
private theorem box19941_31_gram206_run0_eq : (box19941_31_gram200_right.bind (run row19941Orientation.signs 8 0x74b1b7a1b471b74174ba71baa1b4b731)) = box19941_31_gram206_run0 := by decide +kernel

private theorem box19941_31_gram206_run : box19941_31_gram200_right.bind (run row19941Orientation.signs 8 0x74b1b7a1b471b74174ba71baa1b4b731) = box19941_31_gram206_run0 :=
  box19941_31_gram206_run0_eq

def box19941_31_gram206 : Tree 12 := .close 8 0x74b1b7a1b471b74174ba71baa1b4b731
private theorem box19941_31_gram206_checked : box19941_31_gram206.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram200_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram206_run (by decide +kernel)

def box19941_31_gram200 : Tree 12 := .split 0 0x0 1 11 (52835198318171) box19941_31_gram201 box19941_31_gram206
private theorem box19941_31_gram200_checked : box19941_31_gram200.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram198_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram200_run box19941_31_gram200_left_eq box19941_31_gram200_right_eq box19941_31_gram201_checked box19941_31_gram206_checked

def box19941_31_gram198 : Tree 12 := .split 0 0x0 3 11 (-164880669269077) box19941_31_gram199 box19941_31_gram200
private theorem box19941_31_gram198_checked : box19941_31_gram198.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram197_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram198_run box19941_31_gram198_left_eq box19941_31_gram198_right_eq box19941_31_gram199_checked box19941_31_gram200_checked

private def box19941_31_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram197_right.bind (run row19941Orientation.signs 8 0x874084b9b974708174ba81b3b351b731))).map Grid.toRows)
private def box19941_31_gram207_run0 : Option (Grid 12) := box19941_31_gram207_run0Rows.map Grid.ofRows
private theorem box19941_31_gram207_run0_eq : (box19941_31_gram197_right.bind (run row19941Orientation.signs 8 0x874084b9b974708174ba81b3b351b731)) = box19941_31_gram207_run0 := by decide +kernel

private theorem box19941_31_gram207_run : box19941_31_gram197_right.bind (run row19941Orientation.signs 8 0x874084b9b974708174ba81b3b351b731) = box19941_31_gram207_run0 :=
  box19941_31_gram207_run0_eq

private def box19941_31_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram207_run0 0 0 3 11 (-155927842488219) false).map Grid.toRows)
private def box19941_31_gram207_left : Option (Grid 12) := box19941_31_gram207_leftRows.map Grid.ofRows
private theorem box19941_31_gram207_left_eq : splitChild? row19941Orientation.signs box19941_31_gram207_run0 0 0 3 11 (-155927842488219) false = box19941_31_gram207_left := by decide +kernel

private def box19941_31_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram207_run0 0 0 3 11 (-155927842488219) true).map Grid.toRows)
private def box19941_31_gram207_right : Option (Grid 12) := box19941_31_gram207_rightRows.map Grid.ofRows
private theorem box19941_31_gram207_right_eq : splitChild? row19941Orientation.signs box19941_31_gram207_run0 0 0 3 11 (-155927842488219) true = box19941_31_gram207_right := by decide +kernel

private def box19941_31_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram207_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_31_gram208_run0 : Option (Grid 12) := box19941_31_gram208_run0Rows.map Grid.ofRows
private theorem box19941_31_gram208_run0_eq : (box19941_31_gram207_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_31_gram208_run0 := by decide +kernel

private theorem box19941_31_gram208_run : box19941_31_gram207_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_31_gram208_run0 :=
  box19941_31_gram208_run0_eq

def box19941_31_gram208 : Tree 12 := .close 1 0xb031
private theorem box19941_31_gram208_checked : box19941_31_gram208.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram207_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram208_run (by decide +kernel)

private def box19941_31_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram207_right.bind (run row19941Orientation.signs 14 0xb031b194917497b4b731b194917497b4b78387418471817487b381b3))).map Grid.toRows)
private def box19941_31_gram209_run0 : Option (Grid 12) := box19941_31_gram209_run0Rows.map Grid.ofRows
private theorem box19941_31_gram209_run0_eq : (box19941_31_gram207_right.bind (run row19941Orientation.signs 14 0xb031b194917497b4b731b194917497b4b78387418471817487b381b3)) = box19941_31_gram209_run0 := by decide +kernel

private theorem box19941_31_gram209_run : box19941_31_gram207_right.bind (run row19941Orientation.signs 14 0xb031b194917497b4b731b194917497b4b78387418471817487b381b3) = box19941_31_gram209_run0 :=
  box19941_31_gram209_run0_eq

def box19941_31_gram209 : Tree 12 := .close 14 0xb031b194917497b4b731b194917497b4b78387418471817487b381b3
private theorem box19941_31_gram209_checked : box19941_31_gram209.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram207_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram209_run (by decide +kernel)

def box19941_31_gram207 : Tree 12 := .split 8 0x874084b9b974708174ba81b3b351b731 3 11 (-155927842488219) box19941_31_gram208 box19941_31_gram209
private theorem box19941_31_gram207_checked : box19941_31_gram207.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram197_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram207_run box19941_31_gram207_left_eq box19941_31_gram207_right_eq box19941_31_gram208_checked box19941_31_gram209_checked

def box19941_31_gram197 : Tree 12 := .split 0 0x0 1 11 (75244292508352) box19941_31_gram198 box19941_31_gram207
private theorem box19941_31_gram197_checked : box19941_31_gram197.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram196_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram197_run box19941_31_gram197_left_eq box19941_31_gram197_right_eq box19941_31_gram198_checked box19941_31_gram207_checked

private def box19941_31_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram196_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_31_gram210_run0 : Option (Grid 12) := box19941_31_gram210_run0Rows.map Grid.ofRows
private theorem box19941_31_gram210_run0_eq : (box19941_31_gram196_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_31_gram210_run0 := by decide +kernel

private theorem box19941_31_gram210_run : box19941_31_gram196_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_31_gram210_run0 :=
  box19941_31_gram210_run0_eq

def box19941_31_gram210 : Tree 12 := .close 1 0xb084
private theorem box19941_31_gram210_checked : box19941_31_gram210.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram196_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram210_run (by decide +kernel)

def box19941_31_gram196 : Tree 12 := .split 0 0x0 4 11 (164880669269076) box19941_31_gram197 box19941_31_gram210
theorem box19941_31_gram196_checked : box19941_31_gram196.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram2_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram196_run box19941_31_gram196_left_eq box19941_31_gram196_right_eq box19941_31_gram197_checked box19941_31_gram210_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
