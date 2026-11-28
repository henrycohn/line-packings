module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.Bounds

/-! # Gram checks for row 19941 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_30_gram198_run : box19941_30_gram2_right.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram2_right :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram2_right

private def box19941_30_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram2_right 0 0 1 11 (74785813889194) false).map Grid.toRows)
private def box19941_30_gram198_left : Option (Grid 12) := box19941_30_gram198_leftRows.map Grid.ofRows
private theorem box19941_30_gram198_left_eq : splitChild? row19941Orientation.signs box19941_30_gram2_right 0 0 1 11 (74785813889194) false = box19941_30_gram198_left := by decide +kernel

private def box19941_30_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram2_right 0 0 1 11 (74785813889194) true).map Grid.toRows)
private def box19941_30_gram198_right : Option (Grid 12) := box19941_30_gram198_rightRows.map Grid.ofRows
private theorem box19941_30_gram198_right_eq : splitChild? row19941Orientation.signs box19941_30_gram2_right 0 0 1 11 (74785813889194) true = box19941_30_gram198_right := by decide +kernel

private def box19941_30_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram198_left.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_30_gram199_run0 : Option (Grid 12) := box19941_30_gram199_run0Rows.map Grid.ofRows
private theorem box19941_30_gram199_run0_eq : (box19941_30_gram198_left.bind (run row19941Orientation.signs 1 0xb731)) = box19941_30_gram199_run0 := by decide +kernel

private theorem box19941_30_gram199_run : box19941_30_gram198_left.bind (run row19941Orientation.signs 1 0xb731) = box19941_30_gram199_run0 :=
  box19941_30_gram199_run0_eq

private def box19941_30_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram199_run0 0 0 3 11 (-164604697760380) false).map Grid.toRows)
private def box19941_30_gram199_left : Option (Grid 12) := box19941_30_gram199_leftRows.map Grid.ofRows
private theorem box19941_30_gram199_left_eq : splitChild? row19941Orientation.signs box19941_30_gram199_run0 0 0 3 11 (-164604697760380) false = box19941_30_gram199_left := by decide +kernel

private def box19941_30_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram199_run0 0 0 3 11 (-164604697760380) true).map Grid.toRows)
private def box19941_30_gram199_right : Option (Grid 12) := box19941_30_gram199_rightRows.map Grid.ofRows
private theorem box19941_30_gram199_right_eq : splitChild? row19941Orientation.signs box19941_30_gram199_run0 0 0 3 11 (-164604697760380) true = box19941_30_gram199_right := by decide +kernel

private def box19941_30_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram199_left.bind (run row19941Orientation.signs 16 0x724172312130321074ba71baa1b742b5a1b454b321b3b453b253b15353b1b731))).map Grid.toRows)
private def box19941_30_gram200_run0 : Option (Grid 12) := box19941_30_gram200_run0Rows.map Grid.ofRows
private theorem box19941_30_gram200_run0_eq : (box19941_30_gram199_left.bind (run row19941Orientation.signs 16 0x724172312130321074ba71baa1b742b5a1b454b321b3b453b253b15353b1b731)) = box19941_30_gram200_run0 := by decide +kernel

private theorem box19941_30_gram200_run : box19941_30_gram199_left.bind (run row19941Orientation.signs 16 0x724172312130321074ba71baa1b742b5a1b454b321b3b453b253b15353b1b731) = box19941_30_gram200_run0 :=
  box19941_30_gram200_run0_eq

def box19941_30_gram200 : Tree 12 := .close 16 0x724172312130321074ba71baa1b742b5a1b454b321b3b453b253b15353b1b731
private theorem box19941_30_gram200_checked : box19941_30_gram200.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram199_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram200_run (by decide +kernel)

private theorem box19941_30_gram201_run : box19941_30_gram199_right.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram199_right :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram199_right

private def box19941_30_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram199_right 0 0 4 11 (164604697760379) false).map Grid.toRows)
private def box19941_30_gram201_left : Option (Grid 12) := box19941_30_gram201_leftRows.map Grid.ofRows
private theorem box19941_30_gram201_left_eq : splitChild? row19941Orientation.signs box19941_30_gram199_right 0 0 4 11 (164604697760379) false = box19941_30_gram201_left := by decide +kernel

private def box19941_30_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram199_right 0 0 4 11 (164604697760379) true).map Grid.toRows)
private def box19941_30_gram201_right : Option (Grid 12) := box19941_30_gram201_rightRows.map Grid.ofRows
private theorem box19941_30_gram201_right_eq : splitChild? row19941Orientation.signs box19941_30_gram199_right 0 0 4 11 (164604697760379) true = box19941_30_gram201_right := by decide +kernel

private def box19941_30_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram201_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_30_gram202_run0 : Option (Grid 12) := box19941_30_gram202_run0Rows.map Grid.ofRows
private theorem box19941_30_gram202_run0_eq : (box19941_30_gram201_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_30_gram202_run0 := by decide +kernel

private theorem box19941_30_gram202_run : box19941_30_gram201_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_30_gram202_run0 :=
  box19941_30_gram202_run0_eq

private def box19941_30_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram202_run0 0 0 3 11 (-142149976792584) false).map Grid.toRows)
private def box19941_30_gram202_left : Option (Grid 12) := box19941_30_gram202_leftRows.map Grid.ofRows
private theorem box19941_30_gram202_left_eq : splitChild? row19941Orientation.signs box19941_30_gram202_run0 0 0 3 11 (-142149976792584) false = box19941_30_gram202_left := by decide +kernel

private def box19941_30_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram202_run0 0 0 3 11 (-142149976792584) true).map Grid.toRows)
private def box19941_30_gram202_right : Option (Grid 12) := box19941_30_gram202_rightRows.map Grid.ofRows
private theorem box19941_30_gram202_right_eq : splitChild? row19941Orientation.signs box19941_30_gram202_run0 0 0 3 11 (-142149976792584) true = box19941_30_gram202_right := by decide +kernel

private def box19941_30_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram202_left.bind (run row19941Orientation.signs 8 0xb031b1a7a1b4b471b74174ba71bab731))).map Grid.toRows)
private def box19941_30_gram203_run0 : Option (Grid 12) := box19941_30_gram203_run0Rows.map Grid.ofRows
private theorem box19941_30_gram203_run0_eq : (box19941_30_gram202_left.bind (run row19941Orientation.signs 8 0xb031b1a7a1b4b471b74174ba71bab731)) = box19941_30_gram203_run0 := by decide +kernel

private theorem box19941_30_gram203_run : box19941_30_gram202_left.bind (run row19941Orientation.signs 8 0xb031b1a7a1b4b471b74174ba71bab731) = box19941_30_gram203_run0 :=
  box19941_30_gram203_run0_eq

def box19941_30_gram203 : Tree 12 := .close 8 0xb031b1a7a1b4b471b74174ba71bab731
private theorem box19941_30_gram203_checked : box19941_30_gram203.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram202_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram203_run (by decide +kernel)

private theorem box19941_30_gram204_run : box19941_30_gram202_right.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram202_right :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram202_right

private def box19941_30_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram202_right 0 0 1 11 (52331092921398) false).map Grid.toRows)
private def box19941_30_gram204_left : Option (Grid 12) := box19941_30_gram204_leftRows.map Grid.ofRows
private theorem box19941_30_gram204_left_eq : splitChild? row19941Orientation.signs box19941_30_gram202_right 0 0 1 11 (52331092921398) false = box19941_30_gram204_left := by decide +kernel

private def box19941_30_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram202_right 0 0 1 11 (52331092921398) true).map Grid.toRows)
private def box19941_30_gram204_right : Option (Grid 12) := box19941_30_gram204_rightRows.map Grid.ofRows
private theorem box19941_30_gram204_right_eq : splitChild? row19941Orientation.signs box19941_30_gram202_right 0 0 1 11 (52331092921398) true = box19941_30_gram204_right := by decide +kernel

private def box19941_30_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram204_left.bind (run row19941Orientation.signs 2 0x74bab731))).map Grid.toRows)
private def box19941_30_gram205_run0 : Option (Grid 12) := box19941_30_gram205_run0Rows.map Grid.ofRows
private theorem box19941_30_gram205_run0_eq : (box19941_30_gram204_left.bind (run row19941Orientation.signs 2 0x74bab731)) = box19941_30_gram205_run0 := by decide +kernel

private theorem box19941_30_gram205_run : box19941_30_gram204_left.bind (run row19941Orientation.signs 2 0x74bab731) = box19941_30_gram205_run0 :=
  box19941_30_gram205_run0_eq

private def box19941_30_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram205_run0 0 0 4 11 (142149976792583) false).map Grid.toRows)
private def box19941_30_gram205_left : Option (Grid 12) := box19941_30_gram205_leftRows.map Grid.ofRows
private theorem box19941_30_gram205_left_eq : splitChild? row19941Orientation.signs box19941_30_gram205_run0 0 0 4 11 (142149976792583) false = box19941_30_gram205_left := by decide +kernel

private def box19941_30_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram205_run0 0 0 4 11 (142149976792583) true).map Grid.toRows)
private def box19941_30_gram205_right : Option (Grid 12) := box19941_30_gram205_rightRows.map Grid.ofRows
private theorem box19941_30_gram205_right_eq : splitChild? row19941Orientation.signs box19941_30_gram205_run0 0 0 4 11 (142149976792583) true = box19941_30_gram205_right := by decide +kernel

private def box19941_30_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram205_left.bind (run row19941Orientation.signs 3 0xb1a7a1b4b741))).map Grid.toRows)
private def box19941_30_gram206_run0 : Option (Grid 12) := box19941_30_gram206_run0Rows.map Grid.ofRows
private theorem box19941_30_gram206_run0_eq : (box19941_30_gram205_left.bind (run row19941Orientation.signs 3 0xb1a7a1b4b741)) = box19941_30_gram206_run0 := by decide +kernel

private theorem box19941_30_gram206_run : box19941_30_gram205_left.bind (run row19941Orientation.signs 3 0xb1a7a1b4b741) = box19941_30_gram206_run0 :=
  box19941_30_gram206_run0_eq

def box19941_30_gram206 : Tree 12 := .close 3 0xb1a7a1b4b741
private theorem box19941_30_gram206_checked : box19941_30_gram206.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram205_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram206_run (by decide +kernel)

private def box19941_30_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram205_right.bind (run row19941Orientation.signs 4 0xb7a1b74174baa1b4))).map Grid.toRows)
private def box19941_30_gram207_run0 : Option (Grid 12) := box19941_30_gram207_run0Rows.map Grid.ofRows
private theorem box19941_30_gram207_run0_eq : (box19941_30_gram205_right.bind (run row19941Orientation.signs 4 0xb7a1b74174baa1b4)) = box19941_30_gram207_run0 := by decide +kernel

private theorem box19941_30_gram207_run : box19941_30_gram205_right.bind (run row19941Orientation.signs 4 0xb7a1b74174baa1b4) = box19941_30_gram207_run0 :=
  box19941_30_gram207_run0_eq

def box19941_30_gram207 : Tree 12 := .close 4 0xb7a1b74174baa1b4
private theorem box19941_30_gram207_checked : box19941_30_gram207.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram205_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram207_run (by decide +kernel)

def box19941_30_gram205 : Tree 12 := .split 2 0x74bab731 4 11 (142149976792583) box19941_30_gram206 box19941_30_gram207
private theorem box19941_30_gram205_checked : box19941_30_gram205.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram204_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram205_run box19941_30_gram205_left_eq box19941_30_gram205_right_eq box19941_30_gram206_checked box19941_30_gram207_checked

private def box19941_30_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram204_right.bind (run row19941Orientation.signs 8 0x74b1b7a1b471b74174ba71baa1b4b731))).map Grid.toRows)
private def box19941_30_gram208_run0 : Option (Grid 12) := box19941_30_gram208_run0Rows.map Grid.ofRows
private theorem box19941_30_gram208_run0_eq : (box19941_30_gram204_right.bind (run row19941Orientation.signs 8 0x74b1b7a1b471b74174ba71baa1b4b731)) = box19941_30_gram208_run0 := by decide +kernel

private theorem box19941_30_gram208_run : box19941_30_gram204_right.bind (run row19941Orientation.signs 8 0x74b1b7a1b471b74174ba71baa1b4b731) = box19941_30_gram208_run0 :=
  box19941_30_gram208_run0_eq

def box19941_30_gram208 : Tree 12 := .close 8 0x74b1b7a1b471b74174ba71baa1b4b731
private theorem box19941_30_gram208_checked : box19941_30_gram208.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram204_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram208_run (by decide +kernel)

def box19941_30_gram204 : Tree 12 := .split 0 0x0 1 11 (52331092921398) box19941_30_gram205 box19941_30_gram208
private theorem box19941_30_gram204_checked : box19941_30_gram204.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram202_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram204_run box19941_30_gram204_left_eq box19941_30_gram204_right_eq box19941_30_gram205_checked box19941_30_gram208_checked

def box19941_30_gram202 : Tree 12 := .split 1 0xa1b4 3 11 (-142149976792584) box19941_30_gram203 box19941_30_gram204
private theorem box19941_30_gram202_checked : box19941_30_gram202.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram201_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram202_run box19941_30_gram202_left_eq box19941_30_gram202_right_eq box19941_30_gram203_checked box19941_30_gram204_checked

private def box19941_30_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram201_right.bind (run row19941Orientation.signs 20 0x5471754175ba74baa59797b4b7a475a4a5b197419541b73174ba74b9a9b4a5b491b4b9a4b1a454b1))).map Grid.toRows)
private def box19941_30_gram209_run0 : Option (Grid 12) := box19941_30_gram209_run0Rows.map Grid.ofRows
private theorem box19941_30_gram209_run0_eq : (box19941_30_gram201_right.bind (run row19941Orientation.signs 20 0x5471754175ba74baa59797b4b7a475a4a5b197419541b73174ba74b9a9b4a5b491b4b9a4b1a454b1)) = box19941_30_gram209_run0 := by decide +kernel

private theorem box19941_30_gram209_run : box19941_30_gram201_right.bind (run row19941Orientation.signs 20 0x5471754175ba74baa59797b4b7a475a4a5b197419541b73174ba74b9a9b4a5b491b4b9a4b1a454b1) = box19941_30_gram209_run0 :=
  box19941_30_gram209_run0_eq

def box19941_30_gram209 : Tree 12 := .close 20 0x5471754175ba74baa59797b4b7a475a4a5b197419541b73174ba74b9a9b4a5b491b4b9a4b1a454b1
private theorem box19941_30_gram209_checked : box19941_30_gram209.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram201_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram209_run (by decide +kernel)

def box19941_30_gram201 : Tree 12 := .split 0 0x0 4 11 (164604697760379) box19941_30_gram202 box19941_30_gram209
private theorem box19941_30_gram201_checked : box19941_30_gram201.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram199_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram201_run box19941_30_gram201_left_eq box19941_30_gram201_right_eq box19941_30_gram202_checked box19941_30_gram209_checked

def box19941_30_gram199 : Tree 12 := .split 1 0xb731 3 11 (-164604697760380) box19941_30_gram200 box19941_30_gram201
private theorem box19941_30_gram199_checked : box19941_30_gram199.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram198_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram199_run box19941_30_gram199_left_eq box19941_30_gram199_right_eq box19941_30_gram200_checked box19941_30_gram201_checked

private def box19941_30_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram198_right.bind (run row19941Orientation.signs 2 0x74bab731))).map Grid.toRows)
private def box19941_30_gram210_run0 : Option (Grid 12) := box19941_30_gram210_run0Rows.map Grid.ofRows
private theorem box19941_30_gram210_run0_eq : (box19941_30_gram198_right.bind (run row19941Orientation.signs 2 0x74bab731)) = box19941_30_gram210_run0 := by decide +kernel

private theorem box19941_30_gram210_run : box19941_30_gram198_right.bind (run row19941Orientation.signs 2 0x74bab731) = box19941_30_gram210_run0 :=
  box19941_30_gram210_run0_eq

private def box19941_30_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram210_run0 0 0 4 11 (164053467282034) false).map Grid.toRows)
private def box19941_30_gram210_left : Option (Grid 12) := box19941_30_gram210_leftRows.map Grid.ofRows
private theorem box19941_30_gram210_left_eq : splitChild? row19941Orientation.signs box19941_30_gram210_run0 0 0 4 11 (164053467282034) false = box19941_30_gram210_left := by decide +kernel

private def box19941_30_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram210_run0 0 0 4 11 (164053467282034) true).map Grid.toRows)
private def box19941_30_gram210_right : Option (Grid 12) := box19941_30_gram210_rightRows.map Grid.ofRows
private theorem box19941_30_gram210_right_eq : splitChild? row19941Orientation.signs box19941_30_gram210_run0 0 0 4 11 (164053467282034) true = box19941_30_gram210_right := by decide +kernel

private def box19941_30_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram210_left.bind (run row19941Orientation.signs 8 0x84b964a797b4b974b741754174ba54b1))).map Grid.toRows)
private def box19941_30_gram211_run0 : Option (Grid 12) := box19941_30_gram211_run0Rows.map Grid.ofRows
private theorem box19941_30_gram211_run0_eq : (box19941_30_gram210_left.bind (run row19941Orientation.signs 8 0x84b964a797b4b974b741754174ba54b1)) = box19941_30_gram211_run0 := by decide +kernel

private theorem box19941_30_gram211_run : box19941_30_gram210_left.bind (run row19941Orientation.signs 8 0x84b964a797b4b974b741754174ba54b1) = box19941_30_gram211_run0 :=
  box19941_30_gram211_run0_eq

private def box19941_30_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram211_run0 0 0 3 11 (-156123378937321) false).map Grid.toRows)
private def box19941_30_gram211_left : Option (Grid 12) := box19941_30_gram211_leftRows.map Grid.ofRows
private theorem box19941_30_gram211_left_eq : splitChild? row19941Orientation.signs box19941_30_gram211_run0 0 0 3 11 (-156123378937321) false = box19941_30_gram211_left := by decide +kernel

private def box19941_30_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram211_run0 0 0 3 11 (-156123378937321) true).map Grid.toRows)
private def box19941_30_gram211_right : Option (Grid 12) := box19941_30_gram211_rightRows.map Grid.ofRows
private theorem box19941_30_gram211_right_eq : splitChild? row19941Orientation.signs box19941_30_gram211_run0 0 0 3 11 (-156123378937321) true = box19941_30_gram211_right := by decide +kernel

private def box19941_30_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram211_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_30_gram212_run0 : Option (Grid 12) := box19941_30_gram212_run0Rows.map Grid.ofRows
private theorem box19941_30_gram212_run0_eq : (box19941_30_gram211_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_30_gram212_run0 := by decide +kernel

private theorem box19941_30_gram212_run : box19941_30_gram211_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_30_gram212_run0 :=
  box19941_30_gram212_run0_eq

def box19941_30_gram212 : Tree 12 := .close 1 0xb031
private theorem box19941_30_gram212_checked : box19941_30_gram212.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram211_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram212_run (by decide +kernel)

private def box19941_30_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram211_right.bind (run row19941Orientation.signs 32 0xb031b19491749761612061b960b9b6a7b974a67491749074b783b073906292b160818741b031403184b964b961b9b6a7b26597b4b194b974a67491748174b78380736152653243b1b6918691439164819081708165718741903184b993b863b886a797b4b1946194b974b674a6749174b783807370818471874191848174a8b381738471874064b9a3b77084b67487b381b3))).map Grid.toRows)
private def box19941_30_gram213_run0 : Option (Grid 12) := box19941_30_gram213_run0Rows.map Grid.ofRows
private theorem box19941_30_gram213_run0_eq : (box19941_30_gram211_right.bind (run row19941Orientation.signs 32 0xb031b19491749761612061b960b9b6a7b974a67491749074b783b073906292b160818741b031403184b964b961b9b6a7b26597b4b194b974a67491748174b78380736152653243b1b6918691439164819081708165718741903184b993b863b886a797b4b1946194b974b674a6749174b783807370818471874191848174a8b381738471874064b9a3b77084b67487b381b3)) = box19941_30_gram213_run0 := by decide +kernel

private def box19941_30_gram213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram213_run0.bind (run row19941Orientation.signs 32 0xb031b19491749761612061b960b9b6a7b974a67491749074b783b073906292b160818741b031403184b964b961b9b6a7b26597b4b194b974a67491748174b78380736152653243b1b6918691439164819081))).map Grid.toRows)
private def box19941_30_gram213_run32 : Option (Grid 12) := box19941_30_gram213_run32Rows.map Grid.ofRows
private theorem box19941_30_gram213_run32_eq : (box19941_30_gram213_run0.bind (run row19941Orientation.signs 32 0xb031b19491749761612061b960b9b6a7b974a67491749074b783b073906292b160818741b031403184b964b961b9b6a7b26597b4b194b974a67491748174b78380736152653243b1b6918691439164819081)) = box19941_30_gram213_run32 := by decide +kernel

private def box19941_30_gram213_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram213_run32.bind (run row19941Orientation.signs 9 0xb031b19491749761612061b960b9b6a7b974))).map Grid.toRows)
private def box19941_30_gram213_run64 : Option (Grid 12) := box19941_30_gram213_run64Rows.map Grid.ofRows
private theorem box19941_30_gram213_run64_eq : (box19941_30_gram213_run32.bind (run row19941Orientation.signs 9 0xb031b19491749761612061b960b9b6a7b974)) = box19941_30_gram213_run64 := by decide +kernel

private theorem box19941_30_gram213_run : box19941_30_gram211_right.bind (run row19941Orientation.signs 73 0xb031b19491749761612061b960b9b6a7b974a67491749074b783b073906292b160818741b031403184b964b961b9b6a7b26597b4b194b974a67491748174b78380736152653243b1b6918691439164819081708165718741903184b993b863b886a797b4b1946194b974b674a6749174b783807370818471874191848174a8b381738471874064b9a3b77084b67487b381b3) = box19941_30_gram213_run64 :=
  run_from_eq row19941Orientation.signs 32 41 0xb031b19491749761612061b960b9b6a7b974a67491749074b783b073906292b160818741b031403184b964b961b9b6a7b26597b4b194b974a67491748174b78380736152653243b1b6918691439164819081708165718741903184b993b863b886a797b4b1946194b974b674a6749174b783807370818471874191848174a8b381738471874064b9a3b77084b67487b381b3 box19941_30_gram213_run0_eq (run_from_eq row19941Orientation.signs 32 9 0xb031b19491749761612061b960b9b6a7b974a67491749074b783b073906292b160818741b031403184b964b961b9b6a7b26597b4b194b974a67491748174b78380736152653243b1b6918691439164819081 box19941_30_gram213_run32_eq (box19941_30_gram213_run64_eq))

def box19941_30_gram213 : Tree 12 := .close 73 0xb031b19491749761612061b960b9b6a7b974a67491749074b783b073906292b160818741b031403184b964b961b9b6a7b26597b4b194b974a67491748174b78380736152653243b1b6918691439164819081708165718741903184b993b863b886a797b4b1946194b974b674a6749174b783807370818471874191848174a8b381738471874064b9a3b77084b67487b381b3
private theorem box19941_30_gram213_checked : box19941_30_gram213.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram211_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram213_run (by decide +kernel)

def box19941_30_gram211 : Tree 12 := .split 8 0x84b964a797b4b974b741754174ba54b1 3 11 (-156123378937321) box19941_30_gram212 box19941_30_gram213
private theorem box19941_30_gram211_checked : box19941_30_gram211.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram210_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram211_run box19941_30_gram211_left_eq box19941_30_gram211_right_eq box19941_30_gram212_checked box19941_30_gram213_checked

private def box19941_30_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram210_right.bind (run row19941Orientation.signs 2 0xb794b974))).map Grid.toRows)
private def box19941_30_gram214_run0 : Option (Grid 12) := box19941_30_gram214_run0Rows.map Grid.ofRows
private theorem box19941_30_gram214_run0_eq : (box19941_30_gram210_right.bind (run row19941Orientation.signs 2 0xb794b974)) = box19941_30_gram214_run0 := by decide +kernel

private theorem box19941_30_gram214_run : box19941_30_gram210_right.bind (run row19941Orientation.signs 2 0xb794b974) = box19941_30_gram214_run0 :=
  box19941_30_gram214_run0_eq

def box19941_30_gram214 : Tree 12 := .close 2 0xb794b974
private theorem box19941_30_gram214_checked : box19941_30_gram214.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram210_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram214_run (by decide +kernel)

def box19941_30_gram210 : Tree 12 := .split 2 0x74bab731 4 11 (164053467282034) box19941_30_gram211 box19941_30_gram214
private theorem box19941_30_gram210_checked : box19941_30_gram210.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram198_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram210_run box19941_30_gram210_left_eq box19941_30_gram210_right_eq box19941_30_gram211_checked box19941_30_gram214_checked

def box19941_30_gram198 : Tree 12 := .split 0 0x0 1 11 (74785813889194) box19941_30_gram199 box19941_30_gram210
theorem box19941_30_gram198_checked : box19941_30_gram198.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram2_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram198_run box19941_30_gram198_left_eq box19941_30_gram198_right_eq box19941_30_gram199_checked box19941_30_gram210_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
