module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.Bounds

/-! # Gram checks for row 19941 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_29_gram190_run : box19941_29_gram2_right.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram2_right :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram2_right

private def box19941_29_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram2_right 0 0 1 11 (74327698933506) false).map Grid.toRows)
private def box19941_29_gram190_left : Option (Grid 12) := box19941_29_gram190_leftRows.map Grid.ofRows
private theorem box19941_29_gram190_left_eq : splitChild? row19941Orientation.signs box19941_29_gram2_right 0 0 1 11 (74327698933506) false = box19941_29_gram190_left := by decide +kernel

private def box19941_29_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram2_right 0 0 1 11 (74327698933506) true).map Grid.toRows)
private def box19941_29_gram190_right : Option (Grid 12) := box19941_29_gram190_rightRows.map Grid.ofRows
private theorem box19941_29_gram190_right_eq : splitChild? row19941Orientation.signs box19941_29_gram2_right 0 0 1 11 (74327698933506) true = box19941_29_gram190_right := by decide +kernel

private def box19941_29_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram190_left.bind (run row19941Orientation.signs 2 0x74bab731))).map Grid.toRows)
private def box19941_29_gram191_run0 : Option (Grid 12) := box19941_29_gram191_run0Rows.map Grid.ofRows
private theorem box19941_29_gram191_run0_eq : (box19941_29_gram190_left.bind (run row19941Orientation.signs 2 0x74bab731)) = box19941_29_gram191_run0 := by decide +kernel

private theorem box19941_29_gram191_run : box19941_29_gram190_left.bind (run row19941Orientation.signs 2 0x74bab731) = box19941_29_gram191_run0 :=
  box19941_29_gram191_run0_eq

private def box19941_29_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram191_run0 0 0 3 11 (-164328847472840) false).map Grid.toRows)
private def box19941_29_gram191_left : Option (Grid 12) := box19941_29_gram191_leftRows.map Grid.ofRows
private theorem box19941_29_gram191_left_eq : splitChild? row19941Orientation.signs box19941_29_gram191_run0 0 0 3 11 (-164328847472840) false = box19941_29_gram191_left := by decide +kernel

private def box19941_29_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram191_run0 0 0 3 11 (-164328847472840) true).map Grid.toRows)
private def box19941_29_gram191_right : Option (Grid 12) := box19941_29_gram191_rightRows.map Grid.ofRows
private theorem box19941_29_gram191_right_eq : splitChild? row19941Orientation.signs box19941_29_gram191_run0 0 0 3 11 (-164328847472840) true = box19941_29_gram191_right := by decide +kernel

private def box19941_29_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram191_left.bind (run row19941Orientation.signs 24 0x704343b243727042b4714271b251725142514051754150312130321074bab4a7b26554b321b3b253b15353b1b671b731))).map Grid.toRows)
private def box19941_29_gram192_run0 : Option (Grid 12) := box19941_29_gram192_run0Rows.map Grid.ofRows
private theorem box19941_29_gram192_run0_eq : (box19941_29_gram191_left.bind (run row19941Orientation.signs 24 0x704343b243727042b4714271b251725142514051754150312130321074bab4a7b26554b321b3b253b15353b1b671b731)) = box19941_29_gram192_run0 := by decide +kernel

private theorem box19941_29_gram192_run : box19941_29_gram191_left.bind (run row19941Orientation.signs 24 0x704343b243727042b4714271b251725142514051754150312130321074bab4a7b26554b321b3b253b15353b1b671b731) = box19941_29_gram192_run0 :=
  box19941_29_gram192_run0_eq

def box19941_29_gram192 : Tree 12 := .close 24 0x704343b243727042b4714271b251725142514051754150312130321074bab4a7b26554b321b3b253b15353b1b671b731
private theorem box19941_29_gram192_checked : box19941_29_gram192.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram191_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram192_run (by decide +kernel)

private theorem box19941_29_gram193_run : box19941_29_gram191_right.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram191_right :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram191_right

private def box19941_29_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram191_right 0 0 4 11 (164328847472839) false).map Grid.toRows)
private def box19941_29_gram193_left : Option (Grid 12) := box19941_29_gram193_leftRows.map Grid.ofRows
private theorem box19941_29_gram193_left_eq : splitChild? row19941Orientation.signs box19941_29_gram191_right 0 0 4 11 (164328847472839) false = box19941_29_gram193_left := by decide +kernel

private def box19941_29_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram191_right 0 0 4 11 (164328847472839) true).map Grid.toRows)
private def box19941_29_gram193_right : Option (Grid 12) := box19941_29_gram193_rightRows.map Grid.ofRows
private theorem box19941_29_gram193_right_eq : splitChild? row19941Orientation.signs box19941_29_gram191_right 0 0 4 11 (164328847472839) true = box19941_29_gram193_right := by decide +kernel

private def box19941_29_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram193_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_29_gram194_run0 : Option (Grid 12) := box19941_29_gram194_run0Rows.map Grid.ofRows
private theorem box19941_29_gram194_run0_eq : (box19941_29_gram193_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_29_gram194_run0 := by decide +kernel

private theorem box19941_29_gram194_run : box19941_29_gram193_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_29_gram194_run0 :=
  box19941_29_gram194_run0_eq

private def box19941_29_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram194_run0 0 0 3 11 (-141828560338007) false).map Grid.toRows)
private def box19941_29_gram194_left : Option (Grid 12) := box19941_29_gram194_leftRows.map Grid.ofRows
private theorem box19941_29_gram194_left_eq : splitChild? row19941Orientation.signs box19941_29_gram194_run0 0 0 3 11 (-141828560338007) false = box19941_29_gram194_left := by decide +kernel

private def box19941_29_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram194_run0 0 0 3 11 (-141828560338007) true).map Grid.toRows)
private def box19941_29_gram194_right : Option (Grid 12) := box19941_29_gram194_rightRows.map Grid.ofRows
private theorem box19941_29_gram194_right_eq : splitChild? row19941Orientation.signs box19941_29_gram194_run0 0 0 3 11 (-141828560338007) true = box19941_29_gram194_right := by decide +kernel

private def box19941_29_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram194_left.bind (run row19941Orientation.signs 10 0x71baa1b7a1b4b174b7a1b471b74174ba71bab731))).map Grid.toRows)
private def box19941_29_gram195_run0 : Option (Grid 12) := box19941_29_gram195_run0Rows.map Grid.ofRows
private theorem box19941_29_gram195_run0_eq : (box19941_29_gram194_left.bind (run row19941Orientation.signs 10 0x71baa1b7a1b4b174b7a1b471b74174ba71bab731)) = box19941_29_gram195_run0 := by decide +kernel

private theorem box19941_29_gram195_run : box19941_29_gram194_left.bind (run row19941Orientation.signs 10 0x71baa1b7a1b4b174b7a1b471b74174ba71bab731) = box19941_29_gram195_run0 :=
  box19941_29_gram195_run0_eq

def box19941_29_gram195 : Tree 12 := .close 10 0x71baa1b7a1b4b174b7a1b471b74174ba71bab731
private theorem box19941_29_gram195_checked : box19941_29_gram195.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram194_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram195_run (by decide +kernel)

private theorem box19941_29_gram196_run : box19941_29_gram194_right.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram194_right :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram194_right

private def box19941_29_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram194_right 0 0 1 11 (51827411798673) false).map Grid.toRows)
private def box19941_29_gram196_left : Option (Grid 12) := box19941_29_gram196_leftRows.map Grid.ofRows
private theorem box19941_29_gram196_left_eq : splitChild? row19941Orientation.signs box19941_29_gram194_right 0 0 1 11 (51827411798673) false = box19941_29_gram196_left := by decide +kernel

private def box19941_29_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram194_right 0 0 1 11 (51827411798673) true).map Grid.toRows)
private def box19941_29_gram196_right : Option (Grid 12) := box19941_29_gram196_rightRows.map Grid.ofRows
private theorem box19941_29_gram196_right_eq : splitChild? row19941Orientation.signs box19941_29_gram194_right 0 0 1 11 (51827411798673) true = box19941_29_gram196_right := by decide +kernel

private def box19941_29_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram196_left.bind (run row19941Orientation.signs 2 0x74bab731))).map Grid.toRows)
private def box19941_29_gram197_run0 : Option (Grid 12) := box19941_29_gram197_run0Rows.map Grid.ofRows
private theorem box19941_29_gram197_run0_eq : (box19941_29_gram196_left.bind (run row19941Orientation.signs 2 0x74bab731)) = box19941_29_gram197_run0 := by decide +kernel

private theorem box19941_29_gram197_run : box19941_29_gram196_left.bind (run row19941Orientation.signs 2 0x74bab731) = box19941_29_gram197_run0 :=
  box19941_29_gram197_run0_eq

private def box19941_29_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram197_run0 0 0 4 11 (141828560338006) false).map Grid.toRows)
private def box19941_29_gram197_left : Option (Grid 12) := box19941_29_gram197_leftRows.map Grid.ofRows
private theorem box19941_29_gram197_left_eq : splitChild? row19941Orientation.signs box19941_29_gram197_run0 0 0 4 11 (141828560338006) false = box19941_29_gram197_left := by decide +kernel

private def box19941_29_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram197_run0 0 0 4 11 (141828560338006) true).map Grid.toRows)
private def box19941_29_gram197_right : Option (Grid 12) := box19941_29_gram197_rightRows.map Grid.ofRows
private theorem box19941_29_gram197_right_eq : splitChild? row19941Orientation.signs box19941_29_gram197_run0 0 0 4 11 (141828560338006) true = box19941_29_gram197_right := by decide +kernel

private def box19941_29_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram197_left.bind (run row19941Orientation.signs 3 0xb1a7a1b4b741))).map Grid.toRows)
private def box19941_29_gram198_run0 : Option (Grid 12) := box19941_29_gram198_run0Rows.map Grid.ofRows
private theorem box19941_29_gram198_run0_eq : (box19941_29_gram197_left.bind (run row19941Orientation.signs 3 0xb1a7a1b4b741)) = box19941_29_gram198_run0 := by decide +kernel

private theorem box19941_29_gram198_run : box19941_29_gram197_left.bind (run row19941Orientation.signs 3 0xb1a7a1b4b741) = box19941_29_gram198_run0 :=
  box19941_29_gram198_run0_eq

def box19941_29_gram198 : Tree 12 := .close 3 0xb1a7a1b4b741
private theorem box19941_29_gram198_checked : box19941_29_gram198.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram197_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram198_run (by decide +kernel)

private def box19941_29_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram197_right.bind (run row19941Orientation.signs 4 0xb7a1b74174baa1b4))).map Grid.toRows)
private def box19941_29_gram199_run0 : Option (Grid 12) := box19941_29_gram199_run0Rows.map Grid.ofRows
private theorem box19941_29_gram199_run0_eq : (box19941_29_gram197_right.bind (run row19941Orientation.signs 4 0xb7a1b74174baa1b4)) = box19941_29_gram199_run0 := by decide +kernel

private theorem box19941_29_gram199_run : box19941_29_gram197_right.bind (run row19941Orientation.signs 4 0xb7a1b74174baa1b4) = box19941_29_gram199_run0 :=
  box19941_29_gram199_run0_eq

def box19941_29_gram199 : Tree 12 := .close 4 0xb7a1b74174baa1b4
private theorem box19941_29_gram199_checked : box19941_29_gram199.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram197_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram199_run (by decide +kernel)

def box19941_29_gram197 : Tree 12 := .split 2 0x74bab731 4 11 (141828560338006) box19941_29_gram198 box19941_29_gram199
private theorem box19941_29_gram197_checked : box19941_29_gram197.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram196_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram197_run box19941_29_gram197_left_eq box19941_29_gram197_right_eq box19941_29_gram198_checked box19941_29_gram199_checked

private def box19941_29_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram196_right.bind (run row19941Orientation.signs 8 0x74b1b7a1b471b74174ba71baa1b4b731))).map Grid.toRows)
private def box19941_29_gram200_run0 : Option (Grid 12) := box19941_29_gram200_run0Rows.map Grid.ofRows
private theorem box19941_29_gram200_run0_eq : (box19941_29_gram196_right.bind (run row19941Orientation.signs 8 0x74b1b7a1b471b74174ba71baa1b4b731)) = box19941_29_gram200_run0 := by decide +kernel

private theorem box19941_29_gram200_run : box19941_29_gram196_right.bind (run row19941Orientation.signs 8 0x74b1b7a1b471b74174ba71baa1b4b731) = box19941_29_gram200_run0 :=
  box19941_29_gram200_run0_eq

def box19941_29_gram200 : Tree 12 := .close 8 0x74b1b7a1b471b74174ba71baa1b4b731
private theorem box19941_29_gram200_checked : box19941_29_gram200.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram196_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram200_run (by decide +kernel)

def box19941_29_gram196 : Tree 12 := .split 0 0x0 1 11 (51827411798673) box19941_29_gram197 box19941_29_gram200
private theorem box19941_29_gram196_checked : box19941_29_gram196.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram194_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram196_run box19941_29_gram196_left_eq box19941_29_gram196_right_eq box19941_29_gram197_checked box19941_29_gram200_checked

def box19941_29_gram194 : Tree 12 := .split 1 0xa1b4 3 11 (-141828560338007) box19941_29_gram195 box19941_29_gram196
private theorem box19941_29_gram194_checked : box19941_29_gram194.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram193_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram194_run box19941_29_gram194_left_eq box19941_29_gram194_right_eq box19941_29_gram195_checked box19941_29_gram196_checked

private def box19941_29_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram193_right.bind (run row19941Orientation.signs 21 0x975495739753547197419541754175ba74ba74b9a5b4b7a4a5b154b1b73174ba74b993b4a1b491b4b1a4))).map Grid.toRows)
private def box19941_29_gram201_run0 : Option (Grid 12) := box19941_29_gram201_run0Rows.map Grid.ofRows
private theorem box19941_29_gram201_run0_eq : (box19941_29_gram193_right.bind (run row19941Orientation.signs 21 0x975495739753547197419541754175ba74ba74b9a5b4b7a4a5b154b1b73174ba74b993b4a1b491b4b1a4)) = box19941_29_gram201_run0 := by decide +kernel

private theorem box19941_29_gram201_run : box19941_29_gram193_right.bind (run row19941Orientation.signs 21 0x975495739753547197419541754175ba74ba74b9a5b4b7a4a5b154b1b73174ba74b993b4a1b491b4b1a4) = box19941_29_gram201_run0 :=
  box19941_29_gram201_run0_eq

def box19941_29_gram201 : Tree 12 := .close 21 0x975495739753547197419541754175ba74ba74b9a5b4b7a4a5b154b1b73174ba74b993b4a1b491b4b1a4
private theorem box19941_29_gram201_checked : box19941_29_gram201.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram193_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram201_run (by decide +kernel)

def box19941_29_gram193 : Tree 12 := .split 0 0x0 4 11 (164328847472839) box19941_29_gram194 box19941_29_gram201
private theorem box19941_29_gram193_checked : box19941_29_gram193.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram191_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram193_run box19941_29_gram193_left_eq box19941_29_gram193_right_eq box19941_29_gram194_checked box19941_29_gram201_checked

def box19941_29_gram191 : Tree 12 := .split 2 0x74bab731 3 11 (-164328847472840) box19941_29_gram192 box19941_29_gram193
private theorem box19941_29_gram191_checked : box19941_29_gram191.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram190_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram191_run box19941_29_gram191_left_eq box19941_29_gram191_right_eq box19941_29_gram192_checked box19941_29_gram193_checked

private def box19941_29_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram190_right.bind (run row19941Orientation.signs 3 0x74ba43b1b731))).map Grid.toRows)
private def box19941_29_gram202_run0 : Option (Grid 12) := box19941_29_gram202_run0Rows.map Grid.ofRows
private theorem box19941_29_gram202_run0_eq : (box19941_29_gram190_right.bind (run row19941Orientation.signs 3 0x74ba43b1b731)) = box19941_29_gram202_run0 := by decide +kernel

private theorem box19941_29_gram202_run : box19941_29_gram190_right.bind (run row19941Orientation.signs 3 0x74ba43b1b731) = box19941_29_gram202_run0 :=
  box19941_29_gram202_run0_eq

private def box19941_29_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram202_run0 0 0 4 11 (164328847472839) false).map Grid.toRows)
private def box19941_29_gram202_left : Option (Grid 12) := box19941_29_gram202_leftRows.map Grid.ofRows
private theorem box19941_29_gram202_left_eq : splitChild? row19941Orientation.signs box19941_29_gram202_run0 0 0 4 11 (164328847472839) false = box19941_29_gram202_left := by decide +kernel

private def box19941_29_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram202_run0 0 0 4 11 (164328847472839) true).map Grid.toRows)
private def box19941_29_gram202_right : Option (Grid 12) := box19941_29_gram202_rightRows.map Grid.ofRows
private theorem box19941_29_gram202_right_eq : splitChild? row19941Orientation.signs box19941_29_gram202_run0 0 0 4 11 (164328847472839) true = box19941_29_gram202_right := by decide +kernel

private def box19941_29_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram202_left.bind (run row19941Orientation.signs 7 0x84b964a797b4b97474bab74174ba))).map Grid.toRows)
private def box19941_29_gram203_run0 : Option (Grid 12) := box19941_29_gram203_run0Rows.map Grid.ofRows
private theorem box19941_29_gram203_run0_eq : (box19941_29_gram202_left.bind (run row19941Orientation.signs 7 0x84b964a797b4b97474bab74174ba)) = box19941_29_gram203_run0 := by decide +kernel

private theorem box19941_29_gram203_run : box19941_29_gram202_left.bind (run row19941Orientation.signs 7 0x84b964a797b4b97474bab74174ba) = box19941_29_gram203_run0 :=
  box19941_29_gram203_run0_eq

private def box19941_29_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram203_run0 0 0 3 11 (-156317965958679) false).map Grid.toRows)
private def box19941_29_gram203_left : Option (Grid 12) := box19941_29_gram203_leftRows.map Grid.ofRows
private theorem box19941_29_gram203_left_eq : splitChild? row19941Orientation.signs box19941_29_gram203_run0 0 0 3 11 (-156317965958679) false = box19941_29_gram203_left := by decide +kernel

private def box19941_29_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram203_run0 0 0 3 11 (-156317965958679) true).map Grid.toRows)
private def box19941_29_gram203_right : Option (Grid 12) := box19941_29_gram203_rightRows.map Grid.ofRows
private theorem box19941_29_gram203_right_eq : splitChild? row19941Orientation.signs box19941_29_gram203_run0 0 0 3 11 (-156317965958679) true = box19941_29_gram203_right := by decide +kernel

private def box19941_29_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram203_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_29_gram204_run0 : Option (Grid 12) := box19941_29_gram204_run0Rows.map Grid.ofRows
private theorem box19941_29_gram204_run0_eq : (box19941_29_gram203_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_29_gram204_run0 := by decide +kernel

private theorem box19941_29_gram204_run : box19941_29_gram203_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_29_gram204_run0 :=
  box19941_29_gram204_run0_eq

def box19941_29_gram204 : Tree 12 := .close 1 0xb031
private theorem box19941_29_gram204_checked : box19941_29_gram204.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram203_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram204_run (by decide +kernel)

private def box19941_29_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram203_right.bind (run row19941Orientation.signs 32 0xb031b19491749740906292b16081403161b9b6a7b265b974a674917481749074b783807361526532b691869143917081874184b964b961b993b863b8b6a797b46194b974a67491748174b783807365b2b6918741904184b964b986a797b4b974b674a6749174b783708184718741918481748173615384718740708487b381b3))).map Grid.toRows)
private def box19941_29_gram205_run0 : Option (Grid 12) := box19941_29_gram205_run0Rows.map Grid.ofRows
private theorem box19941_29_gram205_run0_eq : (box19941_29_gram203_right.bind (run row19941Orientation.signs 32 0xb031b19491749740906292b16081403161b9b6a7b265b974a674917481749074b783807361526532b691869143917081874184b964b961b993b863b8b6a797b46194b974a67491748174b783807365b2b6918741904184b964b986a797b4b974b674a6749174b783708184718741918481748173615384718740708487b381b3)) = box19941_29_gram205_run0 := by decide +kernel

private def box19941_29_gram205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram205_run0.bind (run row19941Orientation.signs 32 0xb031b19491749740906292b16081403161b9b6a7b265b974a674917481749074b783807361526532b691869143917081874184b964b961b993b863b8b6a797b4))).map Grid.toRows)
private def box19941_29_gram205_run32 : Option (Grid 12) := box19941_29_gram205_run32Rows.map Grid.ofRows
private theorem box19941_29_gram205_run32_eq : (box19941_29_gram205_run0.bind (run row19941Orientation.signs 32 0xb031b19491749740906292b16081403161b9b6a7b265b974a674917481749074b783807361526532b691869143917081874184b964b961b993b863b8b6a797b4)) = box19941_29_gram205_run32 := by decide +kernel

private theorem box19941_29_gram205_run : box19941_29_gram203_right.bind (run row19941Orientation.signs 64 0xb031b19491749740906292b16081403161b9b6a7b265b974a674917481749074b783807361526532b691869143917081874184b964b961b993b863b8b6a797b46194b974a67491748174b783807365b2b6918741904184b964b986a797b4b974b674a6749174b783708184718741918481748173615384718740708487b381b3) = box19941_29_gram205_run32 :=
  run_from_eq row19941Orientation.signs 32 32 0xb031b19491749740906292b16081403161b9b6a7b265b974a674917481749074b783807361526532b691869143917081874184b964b961b993b863b8b6a797b46194b974a67491748174b783807365b2b6918741904184b964b986a797b4b974b674a6749174b783708184718741918481748173615384718740708487b381b3 box19941_29_gram205_run0_eq (box19941_29_gram205_run32_eq)

def box19941_29_gram205 : Tree 12 := .close 64 0xb031b19491749740906292b16081403161b9b6a7b265b974a674917481749074b783807361526532b691869143917081874184b964b961b993b863b8b6a797b46194b974a67491748174b783807365b2b6918741904184b964b986a797b4b974b674a6749174b783708184718741918481748173615384718740708487b381b3
private theorem box19941_29_gram205_checked : box19941_29_gram205.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram203_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram205_run (by decide +kernel)

def box19941_29_gram203 : Tree 12 := .split 7 0x84b964a797b4b97474bab74174ba 3 11 (-156317965958679) box19941_29_gram204 box19941_29_gram205
private theorem box19941_29_gram203_checked : box19941_29_gram203.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram202_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram203_run box19941_29_gram203_left_eq box19941_29_gram203_right_eq box19941_29_gram204_checked box19941_29_gram205_checked

private def box19941_29_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram202_right.bind (run row19941Orientation.signs 2 0xb794b974))).map Grid.toRows)
private def box19941_29_gram206_run0 : Option (Grid 12) := box19941_29_gram206_run0Rows.map Grid.ofRows
private theorem box19941_29_gram206_run0_eq : (box19941_29_gram202_right.bind (run row19941Orientation.signs 2 0xb794b974)) = box19941_29_gram206_run0 := by decide +kernel

private theorem box19941_29_gram206_run : box19941_29_gram202_right.bind (run row19941Orientation.signs 2 0xb794b974) = box19941_29_gram206_run0 :=
  box19941_29_gram206_run0_eq

def box19941_29_gram206 : Tree 12 := .close 2 0xb794b974
private theorem box19941_29_gram206_checked : box19941_29_gram206.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram202_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram206_run (by decide +kernel)

def box19941_29_gram202 : Tree 12 := .split 3 0x74ba43b1b731 4 11 (164328847472839) box19941_29_gram203 box19941_29_gram206
private theorem box19941_29_gram202_checked : box19941_29_gram202.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram190_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram202_run box19941_29_gram202_left_eq box19941_29_gram202_right_eq box19941_29_gram203_checked box19941_29_gram206_checked

def box19941_29_gram190 : Tree 12 := .split 0 0x0 1 11 (74327698933506) box19941_29_gram191 box19941_29_gram202
theorem box19941_29_gram190_checked : box19941_29_gram190.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram2_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram190_run box19941_29_gram190_left_eq box19941_29_gram190_right_eq box19941_29_gram191_checked box19941_29_gram202_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
