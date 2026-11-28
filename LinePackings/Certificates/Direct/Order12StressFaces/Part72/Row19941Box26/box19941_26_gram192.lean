module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.Bounds

/-! # Gram checks for row 19941 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_26_gram192_run : box19941_26_gram2_right.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram2_right :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram2_right

private def box19941_26_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram2_right 0 0 1 11 (72955536047272) false).map Grid.toRows)
private def box19941_26_gram192_left : Option (Grid 12) := box19941_26_gram192_leftRows.map Grid.ofRows
private theorem box19941_26_gram192_left_eq : splitChild? row19941Orientation.signs box19941_26_gram2_right 0 0 1 11 (72955536047272) false = box19941_26_gram192_left := by decide +kernel

private def box19941_26_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram2_right 0 0 1 11 (72955536047272) true).map Grid.toRows)
private def box19941_26_gram192_right : Option (Grid 12) := box19941_26_gram192_rightRows.map Grid.ofRows
private theorem box19941_26_gram192_right_eq : splitChild? row19941Orientation.signs box19941_26_gram2_right 0 0 1 11 (72955536047272) true = box19941_26_gram192_right := by decide +kernel

private theorem box19941_26_gram193_run : box19941_26_gram192_left.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram192_left :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram192_left

private def box19941_26_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram192_left 0 0 3 11 (-163502023937162) false).map Grid.toRows)
private def box19941_26_gram193_left : Option (Grid 12) := box19941_26_gram193_leftRows.map Grid.ofRows
private theorem box19941_26_gram193_left_eq : splitChild? row19941Orientation.signs box19941_26_gram192_left 0 0 3 11 (-163502023937162) false = box19941_26_gram193_left := by decide +kernel

private def box19941_26_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram192_left 0 0 3 11 (-163502023937162) true).map Grid.toRows)
private def box19941_26_gram193_right : Option (Grid 12) := box19941_26_gram193_rightRows.map Grid.ofRows
private theorem box19941_26_gram193_right_eq : splitChild? row19941Orientation.signs box19941_26_gram192_left 0 0 3 11 (-163502023937162) true = box19941_26_gram193_right := by decide +kernel

private def box19941_26_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram193_left.bind (run row19941Orientation.signs 25 0x205454b34372b47142717251425175412130321074bab4a77183425321532130321074ba87b354b381b3215353b143b1b731))).map Grid.toRows)
private def box19941_26_gram194_run0 : Option (Grid 12) := box19941_26_gram194_run0Rows.map Grid.ofRows
private theorem box19941_26_gram194_run0_eq : (box19941_26_gram193_left.bind (run row19941Orientation.signs 25 0x205454b34372b47142717251425175412130321074bab4a77183425321532130321074ba87b354b381b3215353b143b1b731)) = box19941_26_gram194_run0 := by decide +kernel

private theorem box19941_26_gram194_run : box19941_26_gram193_left.bind (run row19941Orientation.signs 25 0x205454b34372b47142717251425175412130321074bab4a77183425321532130321074ba87b354b381b3215353b143b1b731) = box19941_26_gram194_run0 :=
  box19941_26_gram194_run0_eq

def box19941_26_gram194 : Tree 12 := .close 25 0x205454b34372b47142717251425175412130321074bab4a77183425321532130321074ba87b354b381b3215353b143b1b731
private theorem box19941_26_gram194_checked : box19941_26_gram194.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram193_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram194_run (by decide +kernel)

private theorem box19941_26_gram195_run : box19941_26_gram193_right.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram193_right :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram193_right

private def box19941_26_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram193_right 0 0 4 11 (163502023937161) false).map Grid.toRows)
private def box19941_26_gram195_left : Option (Grid 12) := box19941_26_gram195_leftRows.map Grid.ofRows
private theorem box19941_26_gram195_left_eq : splitChild? row19941Orientation.signs box19941_26_gram193_right 0 0 4 11 (163502023937161) false = box19941_26_gram195_left := by decide +kernel

private def box19941_26_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram193_right 0 0 4 11 (163502023937161) true).map Grid.toRows)
private def box19941_26_gram195_right : Option (Grid 12) := box19941_26_gram195_rightRows.map Grid.ofRows
private theorem box19941_26_gram195_right_eq : splitChild? row19941Orientation.signs box19941_26_gram193_right 0 0 4 11 (163502023937161) true = box19941_26_gram195_right := by decide +kernel

private def box19941_26_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram195_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_26_gram196_run0 : Option (Grid 12) := box19941_26_gram196_run0Rows.map Grid.ofRows
private theorem box19941_26_gram196_run0_eq : (box19941_26_gram195_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_26_gram196_run0 := by decide +kernel

private theorem box19941_26_gram196_run : box19941_26_gram195_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_26_gram196_run0 :=
  box19941_26_gram196_run0_eq

private def box19941_26_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram196_run0 0 0 3 11 (-140865401964690) false).map Grid.toRows)
private def box19941_26_gram196_left : Option (Grid 12) := box19941_26_gram196_leftRows.map Grid.ofRows
private theorem box19941_26_gram196_left_eq : splitChild? row19941Orientation.signs box19941_26_gram196_run0 0 0 3 11 (-140865401964690) false = box19941_26_gram196_left := by decide +kernel

private def box19941_26_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram196_run0 0 0 3 11 (-140865401964690) true).map Grid.toRows)
private def box19941_26_gram196_right : Option (Grid 12) := box19941_26_gram196_rightRows.map Grid.ofRows
private theorem box19941_26_gram196_right_eq : splitChild? row19941Orientation.signs box19941_26_gram196_run0 0 0 3 11 (-140865401964690) true = box19941_26_gram196_right := by decide +kernel

private def box19941_26_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram196_left.bind (run row19941Orientation.signs 8 0xb17474b1b7a1b471b74174ba71bab731))).map Grid.toRows)
private def box19941_26_gram197_run0 : Option (Grid 12) := box19941_26_gram197_run0Rows.map Grid.ofRows
private theorem box19941_26_gram197_run0_eq : (box19941_26_gram196_left.bind (run row19941Orientation.signs 8 0xb17474b1b7a1b471b74174ba71bab731)) = box19941_26_gram197_run0 := by decide +kernel

private theorem box19941_26_gram197_run : box19941_26_gram196_left.bind (run row19941Orientation.signs 8 0xb17474b1b7a1b471b74174ba71bab731) = box19941_26_gram197_run0 :=
  box19941_26_gram197_run0_eq

def box19941_26_gram197 : Tree 12 := .close 8 0xb17474b1b7a1b471b74174ba71bab731
private theorem box19941_26_gram197_checked : box19941_26_gram197.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram196_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram197_run (by decide +kernel)

private theorem box19941_26_gram198_run : box19941_26_gram196_right.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram196_right :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram196_right

private def box19941_26_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram196_right 0 0 1 11 (50318914074800) false).map Grid.toRows)
private def box19941_26_gram198_left : Option (Grid 12) := box19941_26_gram198_leftRows.map Grid.ofRows
private theorem box19941_26_gram198_left_eq : splitChild? row19941Orientation.signs box19941_26_gram196_right 0 0 1 11 (50318914074800) false = box19941_26_gram198_left := by decide +kernel

private def box19941_26_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram196_right 0 0 1 11 (50318914074800) true).map Grid.toRows)
private def box19941_26_gram198_right : Option (Grid 12) := box19941_26_gram198_rightRows.map Grid.ofRows
private theorem box19941_26_gram198_right_eq : splitChild? row19941Orientation.signs box19941_26_gram196_right 0 0 1 11 (50318914074800) true = box19941_26_gram198_right := by decide +kernel

private def box19941_26_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram198_left.bind (run row19941Orientation.signs 2 0x74bab731))).map Grid.toRows)
private def box19941_26_gram199_run0 : Option (Grid 12) := box19941_26_gram199_run0Rows.map Grid.ofRows
private theorem box19941_26_gram199_run0_eq : (box19941_26_gram198_left.bind (run row19941Orientation.signs 2 0x74bab731)) = box19941_26_gram199_run0 := by decide +kernel

private theorem box19941_26_gram199_run : box19941_26_gram198_left.bind (run row19941Orientation.signs 2 0x74bab731) = box19941_26_gram199_run0 :=
  box19941_26_gram199_run0_eq

private def box19941_26_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram199_run0 0 0 4 11 (140865401964689) false).map Grid.toRows)
private def box19941_26_gram199_left : Option (Grid 12) := box19941_26_gram199_leftRows.map Grid.ofRows
private theorem box19941_26_gram199_left_eq : splitChild? row19941Orientation.signs box19941_26_gram199_run0 0 0 4 11 (140865401964689) false = box19941_26_gram199_left := by decide +kernel

private def box19941_26_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram199_run0 0 0 4 11 (140865401964689) true).map Grid.toRows)
private def box19941_26_gram199_right : Option (Grid 12) := box19941_26_gram199_rightRows.map Grid.ofRows
private theorem box19941_26_gram199_right_eq : splitChild? row19941Orientation.signs box19941_26_gram199_run0 0 0 4 11 (140865401964689) true = box19941_26_gram199_right := by decide +kernel

private def box19941_26_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram199_left.bind (run row19941Orientation.signs 4 0xb7a1b74171baa1b4))).map Grid.toRows)
private def box19941_26_gram200_run0 : Option (Grid 12) := box19941_26_gram200_run0Rows.map Grid.ofRows
private theorem box19941_26_gram200_run0_eq : (box19941_26_gram199_left.bind (run row19941Orientation.signs 4 0xb7a1b74171baa1b4)) = box19941_26_gram200_run0 := by decide +kernel

private theorem box19941_26_gram200_run : box19941_26_gram199_left.bind (run row19941Orientation.signs 4 0xb7a1b74171baa1b4) = box19941_26_gram200_run0 :=
  box19941_26_gram200_run0_eq

def box19941_26_gram200 : Tree 12 := .close 4 0xb7a1b74171baa1b4
private theorem box19941_26_gram200_checked : box19941_26_gram200.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram199_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram200_run (by decide +kernel)

private def box19941_26_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram199_right.bind (run row19941Orientation.signs 4 0xb7a1b74174baa1b4))).map Grid.toRows)
private def box19941_26_gram201_run0 : Option (Grid 12) := box19941_26_gram201_run0Rows.map Grid.ofRows
private theorem box19941_26_gram201_run0_eq : (box19941_26_gram199_right.bind (run row19941Orientation.signs 4 0xb7a1b74174baa1b4)) = box19941_26_gram201_run0 := by decide +kernel

private theorem box19941_26_gram201_run : box19941_26_gram199_right.bind (run row19941Orientation.signs 4 0xb7a1b74174baa1b4) = box19941_26_gram201_run0 :=
  box19941_26_gram201_run0_eq

def box19941_26_gram201 : Tree 12 := .close 4 0xb7a1b74174baa1b4
private theorem box19941_26_gram201_checked : box19941_26_gram201.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram199_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram201_run (by decide +kernel)

def box19941_26_gram199 : Tree 12 := .split 2 0x74bab731 4 11 (140865401964689) box19941_26_gram200 box19941_26_gram201
private theorem box19941_26_gram199_checked : box19941_26_gram199.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram198_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram199_run box19941_26_gram199_left_eq box19941_26_gram199_right_eq box19941_26_gram200_checked box19941_26_gram201_checked

private def box19941_26_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram198_right.bind (run row19941Orientation.signs 8 0x74b1b7a1b471b74174ba71baa1b4b731))).map Grid.toRows)
private def box19941_26_gram202_run0 : Option (Grid 12) := box19941_26_gram202_run0Rows.map Grid.ofRows
private theorem box19941_26_gram202_run0_eq : (box19941_26_gram198_right.bind (run row19941Orientation.signs 8 0x74b1b7a1b471b74174ba71baa1b4b731)) = box19941_26_gram202_run0 := by decide +kernel

private theorem box19941_26_gram202_run : box19941_26_gram198_right.bind (run row19941Orientation.signs 8 0x74b1b7a1b471b74174ba71baa1b4b731) = box19941_26_gram202_run0 :=
  box19941_26_gram202_run0_eq

def box19941_26_gram202 : Tree 12 := .close 8 0x74b1b7a1b471b74174ba71baa1b4b731
private theorem box19941_26_gram202_checked : box19941_26_gram202.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram198_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram202_run (by decide +kernel)

def box19941_26_gram198 : Tree 12 := .split 0 0x0 1 11 (50318914074800) box19941_26_gram199 box19941_26_gram202
private theorem box19941_26_gram198_checked : box19941_26_gram198.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram196_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram198_run box19941_26_gram198_left_eq box19941_26_gram198_right_eq box19941_26_gram199_checked box19941_26_gram202_checked

def box19941_26_gram196 : Tree 12 := .split 1 0xa1b4 3 11 (-140865401964690) box19941_26_gram197 box19941_26_gram198
private theorem box19941_26_gram196_checked : box19941_26_gram196.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram195_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram196_run box19941_26_gram196_left_eq box19941_26_gram196_right_eq box19941_26_gram197_checked box19941_26_gram198_checked

private def box19941_26_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram195_right.bind (run row19941Orientation.signs 23 0x74b5b47575a4b794b974b78397417541874074ba84b974b9b794b974974174baa5b4a5b154b1b731a1b491b4b1a4))).map Grid.toRows)
private def box19941_26_gram203_run0 : Option (Grid 12) := box19941_26_gram203_run0Rows.map Grid.ofRows
private theorem box19941_26_gram203_run0_eq : (box19941_26_gram195_right.bind (run row19941Orientation.signs 23 0x74b5b47575a4b794b974b78397417541874074ba84b974b9b794b974974174baa5b4a5b154b1b731a1b491b4b1a4)) = box19941_26_gram203_run0 := by decide +kernel

private theorem box19941_26_gram203_run : box19941_26_gram195_right.bind (run row19941Orientation.signs 23 0x74b5b47575a4b794b974b78397417541874074ba84b974b9b794b974974174baa5b4a5b154b1b731a1b491b4b1a4) = box19941_26_gram203_run0 :=
  box19941_26_gram203_run0_eq

def box19941_26_gram203 : Tree 12 := .close 23 0x74b5b47575a4b794b974b78397417541874074ba84b974b9b794b974974174baa5b4a5b154b1b731a1b491b4b1a4
private theorem box19941_26_gram203_checked : box19941_26_gram203.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram195_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram203_run (by decide +kernel)

def box19941_26_gram195 : Tree 12 := .split 0 0x0 4 11 (163502023937161) box19941_26_gram196 box19941_26_gram203
private theorem box19941_26_gram195_checked : box19941_26_gram195.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram193_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram195_run box19941_26_gram195_left_eq box19941_26_gram195_right_eq box19941_26_gram196_checked box19941_26_gram203_checked

def box19941_26_gram193 : Tree 12 := .split 0 0x0 3 11 (-163502023937162) box19941_26_gram194 box19941_26_gram195
private theorem box19941_26_gram193_checked : box19941_26_gram193.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram192_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram193_run box19941_26_gram193_left_eq box19941_26_gram193_right_eq box19941_26_gram194_checked box19941_26_gram195_checked

private def box19941_26_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram192_right.bind (run row19941Orientation.signs 3 0x74bab051b731))).map Grid.toRows)
private def box19941_26_gram204_run0 : Option (Grid 12) := box19941_26_gram204_run0Rows.map Grid.ofRows
private theorem box19941_26_gram204_run0_eq : (box19941_26_gram192_right.bind (run row19941Orientation.signs 3 0x74bab051b731)) = box19941_26_gram204_run0 := by decide +kernel

private theorem box19941_26_gram204_run : box19941_26_gram192_right.bind (run row19941Orientation.signs 3 0x74bab051b731) = box19941_26_gram204_run0 :=
  box19941_26_gram204_run0_eq

private def box19941_26_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram204_run0 0 0 4 11 (163502023937161) false).map Grid.toRows)
private def box19941_26_gram204_left : Option (Grid 12) := box19941_26_gram204_leftRows.map Grid.ofRows
private theorem box19941_26_gram204_left_eq : splitChild? row19941Orientation.signs box19941_26_gram204_run0 0 0 4 11 (163502023937161) false = box19941_26_gram204_left := by decide +kernel

private def box19941_26_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram204_run0 0 0 4 11 (163502023937161) true).map Grid.toRows)
private def box19941_26_gram204_right : Option (Grid 12) := box19941_26_gram204_rightRows.map Grid.ofRows
private theorem box19941_26_gram204_right_eq : splitChild? row19941Orientation.signs box19941_26_gram204_run0 0 0 4 11 (163502023937161) true = box19941_26_gram204_right := by decide +kernel

private def box19941_26_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram204_left.bind (run row19941Orientation.signs 12 0x84b964a797b4b97472536571b741754174bab74174ba54b1))).map Grid.toRows)
private def box19941_26_gram205_run0 : Option (Grid 12) := box19941_26_gram205_run0Rows.map Grid.ofRows
private theorem box19941_26_gram205_run0_eq : (box19941_26_gram204_left.bind (run row19941Orientation.signs 12 0x84b964a797b4b97472536571b741754174bab74174ba54b1)) = box19941_26_gram205_run0 := by decide +kernel

private theorem box19941_26_gram205_run : box19941_26_gram204_left.bind (run row19941Orientation.signs 12 0x84b964a797b4b97472536571b741754174bab74174ba54b1) = box19941_26_gram205_run0 :=
  box19941_26_gram205_run0_eq

private def box19941_26_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram205_run0 0 0 3 11 (-156896036990588) false).map Grid.toRows)
private def box19941_26_gram205_left : Option (Grid 12) := box19941_26_gram205_leftRows.map Grid.ofRows
private theorem box19941_26_gram205_left_eq : splitChild? row19941Orientation.signs box19941_26_gram205_run0 0 0 3 11 (-156896036990588) false = box19941_26_gram205_left := by decide +kernel

private def box19941_26_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram205_run0 0 0 3 11 (-156896036990588) true).map Grid.toRows)
private def box19941_26_gram205_right : Option (Grid 12) := box19941_26_gram205_rightRows.map Grid.ofRows
private theorem box19941_26_gram205_right_eq : splitChild? row19941Orientation.signs box19941_26_gram205_run0 0 0 3 11 (-156896036990588) true = box19941_26_gram205_right := by decide +kernel

private def box19941_26_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram205_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_26_gram206_run0 : Option (Grid 12) := box19941_26_gram206_run0Rows.map Grid.ofRows
private theorem box19941_26_gram206_run0_eq : (box19941_26_gram205_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_26_gram206_run0 := by decide +kernel

private theorem box19941_26_gram206_run : box19941_26_gram205_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_26_gram206_run0 :=
  box19941_26_gram206_run0_eq

def box19941_26_gram206 : Tree 12 := .close 1 0xb031
private theorem box19941_26_gram206_checked : box19941_26_gram206.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram205_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram206_run (by decide +kernel)

private def box19941_26_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram205_right.bind (run row19941Orientation.signs 32 0x7291926172619721719091809740713021306120321061b921967094917480739062615260526532639160819761926172615021213061209310321061b960b9b6a721967094a67491749074807390626152653292b18691708160819761612064b961b960b963b8b6a7b265a674907480739062b6918691648170819271904186a761949174615265328471874163b89184b674a6748174a8b3b0738471874064b9a3b77084b67487b381b3))).map Grid.toRows)
private def box19941_26_gram207_run0 : Option (Grid 12) := box19941_26_gram207_run0Rows.map Grid.ofRows
private theorem box19941_26_gram207_run0_eq : (box19941_26_gram205_right.bind (run row19941Orientation.signs 32 0x7291926172619721719091809740713021306120321061b921967094917480739062615260526532639160819761926172615021213061209310321061b960b9b6a721967094a67491749074807390626152653292b18691708160819761612064b961b960b963b8b6a7b265a674907480739062b6918691648170819271904186a761949174615265328471874163b89184b674a6748174a8b3b0738471874064b9a3b77084b67487b381b3)) = box19941_26_gram207_run0 := by decide +kernel

private def box19941_26_gram207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram207_run0.bind (run row19941Orientation.signs 32 0x7291926172619721719091809740713021306120321061b921967094917480739062615260526532639160819761926172615021213061209310321061b960b9b6a721967094a67491749074807390626152653292b18691708160819761612064b961b960b963b8b6a7b265))).map Grid.toRows)
private def box19941_26_gram207_run32 : Option (Grid 12) := box19941_26_gram207_run32Rows.map Grid.ofRows
private theorem box19941_26_gram207_run32_eq : (box19941_26_gram207_run0.bind (run row19941Orientation.signs 32 0x7291926172619721719091809740713021306120321061b921967094917480739062615260526532639160819761926172615021213061209310321061b960b9b6a721967094a67491749074807390626152653292b18691708160819761612064b961b960b963b8b6a7b265)) = box19941_26_gram207_run32 := by decide +kernel

private def box19941_26_gram207_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram207_run32.bind (run row19941Orientation.signs 22 0x7291926172619721719091809740713021306120321061b92196709491748073906261526052653263916081))).map Grid.toRows)
private def box19941_26_gram207_run64 : Option (Grid 12) := box19941_26_gram207_run64Rows.map Grid.ofRows
private theorem box19941_26_gram207_run64_eq : (box19941_26_gram207_run32.bind (run row19941Orientation.signs 22 0x7291926172619721719091809740713021306120321061b92196709491748073906261526052653263916081)) = box19941_26_gram207_run64 := by decide +kernel

private theorem box19941_26_gram207_run : box19941_26_gram205_right.bind (run row19941Orientation.signs 86 0x7291926172619721719091809740713021306120321061b921967094917480739062615260526532639160819761926172615021213061209310321061b960b9b6a721967094a67491749074807390626152653292b18691708160819761612064b961b960b963b8b6a7b265a674907480739062b6918691648170819271904186a761949174615265328471874163b89184b674a6748174a8b3b0738471874064b9a3b77084b67487b381b3) = box19941_26_gram207_run64 :=
  run_from_eq row19941Orientation.signs 32 54 0x7291926172619721719091809740713021306120321061b921967094917480739062615260526532639160819761926172615021213061209310321061b960b9b6a721967094a67491749074807390626152653292b18691708160819761612064b961b960b963b8b6a7b265a674907480739062b6918691648170819271904186a761949174615265328471874163b89184b674a6748174a8b3b0738471874064b9a3b77084b67487b381b3 box19941_26_gram207_run0_eq (run_from_eq row19941Orientation.signs 32 22 0x7291926172619721719091809740713021306120321061b921967094917480739062615260526532639160819761926172615021213061209310321061b960b9b6a721967094a67491749074807390626152653292b18691708160819761612064b961b960b963b8b6a7b265 box19941_26_gram207_run32_eq (box19941_26_gram207_run64_eq))

def box19941_26_gram207 : Tree 12 := .close 86 0x7291926172619721719091809740713021306120321061b921967094917480739062615260526532639160819761926172615021213061209310321061b960b9b6a721967094a67491749074807390626152653292b18691708160819761612064b961b960b963b8b6a7b265a674907480739062b6918691648170819271904186a761949174615265328471874163b89184b674a6748174a8b3b0738471874064b9a3b77084b67487b381b3
private theorem box19941_26_gram207_checked : box19941_26_gram207.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram205_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram207_run (by decide +kernel)

def box19941_26_gram205 : Tree 12 := .split 12 0x84b964a797b4b97472536571b741754174bab74174ba54b1 3 11 (-156896036990588) box19941_26_gram206 box19941_26_gram207
private theorem box19941_26_gram205_checked : box19941_26_gram205.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram204_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram205_run box19941_26_gram205_left_eq box19941_26_gram205_right_eq box19941_26_gram206_checked box19941_26_gram207_checked

private def box19941_26_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram204_right.bind (run row19941Orientation.signs 4 0x71baa1b4b794b974))).map Grid.toRows)
private def box19941_26_gram208_run0 : Option (Grid 12) := box19941_26_gram208_run0Rows.map Grid.ofRows
private theorem box19941_26_gram208_run0_eq : (box19941_26_gram204_right.bind (run row19941Orientation.signs 4 0x71baa1b4b794b974)) = box19941_26_gram208_run0 := by decide +kernel

private theorem box19941_26_gram208_run : box19941_26_gram204_right.bind (run row19941Orientation.signs 4 0x71baa1b4b794b974) = box19941_26_gram208_run0 :=
  box19941_26_gram208_run0_eq

def box19941_26_gram208 : Tree 12 := .close 4 0x71baa1b4b794b974
private theorem box19941_26_gram208_checked : box19941_26_gram208.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram204_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram208_run (by decide +kernel)

def box19941_26_gram204 : Tree 12 := .split 3 0x74bab051b731 4 11 (163502023937161) box19941_26_gram205 box19941_26_gram208
private theorem box19941_26_gram204_checked : box19941_26_gram204.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram192_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram204_run box19941_26_gram204_left_eq box19941_26_gram204_right_eq box19941_26_gram205_checked box19941_26_gram208_checked

def box19941_26_gram192 : Tree 12 := .split 0 0x0 1 11 (72955536047272) box19941_26_gram193 box19941_26_gram204
theorem box19941_26_gram192_checked : box19941_26_gram192.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram2_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram192_run box19941_26_gram192_left_eq box19941_26_gram192_right_eq box19941_26_gram193_checked box19941_26_gram204_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
