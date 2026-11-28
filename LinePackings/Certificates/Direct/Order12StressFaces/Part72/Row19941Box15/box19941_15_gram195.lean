module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box15.Bounds

/-! # Gram checks for row 19941 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_15_gram195_run : box19941_15_gram137_right.bind (run row19941Orientation.signs 0 0x0) = box19941_15_gram137_right :=
  run_from_zero row19941Orientation.signs 0 box19941_15_gram137_right

private def box19941_15_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram137_right 0 0 1 11 (67952274218334) false).map Grid.toRows)
private def box19941_15_gram195_left : Option (Grid 12) := box19941_15_gram195_leftRows.map Grid.ofRows
private theorem box19941_15_gram195_left_eq : splitChild? row19941Orientation.signs box19941_15_gram137_right 0 0 1 11 (67952274218334) false = box19941_15_gram195_left := by decide +kernel

private def box19941_15_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram137_right 0 0 1 11 (67952274218334) true).map Grid.toRows)
private def box19941_15_gram195_right : Option (Grid 12) := box19941_15_gram195_rightRows.map Grid.ofRows
private theorem box19941_15_gram195_right_eq : splitChild? row19941Orientation.signs box19941_15_gram137_right 0 0 1 11 (67952274218334) true = box19941_15_gram195_right := by decide +kernel

private theorem box19941_15_gram196_run : box19941_15_gram195_left.bind (run row19941Orientation.signs 0 0x0) = box19941_15_gram195_left :=
  run_from_zero row19941Orientation.signs 0 box19941_15_gram195_left

private def box19941_15_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram195_left 0 0 4 11 (160479671668762) false).map Grid.toRows)
private def box19941_15_gram196_left : Option (Grid 12) := box19941_15_gram196_leftRows.map Grid.ofRows
private theorem box19941_15_gram196_left_eq : splitChild? row19941Orientation.signs box19941_15_gram195_left 0 0 4 11 (160479671668762) false = box19941_15_gram196_left := by decide +kernel

private def box19941_15_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram195_left 0 0 4 11 (160479671668762) true).map Grid.toRows)
private def box19941_15_gram196_right : Option (Grid 12) := box19941_15_gram196_rightRows.map Grid.ofRows
private theorem box19941_15_gram196_right_eq : splitChild? row19941Orientation.signs box19941_15_gram195_left 0 0 4 11 (160479671668762) true = box19941_15_gram196_right := by decide +kernel

private theorem box19941_15_gram197_run : box19941_15_gram196_left.bind (run row19941Orientation.signs 0 0x0) = box19941_15_gram196_left :=
  run_from_zero row19941Orientation.signs 0 box19941_15_gram196_left

private def box19941_15_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram196_left 0 0 3 11 (-68566874067010) false).map Grid.toRows)
private def box19941_15_gram197_left : Option (Grid 12) := box19941_15_gram197_leftRows.map Grid.ofRows
private theorem box19941_15_gram197_left_eq : splitChild? row19941Orientation.signs box19941_15_gram196_left 0 0 3 11 (-68566874067010) false = box19941_15_gram197_left := by decide +kernel

private def box19941_15_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram196_left 0 0 3 11 (-68566874067010) true).map Grid.toRows)
private def box19941_15_gram197_right : Option (Grid 12) := box19941_15_gram197_rightRows.map Grid.ofRows
private theorem box19941_15_gram197_right_eq : splitChild? row19941Orientation.signs box19941_15_gram196_left 0 0 3 11 (-68566874067010) true = box19941_15_gram197_right := by decide +kernel

private theorem box19941_15_gram198_run : box19941_15_gram197_left.bind (run row19941Orientation.signs 0 0x0) = box19941_15_gram197_left :=
  run_from_zero row19941Orientation.signs 0 box19941_15_gram197_left

private def box19941_15_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram197_left 0 0 1 11 (44820424855727) false).map Grid.toRows)
private def box19941_15_gram198_left : Option (Grid 12) := box19941_15_gram198_leftRows.map Grid.ofRows
private theorem box19941_15_gram198_left_eq : splitChild? row19941Orientation.signs box19941_15_gram197_left 0 0 1 11 (44820424855727) false = box19941_15_gram198_left := by decide +kernel

private def box19941_15_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram197_left 0 0 1 11 (44820424855727) true).map Grid.toRows)
private def box19941_15_gram198_right : Option (Grid 12) := box19941_15_gram198_rightRows.map Grid.ofRows
private theorem box19941_15_gram198_right_eq : splitChild? row19941Orientation.signs box19941_15_gram197_left 0 0 1 11 (44820424855727) true = box19941_15_gram198_right := by decide +kernel

private def box19941_15_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram198_left.bind (run row19941Orientation.signs 17 0x43b554b3b453b3105310431043b5b052504143b0b310b210b05254b140b1b231b031))).map Grid.toRows)
private def box19941_15_gram199_run0 : Option (Grid 12) := box19941_15_gram199_run0Rows.map Grid.ofRows
private theorem box19941_15_gram199_run0_eq : (box19941_15_gram198_left.bind (run row19941Orientation.signs 17 0x43b554b3b453b3105310431043b5b052504143b0b310b210b05254b140b1b231b031)) = box19941_15_gram199_run0 := by decide +kernel

private theorem box19941_15_gram199_run : box19941_15_gram198_left.bind (run row19941Orientation.signs 17 0x43b554b3b453b3105310431043b5b052504143b0b310b210b05254b140b1b231b031) = box19941_15_gram199_run0 :=
  box19941_15_gram199_run0_eq

def box19941_15_gram199 : Tree 12 := .close 17 0x43b554b3b453b3105310431043b5b052504143b0b310b210b05254b140b1b231b031
private theorem box19941_15_gram199_checked : box19941_15_gram199.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram198_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram199_run (by decide +kernel)

private def box19941_15_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram198_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_15_gram200_run0 : Option (Grid 12) := box19941_15_gram200_run0Rows.map Grid.ofRows
private theorem box19941_15_gram200_run0_eq : (box19941_15_gram198_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_15_gram200_run0 := by decide +kernel

private theorem box19941_15_gram200_run : box19941_15_gram198_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_15_gram200_run0 :=
  box19941_15_gram200_run0_eq

private def box19941_15_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram200_run0 0 0 4 11 (137347822306155) false).map Grid.toRows)
private def box19941_15_gram200_left : Option (Grid 12) := box19941_15_gram200_leftRows.map Grid.ofRows
private theorem box19941_15_gram200_left_eq : splitChild? row19941Orientation.signs box19941_15_gram200_run0 0 0 4 11 (137347822306155) false = box19941_15_gram200_left := by decide +kernel

private def box19941_15_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram200_run0 0 0 4 11 (137347822306155) true).map Grid.toRows)
private def box19941_15_gram200_right : Option (Grid 12) := box19941_15_gram200_rightRows.map Grid.ofRows
private theorem box19941_15_gram200_right_eq : splitChild? row19941Orientation.signs box19941_15_gram200_run0 0 0 4 11 (137347822306155) true = box19941_15_gram200_right := by decide +kernel

private def box19941_15_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram200_left.bind (run row19941Orientation.signs 5 0x10b3b07370b1b7a1a1b4))).map Grid.toRows)
private def box19941_15_gram201_run0 : Option (Grid 12) := box19941_15_gram201_run0Rows.map Grid.ofRows
private theorem box19941_15_gram201_run0_eq : (box19941_15_gram200_left.bind (run row19941Orientation.signs 5 0x10b3b07370b1b7a1a1b4)) = box19941_15_gram201_run0 := by decide +kernel

private theorem box19941_15_gram201_run : box19941_15_gram200_left.bind (run row19941Orientation.signs 5 0x10b3b07370b1b7a1a1b4) = box19941_15_gram201_run0 :=
  box19941_15_gram201_run0_eq

def box19941_15_gram201 : Tree 12 := .close 5 0x10b3b07370b1b7a1a1b4
private theorem box19941_15_gram201_checked : box19941_15_gram201.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram200_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram201_run (by decide +kernel)

private def box19941_15_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram200_right.bind (run row19941Orientation.signs 5 0x10b3b07370b1b7a1a1b4))).map Grid.toRows)
private def box19941_15_gram202_run0 : Option (Grid 12) := box19941_15_gram202_run0Rows.map Grid.ofRows
private theorem box19941_15_gram202_run0_eq : (box19941_15_gram200_right.bind (run row19941Orientation.signs 5 0x10b3b07370b1b7a1a1b4)) = box19941_15_gram202_run0 := by decide +kernel

private theorem box19941_15_gram202_run : box19941_15_gram200_right.bind (run row19941Orientation.signs 5 0x10b3b07370b1b7a1a1b4) = box19941_15_gram202_run0 :=
  box19941_15_gram202_run0_eq

def box19941_15_gram202 : Tree 12 := .close 5 0x10b3b07370b1b7a1a1b4
private theorem box19941_15_gram202_checked : box19941_15_gram202.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram200_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram202_run (by decide +kernel)

def box19941_15_gram200 : Tree 12 := .split 1 0xb051 4 11 (137347822306155) box19941_15_gram201 box19941_15_gram202
private theorem box19941_15_gram200_checked : box19941_15_gram200.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram198_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram200_run box19941_15_gram200_left_eq box19941_15_gram200_right_eq box19941_15_gram201_checked box19941_15_gram202_checked

def box19941_15_gram198 : Tree 12 := .split 0 0x0 1 11 (44820424855727) box19941_15_gram199 box19941_15_gram200
private theorem box19941_15_gram198_checked : box19941_15_gram198.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram197_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram198_run box19941_15_gram198_left_eq box19941_15_gram198_right_eq box19941_15_gram199_checked box19941_15_gram200_checked

private def box19941_15_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram197_right.bind (run row19941Orientation.signs 2 0xb352b231))).map Grid.toRows)
private def box19941_15_gram203_run0 : Option (Grid 12) := box19941_15_gram203_run0Rows.map Grid.ofRows
private theorem box19941_15_gram203_run0_eq : (box19941_15_gram197_right.bind (run row19941Orientation.signs 2 0xb352b231)) = box19941_15_gram203_run0 := by decide +kernel

private theorem box19941_15_gram203_run : box19941_15_gram197_right.bind (run row19941Orientation.signs 2 0xb352b231) = box19941_15_gram203_run0 :=
  box19941_15_gram203_run0_eq

def box19941_15_gram203 : Tree 12 := .close 2 0xb352b231
private theorem box19941_15_gram203_checked : box19941_15_gram203.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram197_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram203_run (by decide +kernel)

def box19941_15_gram197 : Tree 12 := .split 0 0x0 3 11 (-68566874067010) box19941_15_gram198 box19941_15_gram203
private theorem box19941_15_gram197_checked : box19941_15_gram197.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram196_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram197_run box19941_15_gram197_left_eq box19941_15_gram197_right_eq box19941_15_gram198_checked box19941_15_gram203_checked

private def box19941_15_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram196_right.bind (run row19941Orientation.signs 3 0xb1a454b1b041))).map Grid.toRows)
private def box19941_15_gram204_run0 : Option (Grid 12) := box19941_15_gram204_run0Rows.map Grid.ofRows
private theorem box19941_15_gram204_run0_eq : (box19941_15_gram196_right.bind (run row19941Orientation.signs 3 0xb1a454b1b041)) = box19941_15_gram204_run0 := by decide +kernel

private theorem box19941_15_gram204_run : box19941_15_gram196_right.bind (run row19941Orientation.signs 3 0xb1a454b1b041) = box19941_15_gram204_run0 :=
  box19941_15_gram204_run0_eq

private def box19941_15_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram204_run0 0 0 3 11 (-69373025028905) false).map Grid.toRows)
private def box19941_15_gram204_left : Option (Grid 12) := box19941_15_gram204_leftRows.map Grid.ofRows
private theorem box19941_15_gram204_left_eq : splitChild? row19941Orientation.signs box19941_15_gram204_run0 0 0 3 11 (-69373025028905) false = box19941_15_gram204_left := by decide +kernel

private def box19941_15_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram204_run0 0 0 3 11 (-69373025028905) true).map Grid.toRows)
private def box19941_15_gram204_right : Option (Grid 12) := box19941_15_gram204_rightRows.map Grid.ofRows
private theorem box19941_15_gram204_right_eq : splitChild? row19941Orientation.signs box19941_15_gram204_run0 0 0 3 11 (-69373025028905) true = box19941_15_gram204_right := by decide +kernel

private theorem box19941_15_gram205_run : box19941_15_gram204_left.bind (run row19941Orientation.signs 0 0x0) = box19941_15_gram204_left :=
  run_from_zero row19941Orientation.signs 0 box19941_15_gram204_left

private def box19941_15_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram204_left 0 0 4 11 (183611521031369) false).map Grid.toRows)
private def box19941_15_gram205_left : Option (Grid 12) := box19941_15_gram205_leftRows.map Grid.ofRows
private theorem box19941_15_gram205_left_eq : splitChild? row19941Orientation.signs box19941_15_gram204_left 0 0 4 11 (183611521031369) false = box19941_15_gram205_left := by decide +kernel

private def box19941_15_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram204_left 0 0 4 11 (183611521031369) true).map Grid.toRows)
private def box19941_15_gram205_right : Option (Grid 12) := box19941_15_gram205_rightRows.map Grid.ofRows
private theorem box19941_15_gram205_right_eq : splitChild? row19941Orientation.signs box19941_15_gram204_left 0 0 4 11 (183611521031369) true = box19941_15_gram205_right := by decide +kernel

private def box19941_15_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram205_left.bind (run row19941Orientation.signs 13 0xb47575b4b7a454b174b5b17575b4745175ba74bab7a1a5b4a1b4))).map Grid.toRows)
private def box19941_15_gram206_run0 : Option (Grid 12) := box19941_15_gram206_run0Rows.map Grid.ofRows
private theorem box19941_15_gram206_run0_eq : (box19941_15_gram205_left.bind (run row19941Orientation.signs 13 0xb47575b4b7a454b174b5b17575b4745175ba74bab7a1a5b4a1b4)) = box19941_15_gram206_run0 := by decide +kernel

private theorem box19941_15_gram206_run : box19941_15_gram205_left.bind (run row19941Orientation.signs 13 0xb47575b4b7a454b174b5b17575b4745175ba74bab7a1a5b4a1b4) = box19941_15_gram206_run0 :=
  box19941_15_gram206_run0_eq

def box19941_15_gram206 : Tree 12 := .close 13 0xb47575b4b7a454b174b5b17575b4745175ba74bab7a1a5b4a1b4
private theorem box19941_15_gram206_checked : box19941_15_gram206.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram205_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram206_run (by decide +kernel)

private def box19941_15_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram205_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_15_gram207_run0 : Option (Grid 12) := box19941_15_gram207_run0Rows.map Grid.ofRows
private theorem box19941_15_gram207_run0_eq : (box19941_15_gram205_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_15_gram207_run0 := by decide +kernel

private theorem box19941_15_gram207_run : box19941_15_gram205_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_15_gram207_run0 :=
  box19941_15_gram207_run0_eq

def box19941_15_gram207 : Tree 12 := .close 1 0xb084
private theorem box19941_15_gram207_checked : box19941_15_gram207.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram205_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram207_run (by decide +kernel)

def box19941_15_gram205 : Tree 12 := .split 0 0x0 4 11 (183611521031369) box19941_15_gram206 box19941_15_gram207
private theorem box19941_15_gram205_checked : box19941_15_gram205.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram204_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram205_run box19941_15_gram205_left_eq box19941_15_gram205_right_eq box19941_15_gram206_checked box19941_15_gram207_checked

private def box19941_15_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram204_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_15_gram208_run0 : Option (Grid 12) := box19941_15_gram208_run0Rows.map Grid.ofRows
private theorem box19941_15_gram208_run0_eq : (box19941_15_gram204_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_15_gram208_run0 := by decide +kernel

private theorem box19941_15_gram208_run : box19941_15_gram204_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_15_gram208_run0 :=
  box19941_15_gram208_run0_eq

def box19941_15_gram208 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_15_gram208_checked : box19941_15_gram208.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram204_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram208_run (by decide +kernel)

def box19941_15_gram204 : Tree 12 := .split 3 0xb1a454b1b041 3 11 (-69373025028905) box19941_15_gram205 box19941_15_gram208
private theorem box19941_15_gram204_checked : box19941_15_gram204.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram196_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram204_run box19941_15_gram204_left_eq box19941_15_gram204_right_eq box19941_15_gram205_checked box19941_15_gram208_checked

def box19941_15_gram196 : Tree 12 := .split 0 0x0 4 11 (160479671668762) box19941_15_gram197 box19941_15_gram204
private theorem box19941_15_gram196_checked : box19941_15_gram196.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram195_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram196_run box19941_15_gram196_left_eq box19941_15_gram196_right_eq box19941_15_gram197_checked box19941_15_gram204_checked

private theorem box19941_15_gram209_run : box19941_15_gram195_right.bind (run row19941Orientation.signs 0 0x0) = box19941_15_gram195_right :=
  run_from_zero row19941Orientation.signs 0 box19941_15_gram195_right

private def box19941_15_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram195_right 0 0 3 11 (-67952274218334) false).map Grid.toRows)
private def box19941_15_gram209_left : Option (Grid 12) := box19941_15_gram209_leftRows.map Grid.ofRows
private theorem box19941_15_gram209_left_eq : splitChild? row19941Orientation.signs box19941_15_gram195_right 0 0 3 11 (-67952274218334) false = box19941_15_gram209_left := by decide +kernel

private def box19941_15_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram195_right 0 0 3 11 (-67952274218334) true).map Grid.toRows)
private def box19941_15_gram209_right : Option (Grid 12) := box19941_15_gram209_rightRows.map Grid.ofRows
private theorem box19941_15_gram209_right_eq : splitChild? row19941Orientation.signs box19941_15_gram195_right 0 0 3 11 (-67952274218334) true = box19941_15_gram209_right := by decide +kernel

private theorem box19941_15_gram210_run : box19941_15_gram209_left.bind (run row19941Orientation.signs 0 0x0) = box19941_15_gram209_left :=
  run_from_zero row19941Orientation.signs 0 box19941_15_gram209_left

private def box19941_15_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram209_left 0 0 4 11 (160479671668762) false).map Grid.toRows)
private def box19941_15_gram210_left : Option (Grid 12) := box19941_15_gram210_leftRows.map Grid.ofRows
private theorem box19941_15_gram210_left_eq : splitChild? row19941Orientation.signs box19941_15_gram209_left 0 0 4 11 (160479671668762) false = box19941_15_gram210_left := by decide +kernel

private def box19941_15_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram209_left 0 0 4 11 (160479671668762) true).map Grid.toRows)
private def box19941_15_gram210_right : Option (Grid 12) := box19941_15_gram210_rightRows.map Grid.ofRows
private theorem box19941_15_gram210_right_eq : splitChild? row19941Orientation.signs box19941_15_gram209_left 0 0 4 11 (160479671668762) true = box19941_15_gram210_right := by decide +kernel

private theorem box19941_15_gram211_run : box19941_15_gram210_left.bind (run row19941Orientation.signs 0 0x0) = box19941_15_gram210_left :=
  run_from_zero row19941Orientation.signs 0 box19941_15_gram210_left

private def box19941_15_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram210_left 0 0 1 11 (91084123580941) false).map Grid.toRows)
private def box19941_15_gram211_left : Option (Grid 12) := box19941_15_gram211_leftRows.map Grid.ofRows
private theorem box19941_15_gram211_left_eq : splitChild? row19941Orientation.signs box19941_15_gram210_left 0 0 1 11 (91084123580941) false = box19941_15_gram211_left := by decide +kernel

private def box19941_15_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram210_left 0 0 1 11 (91084123580941) true).map Grid.toRows)
private def box19941_15_gram211_right : Option (Grid 12) := box19941_15_gram211_rightRows.map Grid.ofRows
private theorem box19941_15_gram211_right_eq : splitChild? row19941Orientation.signs box19941_15_gram210_left 0 0 1 11 (91084123580941) true = box19941_15_gram211_right := by decide +kernel

private def box19941_15_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram211_left.bind (run row19941Orientation.signs 2 0xa1b4b251))).map Grid.toRows)
private def box19941_15_gram212_run0 : Option (Grid 12) := box19941_15_gram212_run0Rows.map Grid.ofRows
private theorem box19941_15_gram212_run0_eq : (box19941_15_gram211_left.bind (run row19941Orientation.signs 2 0xa1b4b251)) = box19941_15_gram212_run0 := by decide +kernel

private theorem box19941_15_gram212_run : box19941_15_gram211_left.bind (run row19941Orientation.signs 2 0xa1b4b251) = box19941_15_gram212_run0 :=
  box19941_15_gram212_run0_eq

private def box19941_15_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram212_run0 0 0 3 11 (-91084123580941) false).map Grid.toRows)
private def box19941_15_gram212_left : Option (Grid 12) := box19941_15_gram212_leftRows.map Grid.ofRows
private theorem box19941_15_gram212_left_eq : splitChild? row19941Orientation.signs box19941_15_gram212_run0 0 0 3 11 (-91084123580941) false = box19941_15_gram212_left := by decide +kernel

private def box19941_15_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram212_run0 0 0 3 11 (-91084123580941) true).map Grid.toRows)
private def box19941_15_gram212_right : Option (Grid 12) := box19941_15_gram212_rightRows.map Grid.ofRows
private theorem box19941_15_gram212_right_eq : splitChild? row19941Orientation.signs box19941_15_gram212_run0 0 0 3 11 (-91084123580941) true = box19941_15_gram212_right := by decide +kernel

private def box19941_15_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram212_left.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174bab731))).map Grid.toRows)
private def box19941_15_gram213_run0 : Option (Grid 12) := box19941_15_gram213_run0Rows.map Grid.ofRows
private theorem box19941_15_gram213_run0_eq : (box19941_15_gram212_left.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174bab731)) = box19941_15_gram213_run0 := by decide +kernel

private theorem box19941_15_gram213_run : box19941_15_gram212_left.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174bab731) = box19941_15_gram213_run0 :=
  box19941_15_gram213_run0_eq

def box19941_15_gram213 : Tree 12 := .close 6 0xb7a474b1b7a1b74174bab731
private theorem box19941_15_gram213_checked : box19941_15_gram213.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram212_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram213_run (by decide +kernel)

private def box19941_15_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram212_right.bind (run row19941Orientation.signs 3 0x21b3b253b231))).map Grid.toRows)
private def box19941_15_gram214_run0 : Option (Grid 12) := box19941_15_gram214_run0Rows.map Grid.ofRows
private theorem box19941_15_gram214_run0_eq : (box19941_15_gram212_right.bind (run row19941Orientation.signs 3 0x21b3b253b231)) = box19941_15_gram214_run0 := by decide +kernel

private theorem box19941_15_gram214_run : box19941_15_gram212_right.bind (run row19941Orientation.signs 3 0x21b3b253b231) = box19941_15_gram214_run0 :=
  box19941_15_gram214_run0_eq

def box19941_15_gram214 : Tree 12 := .close 3 0x21b3b253b231
private theorem box19941_15_gram214_checked : box19941_15_gram214.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram212_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram214_run (by decide +kernel)

def box19941_15_gram212 : Tree 12 := .split 2 0xa1b4b251 3 11 (-91084123580941) box19941_15_gram213 box19941_15_gram214
private theorem box19941_15_gram212_checked : box19941_15_gram212.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram211_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram212_run box19941_15_gram212_left_eq box19941_15_gram212_right_eq box19941_15_gram213_checked box19941_15_gram214_checked

private def box19941_15_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram211_right.bind (run row19941Orientation.signs 17 0xb471b74174ba71baa1b7b4a7b7a4b74174ba71bab7a1b74174bab74174baa1b4b731))).map Grid.toRows)
private def box19941_15_gram215_run0 : Option (Grid 12) := box19941_15_gram215_run0Rows.map Grid.ofRows
private theorem box19941_15_gram215_run0_eq : (box19941_15_gram211_right.bind (run row19941Orientation.signs 17 0xb471b74174ba71baa1b7b4a7b7a4b74174ba71bab7a1b74174bab74174baa1b4b731)) = box19941_15_gram215_run0 := by decide +kernel

private theorem box19941_15_gram215_run : box19941_15_gram211_right.bind (run row19941Orientation.signs 17 0xb471b74174ba71baa1b7b4a7b7a4b74174ba71bab7a1b74174bab74174baa1b4b731) = box19941_15_gram215_run0 :=
  box19941_15_gram215_run0_eq

def box19941_15_gram215 : Tree 12 := .close 17 0xb471b74174ba71baa1b7b4a7b7a4b74174ba71bab7a1b74174bab74174baa1b4b731
private theorem box19941_15_gram215_checked : box19941_15_gram215.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram211_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram215_run (by decide +kernel)

def box19941_15_gram211 : Tree 12 := .split 0 0x0 1 11 (91084123580941) box19941_15_gram212 box19941_15_gram215
private theorem box19941_15_gram211_checked : box19941_15_gram211.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram210_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram211_run box19941_15_gram211_left_eq box19941_15_gram211_right_eq box19941_15_gram212_checked box19941_15_gram215_checked

private def box19941_15_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram210_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_15_gram216_run0 : Option (Grid 12) := box19941_15_gram216_run0Rows.map Grid.ofRows
private theorem box19941_15_gram216_run0_eq : (box19941_15_gram210_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_15_gram216_run0 := by decide +kernel

private theorem box19941_15_gram216_run : box19941_15_gram210_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_15_gram216_run0 :=
  box19941_15_gram216_run0_eq

private def box19941_15_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram216_run0 0 0 1 11 (91084123580941) false).map Grid.toRows)
private def box19941_15_gram216_left : Option (Grid 12) := box19941_15_gram216_leftRows.map Grid.ofRows
private theorem box19941_15_gram216_left_eq : splitChild? row19941Orientation.signs box19941_15_gram216_run0 0 0 1 11 (91084123580941) false = box19941_15_gram216_left := by decide +kernel

private def box19941_15_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram216_run0 0 0 1 11 (91084123580941) true).map Grid.toRows)
private def box19941_15_gram216_right : Option (Grid 12) := box19941_15_gram216_rightRows.map Grid.ofRows
private theorem box19941_15_gram216_right_eq : splitChild? row19941Orientation.signs box19941_15_gram216_run0 0 0 1 11 (91084123580941) true = box19941_15_gram216_right := by decide +kernel

private def box19941_15_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram216_left.bind (run row19941Orientation.signs 5 0x84b0a1b454b1b251b051))).map Grid.toRows)
private def box19941_15_gram217_run0 : Option (Grid 12) := box19941_15_gram217_run0Rows.map Grid.ofRows
private theorem box19941_15_gram217_run0_eq : (box19941_15_gram216_left.bind (run row19941Orientation.signs 5 0x84b0a1b454b1b251b051)) = box19941_15_gram217_run0 := by decide +kernel

private theorem box19941_15_gram217_run : box19941_15_gram216_left.bind (run row19941Orientation.signs 5 0x84b0a1b454b1b251b051) = box19941_15_gram217_run0 :=
  box19941_15_gram217_run0_eq

private def box19941_15_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram217_run0 0 0 3 11 (-91084123580941) false).map Grid.toRows)
private def box19941_15_gram217_left : Option (Grid 12) := box19941_15_gram217_leftRows.map Grid.ofRows
private theorem box19941_15_gram217_left_eq : splitChild? row19941Orientation.signs box19941_15_gram217_run0 0 0 3 11 (-91084123580941) false = box19941_15_gram217_left := by decide +kernel

private def box19941_15_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram217_run0 0 0 3 11 (-91084123580941) true).map Grid.toRows)
private def box19941_15_gram217_right : Option (Grid 12) := box19941_15_gram217_rightRows.map Grid.ofRows
private theorem box19941_15_gram217_right_eq : splitChild? row19941Orientation.signs box19941_15_gram217_run0 0 0 3 11 (-91084123580941) true = box19941_15_gram217_right := by decide +kernel

private def box19941_15_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram217_left.bind (run row19941Orientation.signs 31 0x50b1b07150717541703174ba71bab1a7b7a4b73074ba71ba708487b3b783b07384b0874074bab7a4708487b3b783b073874074bab7a4708474ba87b3b731))).map Grid.toRows)
private def box19941_15_gram218_run0 : Option (Grid 12) := box19941_15_gram218_run0Rows.map Grid.ofRows
private theorem box19941_15_gram218_run0_eq : (box19941_15_gram217_left.bind (run row19941Orientation.signs 31 0x50b1b07150717541703174ba71bab1a7b7a4b73074ba71ba708487b3b783b07384b0874074bab7a4708487b3b783b073874074bab7a4708474ba87b3b731)) = box19941_15_gram218_run0 := by decide +kernel

private theorem box19941_15_gram218_run : box19941_15_gram217_left.bind (run row19941Orientation.signs 31 0x50b1b07150717541703174ba71bab1a7b7a4b73074ba71ba708487b3b783b07384b0874074bab7a4708487b3b783b073874074bab7a4708474ba87b3b731) = box19941_15_gram218_run0 :=
  box19941_15_gram218_run0_eq

def box19941_15_gram218 : Tree 12 := .close 31 0x50b1b07150717541703174ba71bab1a7b7a4b73074ba71ba708487b3b783b07384b0874074bab7a4708487b3b783b073874074bab7a4708474ba87b3b731
private theorem box19941_15_gram218_checked : box19941_15_gram218.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram217_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram218_run (by decide +kernel)

private def box19941_15_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram217_right.bind (run row19941Orientation.signs 3 0x21b3b253b231))).map Grid.toRows)
private def box19941_15_gram219_run0 : Option (Grid 12) := box19941_15_gram219_run0Rows.map Grid.ofRows
private theorem box19941_15_gram219_run0_eq : (box19941_15_gram217_right.bind (run row19941Orientation.signs 3 0x21b3b253b231)) = box19941_15_gram219_run0 := by decide +kernel

private theorem box19941_15_gram219_run : box19941_15_gram217_right.bind (run row19941Orientation.signs 3 0x21b3b253b231) = box19941_15_gram219_run0 :=
  box19941_15_gram219_run0_eq

def box19941_15_gram219 : Tree 12 := .close 3 0x21b3b253b231
private theorem box19941_15_gram219_checked : box19941_15_gram219.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram217_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram219_run (by decide +kernel)

def box19941_15_gram217 : Tree 12 := .split 5 0x84b0a1b454b1b251b051 3 11 (-91084123580941) box19941_15_gram218 box19941_15_gram219
private theorem box19941_15_gram217_checked : box19941_15_gram217.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram216_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram217_run box19941_15_gram217_left_eq box19941_15_gram217_right_eq box19941_15_gram218_checked box19941_15_gram219_checked

private def box19941_15_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram216_right.bind (run row19941Orientation.signs 9 0x405154b1b4804051a2b5a5b154b1b251b051))).map Grid.toRows)
private def box19941_15_gram220_run0 : Option (Grid 12) := box19941_15_gram220_run0Rows.map Grid.ofRows
private theorem box19941_15_gram220_run0_eq : (box19941_15_gram216_right.bind (run row19941Orientation.signs 9 0x405154b1b4804051a2b5a5b154b1b251b051)) = box19941_15_gram220_run0 := by decide +kernel

private theorem box19941_15_gram220_run : box19941_15_gram216_right.bind (run row19941Orientation.signs 9 0x405154b1b4804051a2b5a5b154b1b251b051) = box19941_15_gram220_run0 :=
  box19941_15_gram220_run0_eq

private def box19941_15_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram220_run0 0 0 3 11 (-91084123580941) false).map Grid.toRows)
private def box19941_15_gram220_left : Option (Grid 12) := box19941_15_gram220_leftRows.map Grid.ofRows
private theorem box19941_15_gram220_left_eq : splitChild? row19941Orientation.signs box19941_15_gram220_run0 0 0 3 11 (-91084123580941) false = box19941_15_gram220_left := by decide +kernel

private def box19941_15_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram220_run0 0 0 3 11 (-91084123580941) true).map Grid.toRows)
private def box19941_15_gram220_right : Option (Grid 12) := box19941_15_gram220_rightRows.map Grid.ofRows
private theorem box19941_15_gram220_right_eq : splitChild? row19941Orientation.signs box19941_15_gram220_run0 0 0 3 11 (-91084123580941) true = box19941_15_gram220_right := by decide +kernel

private def box19941_15_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram220_left.bind (run row19941Orientation.signs 24 0xa1b7b1a7a197a97697b4b7a4719497849184a9748174b7a18471b741874174ba71baa1b491b487b381b3b73184b0b480))).map Grid.toRows)
private def box19941_15_gram221_run0 : Option (Grid 12) := box19941_15_gram221_run0Rows.map Grid.ofRows
private theorem box19941_15_gram221_run0_eq : (box19941_15_gram220_left.bind (run row19941Orientation.signs 24 0xa1b7b1a7a197a97697b4b7a4719497849184a9748174b7a18471b741874174ba71baa1b491b487b381b3b73184b0b480)) = box19941_15_gram221_run0 := by decide +kernel

private theorem box19941_15_gram221_run : box19941_15_gram220_left.bind (run row19941Orientation.signs 24 0xa1b7b1a7a197a97697b4b7a4719497849184a9748174b7a18471b741874174ba71baa1b491b487b381b3b73184b0b480) = box19941_15_gram221_run0 :=
  box19941_15_gram221_run0_eq

def box19941_15_gram221 : Tree 12 := .close 24 0xa1b7b1a7a197a97697b4b7a4719497849184a9748174b7a18471b741874174ba71baa1b491b487b381b3b73184b0b480
private theorem box19941_15_gram221_checked : box19941_15_gram221.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram220_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram221_run (by decide +kernel)

private def box19941_15_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram220_right.bind (run row19941Orientation.signs 24 0x21baa27672b3a653b25353626532a5b17231a32121306320321021b5a1b4b25353626532a2b1b4802130321021b5b253))).map Grid.toRows)
private def box19941_15_gram222_run0 : Option (Grid 12) := box19941_15_gram222_run0Rows.map Grid.ofRows
private theorem box19941_15_gram222_run0_eq : (box19941_15_gram220_right.bind (run row19941Orientation.signs 24 0x21baa27672b3a653b25353626532a5b17231a32121306320321021b5a1b4b25353626532a2b1b4802130321021b5b253)) = box19941_15_gram222_run0 := by decide +kernel

private theorem box19941_15_gram222_run : box19941_15_gram220_right.bind (run row19941Orientation.signs 24 0x21baa27672b3a653b25353626532a5b17231a32121306320321021b5a1b4b25353626532a2b1b4802130321021b5b253) = box19941_15_gram222_run0 :=
  box19941_15_gram222_run0_eq

def box19941_15_gram222 : Tree 12 := .close 24 0x21baa27672b3a653b25353626532a5b17231a32121306320321021b5a1b4b25353626532a2b1b4802130321021b5b253
private theorem box19941_15_gram222_checked : box19941_15_gram222.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram220_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram222_run (by decide +kernel)

def box19941_15_gram220 : Tree 12 := .split 9 0x405154b1b4804051a2b5a5b154b1b251b051 3 11 (-91084123580941) box19941_15_gram221 box19941_15_gram222
private theorem box19941_15_gram220_checked : box19941_15_gram220.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram216_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram220_run box19941_15_gram220_left_eq box19941_15_gram220_right_eq box19941_15_gram221_checked box19941_15_gram222_checked

def box19941_15_gram216 : Tree 12 := .split 1 0xa1b4 1 11 (91084123580941) box19941_15_gram217 box19941_15_gram220
private theorem box19941_15_gram216_checked : box19941_15_gram216.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram210_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram216_run box19941_15_gram216_left_eq box19941_15_gram216_right_eq box19941_15_gram217_checked box19941_15_gram220_checked

def box19941_15_gram210 : Tree 12 := .split 0 0x0 4 11 (160479671668762) box19941_15_gram211 box19941_15_gram216
private theorem box19941_15_gram210_checked : box19941_15_gram210.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram209_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram210_run box19941_15_gram210_left_eq box19941_15_gram210_right_eq box19941_15_gram211_checked box19941_15_gram216_checked

private def box19941_15_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram209_right.bind (run row19941Orientation.signs 2 0xb253b231))).map Grid.toRows)
private def box19941_15_gram223_run0 : Option (Grid 12) := box19941_15_gram223_run0Rows.map Grid.ofRows
private theorem box19941_15_gram223_run0_eq : (box19941_15_gram209_right.bind (run row19941Orientation.signs 2 0xb253b231)) = box19941_15_gram223_run0 := by decide +kernel

private theorem box19941_15_gram223_run : box19941_15_gram209_right.bind (run row19941Orientation.signs 2 0xb253b231) = box19941_15_gram223_run0 :=
  box19941_15_gram223_run0_eq

def box19941_15_gram223 : Tree 12 := .close 2 0xb253b231
private theorem box19941_15_gram223_checked : box19941_15_gram223.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram209_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram223_run (by decide +kernel)

def box19941_15_gram209 : Tree 12 := .split 0 0x0 3 11 (-67952274218334) box19941_15_gram210 box19941_15_gram223
private theorem box19941_15_gram209_checked : box19941_15_gram209.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram195_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram209_run box19941_15_gram209_left_eq box19941_15_gram209_right_eq box19941_15_gram210_checked box19941_15_gram223_checked

def box19941_15_gram195 : Tree 12 := .split 0 0x0 1 11 (67952274218334) box19941_15_gram196 box19941_15_gram209
theorem box19941_15_gram195_checked : box19941_15_gram195.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram137_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram195_run box19941_15_gram195_left_eq box19941_15_gram195_right_eq box19941_15_gram196_checked box19941_15_gram209_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
