module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box11.Bounds

/-! # Gram checks for row 19941 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_11_gram189_run : box19941_11_gram135_right.bind (run row19941Orientation.signs 0 0x0) = box19941_11_gram135_right :=
  run_from_zero row19941Orientation.signs 0 box19941_11_gram135_right

private def box19941_11_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram135_right 0 0 1 11 (66143816184664) false).map Grid.toRows)
private def box19941_11_gram189_left : Option (Grid 12) := box19941_11_gram189_leftRows.map Grid.ofRows
private theorem box19941_11_gram189_left_eq : splitChild? row19941Orientation.signs box19941_11_gram135_right 0 0 1 11 (66143816184664) false = box19941_11_gram189_left := by decide +kernel

private def box19941_11_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram135_right 0 0 1 11 (66143816184664) true).map Grid.toRows)
private def box19941_11_gram189_right : Option (Grid 12) := box19941_11_gram189_rightRows.map Grid.ofRows
private theorem box19941_11_gram189_right_eq : splitChild? row19941Orientation.signs box19941_11_gram135_right 0 0 1 11 (66143816184664) true = box19941_11_gram189_right := by decide +kernel

private theorem box19941_11_gram190_run : box19941_11_gram189_left.bind (run row19941Orientation.signs 0 0x0) = box19941_11_gram189_left :=
  run_from_zero row19941Orientation.signs 0 box19941_11_gram189_left

private def box19941_11_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram189_left 0 0 4 11 (159384271114961) false).map Grid.toRows)
private def box19941_11_gram190_left : Option (Grid 12) := box19941_11_gram190_leftRows.map Grid.ofRows
private theorem box19941_11_gram190_left_eq : splitChild? row19941Orientation.signs box19941_11_gram189_left 0 0 4 11 (159384271114961) false = box19941_11_gram190_left := by decide +kernel

private def box19941_11_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram189_left 0 0 4 11 (159384271114961) true).map Grid.toRows)
private def box19941_11_gram190_right : Option (Grid 12) := box19941_11_gram190_rightRows.map Grid.ofRows
private theorem box19941_11_gram190_right_eq : splitChild? row19941Orientation.signs box19941_11_gram189_left 0 0 4 11 (159384271114961) true = box19941_11_gram190_right := by decide +kernel

private def box19941_11_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram190_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_11_gram191_run0 : Option (Grid 12) := box19941_11_gram191_run0Rows.map Grid.ofRows
private theorem box19941_11_gram191_run0_eq : (box19941_11_gram190_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_11_gram191_run0 := by decide +kernel

private theorem box19941_11_gram191_run : box19941_11_gram190_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_11_gram191_run0 :=
  box19941_11_gram191_run0_eq

private def box19941_11_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram191_run0 0 0 3 11 (-78258760443913) false).map Grid.toRows)
private def box19941_11_gram191_left : Option (Grid 12) := box19941_11_gram191_leftRows.map Grid.ofRows
private theorem box19941_11_gram191_left_eq : splitChild? row19941Orientation.signs box19941_11_gram191_run0 0 0 3 11 (-78258760443913) false = box19941_11_gram191_left := by decide +kernel

private def box19941_11_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram191_run0 0 0 3 11 (-78258760443913) true).map Grid.toRows)
private def box19941_11_gram191_right : Option (Grid 12) := box19941_11_gram191_rightRows.map Grid.ofRows
private theorem box19941_11_gram191_right_eq : splitChild? row19941Orientation.signs box19941_11_gram191_run0 0 0 3 11 (-78258760443913) true = box19941_11_gram191_right := by decide +kernel

private theorem box19941_11_gram192_run : box19941_11_gram191_left.bind (run row19941Orientation.signs 0 0x0) = box19941_11_gram191_left :=
  run_from_zero row19941Orientation.signs 0 box19941_11_gram191_left

private def box19941_11_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram191_left 0 0 1 11 (42833702452090) false).map Grid.toRows)
private def box19941_11_gram192_left : Option (Grid 12) := box19941_11_gram192_leftRows.map Grid.ofRows
private theorem box19941_11_gram192_left_eq : splitChild? row19941Orientation.signs box19941_11_gram191_left 0 0 1 11 (42833702452090) false = box19941_11_gram192_left := by decide +kernel

private def box19941_11_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram191_left 0 0 1 11 (42833702452090) true).map Grid.toRows)
private def box19941_11_gram192_right : Option (Grid 12) := box19941_11_gram192_rightRows.map Grid.ofRows
private theorem box19941_11_gram192_right_eq : splitChild? row19941Orientation.signs box19941_11_gram191_left 0 0 1 11 (42833702452090) true = box19941_11_gram192_right := by decide +kernel

private def box19941_11_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram192_left.bind (run row19941Orientation.signs 11 0xb041b4314031431043b743b574b154b140b1b7a1b031))).map Grid.toRows)
private def box19941_11_gram193_run0 : Option (Grid 12) := box19941_11_gram193_run0Rows.map Grid.ofRows
private theorem box19941_11_gram193_run0_eq : (box19941_11_gram192_left.bind (run row19941Orientation.signs 11 0xb041b4314031431043b743b574b154b140b1b7a1b031)) = box19941_11_gram193_run0 := by decide +kernel

private theorem box19941_11_gram193_run : box19941_11_gram192_left.bind (run row19941Orientation.signs 11 0xb041b4314031431043b743b574b154b140b1b7a1b031) = box19941_11_gram193_run0 :=
  box19941_11_gram193_run0_eq

def box19941_11_gram193 : Tree 12 := .close 11 0xb041b4314031431043b743b574b154b140b1b7a1b031
private theorem box19941_11_gram193_checked : box19941_11_gram193.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram192_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram193_run (by decide +kernel)

private def box19941_11_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram192_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_11_gram194_run0 : Option (Grid 12) := box19941_11_gram194_run0Rows.map Grid.ofRows
private theorem box19941_11_gram194_run0_eq : (box19941_11_gram192_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_11_gram194_run0 := by decide +kernel

private theorem box19941_11_gram194_run : box19941_11_gram192_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_11_gram194_run0 :=
  box19941_11_gram194_run0_eq

private def box19941_11_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram194_run0 0 0 4 11 (136074157382387) false).map Grid.toRows)
private def box19941_11_gram194_left : Option (Grid 12) := box19941_11_gram194_leftRows.map Grid.ofRows
private theorem box19941_11_gram194_left_eq : splitChild? row19941Orientation.signs box19941_11_gram194_run0 0 0 4 11 (136074157382387) false = box19941_11_gram194_left := by decide +kernel

private def box19941_11_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram194_run0 0 0 4 11 (136074157382387) true).map Grid.toRows)
private def box19941_11_gram194_right : Option (Grid 12) := box19941_11_gram194_rightRows.map Grid.ofRows
private theorem box19941_11_gram194_right_eq : splitChild? row19941Orientation.signs box19941_11_gram194_run0 0 0 4 11 (136074157382387) true = box19941_11_gram194_right := by decide +kernel

private def box19941_11_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram194_left.bind (run row19941Orientation.signs 5 0x10b3b07370b1b7a1a1b4))).map Grid.toRows)
private def box19941_11_gram195_run0 : Option (Grid 12) := box19941_11_gram195_run0Rows.map Grid.ofRows
private theorem box19941_11_gram195_run0_eq : (box19941_11_gram194_left.bind (run row19941Orientation.signs 5 0x10b3b07370b1b7a1a1b4)) = box19941_11_gram195_run0 := by decide +kernel

private theorem box19941_11_gram195_run : box19941_11_gram194_left.bind (run row19941Orientation.signs 5 0x10b3b07370b1b7a1a1b4) = box19941_11_gram195_run0 :=
  box19941_11_gram195_run0_eq

def box19941_11_gram195 : Tree 12 := .close 5 0x10b3b07370b1b7a1a1b4
private theorem box19941_11_gram195_checked : box19941_11_gram195.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram194_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram195_run (by decide +kernel)

private def box19941_11_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram194_right.bind (run row19941Orientation.signs 5 0x10b3b07370b1b7a1a1b4))).map Grid.toRows)
private def box19941_11_gram196_run0 : Option (Grid 12) := box19941_11_gram196_run0Rows.map Grid.ofRows
private theorem box19941_11_gram196_run0_eq : (box19941_11_gram194_right.bind (run row19941Orientation.signs 5 0x10b3b07370b1b7a1a1b4)) = box19941_11_gram196_run0 := by decide +kernel

private theorem box19941_11_gram196_run : box19941_11_gram194_right.bind (run row19941Orientation.signs 5 0x10b3b07370b1b7a1a1b4) = box19941_11_gram196_run0 :=
  box19941_11_gram196_run0_eq

def box19941_11_gram196 : Tree 12 := .close 5 0x10b3b07370b1b7a1a1b4
private theorem box19941_11_gram196_checked : box19941_11_gram196.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram194_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram196_run (by decide +kernel)

def box19941_11_gram194 : Tree 12 := .split 1 0xb051 4 11 (136074157382387) box19941_11_gram195 box19941_11_gram196
private theorem box19941_11_gram194_checked : box19941_11_gram194.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram192_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram194_run box19941_11_gram194_left_eq box19941_11_gram194_right_eq box19941_11_gram195_checked box19941_11_gram196_checked

def box19941_11_gram192 : Tree 12 := .split 0 0x0 1 11 (42833702452090) box19941_11_gram193 box19941_11_gram194
private theorem box19941_11_gram192_checked : box19941_11_gram192.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram191_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram192_run box19941_11_gram192_left_eq box19941_11_gram192_right_eq box19941_11_gram193_checked box19941_11_gram194_checked

private def box19941_11_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram191_right.bind (run row19941Orientation.signs 2 0xb253b231))).map Grid.toRows)
private def box19941_11_gram197_run0 : Option (Grid 12) := box19941_11_gram197_run0Rows.map Grid.ofRows
private theorem box19941_11_gram197_run0_eq : (box19941_11_gram191_right.bind (run row19941Orientation.signs 2 0xb253b231)) = box19941_11_gram197_run0 := by decide +kernel

private theorem box19941_11_gram197_run : box19941_11_gram191_right.bind (run row19941Orientation.signs 2 0xb253b231) = box19941_11_gram197_run0 :=
  box19941_11_gram197_run0_eq

def box19941_11_gram197 : Tree 12 := .close 2 0xb253b231
private theorem box19941_11_gram197_checked : box19941_11_gram197.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram191_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram197_run (by decide +kernel)

def box19941_11_gram191 : Tree 12 := .split 1 0xa1b4 3 11 (-78258760443913) box19941_11_gram192 box19941_11_gram197
private theorem box19941_11_gram191_checked : box19941_11_gram191.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram190_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram191_run box19941_11_gram191_left_eq box19941_11_gram191_right_eq box19941_11_gram192_checked box19941_11_gram197_checked

private def box19941_11_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram190_right.bind (run row19941Orientation.signs 5 0xb35254b1b051b231b1a4))).map Grid.toRows)
private def box19941_11_gram198_run0 : Option (Grid 12) := box19941_11_gram198_run0Rows.map Grid.ofRows
private theorem box19941_11_gram198_run0_eq : (box19941_11_gram190_right.bind (run row19941Orientation.signs 5 0xb35254b1b051b231b1a4)) = box19941_11_gram198_run0 := by decide +kernel

private theorem box19941_11_gram198_run : box19941_11_gram190_right.bind (run row19941Orientation.signs 5 0xb35254b1b051b231b1a4) = box19941_11_gram198_run0 :=
  box19941_11_gram198_run0_eq

private def box19941_11_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram198_run0 0 0 3 11 (-78937001368742) false).map Grid.toRows)
private def box19941_11_gram198_left : Option (Grid 12) := box19941_11_gram198_leftRows.map Grid.ofRows
private theorem box19941_11_gram198_left_eq : splitChild? row19941Orientation.signs box19941_11_gram198_run0 0 0 3 11 (-78937001368742) false = box19941_11_gram198_left := by decide +kernel

private def box19941_11_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram198_run0 0 0 3 11 (-78937001368742) true).map Grid.toRows)
private def box19941_11_gram198_right : Option (Grid 12) := box19941_11_gram198_rightRows.map Grid.ofRows
private theorem box19941_11_gram198_right_eq : splitChild? row19941Orientation.signs box19941_11_gram198_run0 0 0 3 11 (-78937001368742) true = box19941_11_gram198_right := by decide +kernel

private theorem box19941_11_gram199_run : box19941_11_gram198_left.bind (run row19941Orientation.signs 0 0x0) = box19941_11_gram198_left :=
  run_from_zero row19941Orientation.signs 0 box19941_11_gram198_left

private def box19941_11_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram198_left 0 0 4 11 (182694384847535) false).map Grid.toRows)
private def box19941_11_gram199_left : Option (Grid 12) := box19941_11_gram199_leftRows.map Grid.ofRows
private theorem box19941_11_gram199_left_eq : splitChild? row19941Orientation.signs box19941_11_gram198_left 0 0 4 11 (182694384847535) false = box19941_11_gram199_left := by decide +kernel

private def box19941_11_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram198_left 0 0 4 11 (182694384847535) true).map Grid.toRows)
private def box19941_11_gram199_right : Option (Grid 12) := box19941_11_gram199_rightRows.map Grid.ofRows
private theorem box19941_11_gram199_right_eq : splitChild? row19941Orientation.signs box19941_11_gram198_left 0 0 4 11 (182694384847535) true = box19941_11_gram199_right := by decide +kernel

private def box19941_11_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram199_left.bind (run row19941Orientation.signs 18 0xb41040b840b5b475b175b073507370b175a1a57175ba74bab073a5b170b1b7a1a5b4a1b4))).map Grid.toRows)
private def box19941_11_gram200_run0 : Option (Grid 12) := box19941_11_gram200_run0Rows.map Grid.ofRows
private theorem box19941_11_gram200_run0_eq : (box19941_11_gram199_left.bind (run row19941Orientation.signs 18 0xb41040b840b5b475b175b073507370b175a1a57175ba74bab073a5b170b1b7a1a5b4a1b4)) = box19941_11_gram200_run0 := by decide +kernel

private theorem box19941_11_gram200_run : box19941_11_gram199_left.bind (run row19941Orientation.signs 18 0xb41040b840b5b475b175b073507370b175a1a57175ba74bab073a5b170b1b7a1a5b4a1b4) = box19941_11_gram200_run0 :=
  box19941_11_gram200_run0_eq

def box19941_11_gram200 : Tree 12 := .close 18 0xb41040b840b5b475b175b073507370b175a1a57175ba74bab073a5b170b1b7a1a5b4a1b4
private theorem box19941_11_gram200_checked : box19941_11_gram200.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram199_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram200_run (by decide +kernel)

private def box19941_11_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram199_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_11_gram201_run0 : Option (Grid 12) := box19941_11_gram201_run0Rows.map Grid.ofRows
private theorem box19941_11_gram201_run0_eq : (box19941_11_gram199_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_11_gram201_run0 := by decide +kernel

private theorem box19941_11_gram201_run : box19941_11_gram199_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_11_gram201_run0 :=
  box19941_11_gram201_run0_eq

def box19941_11_gram201 : Tree 12 := .close 1 0xb084
private theorem box19941_11_gram201_checked : box19941_11_gram201.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram199_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram201_run (by decide +kernel)

def box19941_11_gram199 : Tree 12 := .split 0 0x0 4 11 (182694384847535) box19941_11_gram200 box19941_11_gram201
private theorem box19941_11_gram199_checked : box19941_11_gram199.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram198_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram199_run box19941_11_gram199_left_eq box19941_11_gram199_right_eq box19941_11_gram200_checked box19941_11_gram201_checked

private def box19941_11_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram198_right.bind (run row19941Orientation.signs 3 0xb052b231b031))).map Grid.toRows)
private def box19941_11_gram202_run0 : Option (Grid 12) := box19941_11_gram202_run0Rows.map Grid.ofRows
private theorem box19941_11_gram202_run0_eq : (box19941_11_gram198_right.bind (run row19941Orientation.signs 3 0xb052b231b031)) = box19941_11_gram202_run0 := by decide +kernel

private theorem box19941_11_gram202_run : box19941_11_gram198_right.bind (run row19941Orientation.signs 3 0xb052b231b031) = box19941_11_gram202_run0 :=
  box19941_11_gram202_run0_eq

def box19941_11_gram202 : Tree 12 := .close 3 0xb052b231b031
private theorem box19941_11_gram202_checked : box19941_11_gram202.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram198_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram202_run (by decide +kernel)

def box19941_11_gram198 : Tree 12 := .split 5 0xb35254b1b051b231b1a4 3 11 (-78937001368742) box19941_11_gram199 box19941_11_gram202
private theorem box19941_11_gram198_checked : box19941_11_gram198.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram190_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram198_run box19941_11_gram198_left_eq box19941_11_gram198_right_eq box19941_11_gram199_checked box19941_11_gram202_checked

def box19941_11_gram190 : Tree 12 := .split 0 0x0 4 11 (159384271114961) box19941_11_gram191 box19941_11_gram198
private theorem box19941_11_gram190_checked : box19941_11_gram190.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram189_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram190_run box19941_11_gram190_left_eq box19941_11_gram190_right_eq box19941_11_gram191_checked box19941_11_gram198_checked

private theorem box19941_11_gram203_run : box19941_11_gram189_right.bind (run row19941Orientation.signs 0 0x0) = box19941_11_gram189_right :=
  run_from_zero row19941Orientation.signs 0 box19941_11_gram189_right

private def box19941_11_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram189_right 0 0 3 11 (-66143816184665) false).map Grid.toRows)
private def box19941_11_gram203_left : Option (Grid 12) := box19941_11_gram203_leftRows.map Grid.ofRows
private theorem box19941_11_gram203_left_eq : splitChild? row19941Orientation.signs box19941_11_gram189_right 0 0 3 11 (-66143816184665) false = box19941_11_gram203_left := by decide +kernel

private def box19941_11_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram189_right 0 0 3 11 (-66143816184665) true).map Grid.toRows)
private def box19941_11_gram203_right : Option (Grid 12) := box19941_11_gram203_rightRows.map Grid.ofRows
private theorem box19941_11_gram203_right_eq : splitChild? row19941Orientation.signs box19941_11_gram189_right 0 0 3 11 (-66143816184665) true = box19941_11_gram203_right := by decide +kernel

private theorem box19941_11_gram204_run : box19941_11_gram203_left.bind (run row19941Orientation.signs 0 0x0) = box19941_11_gram203_left :=
  run_from_zero row19941Orientation.signs 0 box19941_11_gram203_left

private def box19941_11_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram203_left 0 0 4 11 (159384271114961) false).map Grid.toRows)
private def box19941_11_gram204_left : Option (Grid 12) := box19941_11_gram204_leftRows.map Grid.ofRows
private theorem box19941_11_gram204_left_eq : splitChild? row19941Orientation.signs box19941_11_gram203_left 0 0 4 11 (159384271114961) false = box19941_11_gram204_left := by decide +kernel

private def box19941_11_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram203_left 0 0 4 11 (159384271114961) true).map Grid.toRows)
private def box19941_11_gram204_right : Option (Grid 12) := box19941_11_gram204_rightRows.map Grid.ofRows
private theorem box19941_11_gram204_right_eq : splitChild? row19941Orientation.signs box19941_11_gram203_left 0 0 4 11 (159384271114961) true = box19941_11_gram204_right := by decide +kernel

private theorem box19941_11_gram205_run : box19941_11_gram204_left.bind (run row19941Orientation.signs 0 0x0) = box19941_11_gram204_left :=
  run_from_zero row19941Orientation.signs 0 box19941_11_gram204_left

private def box19941_11_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram204_left 0 0 1 11 (89453929917238) false).map Grid.toRows)
private def box19941_11_gram205_left : Option (Grid 12) := box19941_11_gram205_leftRows.map Grid.ofRows
private theorem box19941_11_gram205_left_eq : splitChild? row19941Orientation.signs box19941_11_gram204_left 0 0 1 11 (89453929917238) false = box19941_11_gram205_left := by decide +kernel

private def box19941_11_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram204_left 0 0 1 11 (89453929917238) true).map Grid.toRows)
private def box19941_11_gram205_right : Option (Grid 12) := box19941_11_gram205_rightRows.map Grid.ofRows
private theorem box19941_11_gram205_right_eq : splitChild? row19941Orientation.signs box19941_11_gram204_left 0 0 1 11 (89453929917238) true = box19941_11_gram205_right := by decide +kernel

private def box19941_11_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram205_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_11_gram206_run0 : Option (Grid 12) := box19941_11_gram206_run0Rows.map Grid.ofRows
private theorem box19941_11_gram206_run0_eq : (box19941_11_gram205_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_11_gram206_run0 := by decide +kernel

private theorem box19941_11_gram206_run : box19941_11_gram205_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_11_gram206_run0 :=
  box19941_11_gram206_run0_eq

private def box19941_11_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram206_run0 0 0 3 11 (-89453929917239) false).map Grid.toRows)
private def box19941_11_gram206_left : Option (Grid 12) := box19941_11_gram206_leftRows.map Grid.ofRows
private theorem box19941_11_gram206_left_eq : splitChild? row19941Orientation.signs box19941_11_gram206_run0 0 0 3 11 (-89453929917239) false = box19941_11_gram206_left := by decide +kernel

private def box19941_11_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram206_run0 0 0 3 11 (-89453929917239) true).map Grid.toRows)
private def box19941_11_gram206_right : Option (Grid 12) := box19941_11_gram206_rightRows.map Grid.ofRows
private theorem box19941_11_gram206_right_eq : splitChild? row19941Orientation.signs box19941_11_gram206_run0 0 0 3 11 (-89453929917239) true = box19941_11_gram206_right := by decide +kernel

private def box19941_11_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram206_left.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174bab731))).map Grid.toRows)
private def box19941_11_gram207_run0 : Option (Grid 12) := box19941_11_gram207_run0Rows.map Grid.ofRows
private theorem box19941_11_gram207_run0_eq : (box19941_11_gram206_left.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174bab731)) = box19941_11_gram207_run0 := by decide +kernel

private theorem box19941_11_gram207_run : box19941_11_gram206_left.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174bab731) = box19941_11_gram207_run0 :=
  box19941_11_gram207_run0_eq

def box19941_11_gram207 : Tree 12 := .close 6 0xb7a474b1b7a1b74174bab731
private theorem box19941_11_gram207_checked : box19941_11_gram207.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram206_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram207_run (by decide +kernel)

private def box19941_11_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram206_right.bind (run row19941Orientation.signs 3 0xb25353b1b231))).map Grid.toRows)
private def box19941_11_gram208_run0 : Option (Grid 12) := box19941_11_gram208_run0Rows.map Grid.ofRows
private theorem box19941_11_gram208_run0_eq : (box19941_11_gram206_right.bind (run row19941Orientation.signs 3 0xb25353b1b231)) = box19941_11_gram208_run0 := by decide +kernel

private theorem box19941_11_gram208_run : box19941_11_gram206_right.bind (run row19941Orientation.signs 3 0xb25353b1b231) = box19941_11_gram208_run0 :=
  box19941_11_gram208_run0_eq

def box19941_11_gram208 : Tree 12 := .close 3 0xb25353b1b231
private theorem box19941_11_gram208_checked : box19941_11_gram208.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram206_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram208_run (by decide +kernel)

def box19941_11_gram206 : Tree 12 := .split 1 0xa1b4 3 11 (-89453929917239) box19941_11_gram207 box19941_11_gram208
private theorem box19941_11_gram206_checked : box19941_11_gram206.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram205_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram206_run box19941_11_gram206_left_eq box19941_11_gram206_right_eq box19941_11_gram207_checked box19941_11_gram208_checked

private def box19941_11_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram205_right.bind (run row19941Orientation.signs 13 0x41baa1b7b7a474b1b74174ba71bab74174bab721a1b4b253b251))).map Grid.toRows)
private def box19941_11_gram209_run0 : Option (Grid 12) := box19941_11_gram209_run0Rows.map Grid.ofRows
private theorem box19941_11_gram209_run0_eq : (box19941_11_gram205_right.bind (run row19941Orientation.signs 13 0x41baa1b7b7a474b1b74174ba71bab74174bab721a1b4b253b251)) = box19941_11_gram209_run0 := by decide +kernel

private theorem box19941_11_gram209_run : box19941_11_gram205_right.bind (run row19941Orientation.signs 13 0x41baa1b7b7a474b1b74174ba71bab74174bab721a1b4b253b251) = box19941_11_gram209_run0 :=
  box19941_11_gram209_run0_eq

def box19941_11_gram209 : Tree 12 := .close 13 0x41baa1b7b7a474b1b74174ba71bab74174bab721a1b4b253b251
private theorem box19941_11_gram209_checked : box19941_11_gram209.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram205_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram209_run (by decide +kernel)

def box19941_11_gram205 : Tree 12 := .split 0 0x0 1 11 (89453929917238) box19941_11_gram206 box19941_11_gram209
private theorem box19941_11_gram205_checked : box19941_11_gram205.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram204_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram205_run box19941_11_gram205_left_eq box19941_11_gram205_right_eq box19941_11_gram206_checked box19941_11_gram209_checked

private def box19941_11_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram204_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_11_gram210_run0 : Option (Grid 12) := box19941_11_gram210_run0Rows.map Grid.ofRows
private theorem box19941_11_gram210_run0_eq : (box19941_11_gram204_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_11_gram210_run0 := by decide +kernel

private theorem box19941_11_gram210_run : box19941_11_gram204_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_11_gram210_run0 :=
  box19941_11_gram210_run0_eq

private def box19941_11_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram210_run0 0 0 1 11 (89453929917238) false).map Grid.toRows)
private def box19941_11_gram210_left : Option (Grid 12) := box19941_11_gram210_leftRows.map Grid.ofRows
private theorem box19941_11_gram210_left_eq : splitChild? row19941Orientation.signs box19941_11_gram210_run0 0 0 1 11 (89453929917238) false = box19941_11_gram210_left := by decide +kernel

private def box19941_11_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram210_run0 0 0 1 11 (89453929917238) true).map Grid.toRows)
private def box19941_11_gram210_right : Option (Grid 12) := box19941_11_gram210_rightRows.map Grid.ofRows
private theorem box19941_11_gram210_right_eq : splitChild? row19941Orientation.signs box19941_11_gram210_run0 0 0 1 11 (89453929917238) true = box19941_11_gram210_right := by decide +kernel

private def box19941_11_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram210_left.bind (run row19941Orientation.signs 2 0x84b0b051))).map Grid.toRows)
private def box19941_11_gram211_run0 : Option (Grid 12) := box19941_11_gram211_run0Rows.map Grid.ofRows
private theorem box19941_11_gram211_run0_eq : (box19941_11_gram210_left.bind (run row19941Orientation.signs 2 0x84b0b051)) = box19941_11_gram211_run0 := by decide +kernel

private theorem box19941_11_gram211_run : box19941_11_gram210_left.bind (run row19941Orientation.signs 2 0x84b0b051) = box19941_11_gram211_run0 :=
  box19941_11_gram211_run0_eq

private def box19941_11_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram211_run0 0 0 4 11 (182694384847535) false).map Grid.toRows)
private def box19941_11_gram211_left : Option (Grid 12) := box19941_11_gram211_leftRows.map Grid.ofRows
private theorem box19941_11_gram211_left_eq : splitChild? row19941Orientation.signs box19941_11_gram211_run0 0 0 4 11 (182694384847535) false = box19941_11_gram211_left := by decide +kernel

private def box19941_11_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram211_run0 0 0 4 11 (182694384847535) true).map Grid.toRows)
private def box19941_11_gram211_right : Option (Grid 12) := box19941_11_gram211_rightRows.map Grid.ofRows
private theorem box19941_11_gram211_right_eq : splitChild? row19941Orientation.signs box19941_11_gram211_run0 0 0 4 11 (182694384847535) true = box19941_11_gram211_right := by decide +kernel

private def box19941_11_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram211_left.bind (run row19941Orientation.signs 6 0x807487b370b3b7a174baa1b4))).map Grid.toRows)
private def box19941_11_gram212_run0 : Option (Grid 12) := box19941_11_gram212_run0Rows.map Grid.ofRows
private theorem box19941_11_gram212_run0_eq : (box19941_11_gram211_left.bind (run row19941Orientation.signs 6 0x807487b370b3b7a174baa1b4)) = box19941_11_gram212_run0 := by decide +kernel

private theorem box19941_11_gram212_run : box19941_11_gram211_left.bind (run row19941Orientation.signs 6 0x807487b370b3b7a174baa1b4) = box19941_11_gram212_run0 :=
  box19941_11_gram212_run0_eq

def box19941_11_gram212 : Tree 12 := .close 6 0x807487b370b3b7a174baa1b4
private theorem box19941_11_gram212_checked : box19941_11_gram212.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram211_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram212_run (by decide +kernel)

private def box19941_11_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram211_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_11_gram213_run0 : Option (Grid 12) := box19941_11_gram213_run0Rows.map Grid.ofRows
private theorem box19941_11_gram213_run0_eq : (box19941_11_gram211_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_11_gram213_run0 := by decide +kernel

private theorem box19941_11_gram213_run : box19941_11_gram211_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_11_gram213_run0 :=
  box19941_11_gram213_run0_eq

def box19941_11_gram213 : Tree 12 := .close 1 0xb084
private theorem box19941_11_gram213_checked : box19941_11_gram213.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram211_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram213_run (by decide +kernel)

def box19941_11_gram211 : Tree 12 := .split 2 0x84b0b051 4 11 (182694384847535) box19941_11_gram212 box19941_11_gram213
private theorem box19941_11_gram211_checked : box19941_11_gram211.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram210_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram211_run box19941_11_gram211_left_eq box19941_11_gram211_right_eq box19941_11_gram212_checked box19941_11_gram213_checked

private def box19941_11_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram210_right.bind (run row19941Orientation.signs 32 0x74ba7084b073725354b140517541b72184b0b480874074ba7084b073725354b140517541b72184b0b480874074ba7084b073725354b140517541b72184b0b48074ba7084b073725354b17541b72184b0b480874074ba7084b07372537541b72174ba708472537541b72184b0b480874074ba725340517541b72174ba725354b17541b721b48074ba7084725340517541b72174ba725354b1754184b0b48074ba4051b721a2b5b253a5b154b1b251b051))).map Grid.toRows)
private def box19941_11_gram214_run0 : Option (Grid 12) := box19941_11_gram214_run0Rows.map Grid.ofRows
private theorem box19941_11_gram214_run0_eq : (box19941_11_gram210_right.bind (run row19941Orientation.signs 32 0x74ba7084b073725354b140517541b72184b0b480874074ba7084b073725354b140517541b72184b0b480874074ba7084b073725354b140517541b72184b0b48074ba7084b073725354b17541b72184b0b480874074ba7084b07372537541b72174ba708472537541b72184b0b480874074ba725340517541b72174ba725354b17541b721b48074ba7084725340517541b72174ba725354b1754184b0b48074ba4051b721a2b5b253a5b154b1b251b051)) = box19941_11_gram214_run0 := by decide +kernel

private def box19941_11_gram214_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram214_run0.bind (run row19941Orientation.signs 32 0x74ba7084b073725354b140517541b72184b0b480874074ba7084b073725354b140517541b72184b0b480874074ba7084b073725354b140517541b72184b0b48074ba7084b073725354b17541b72184b0b480874074ba7084b07372537541b72174ba708472537541b72184b0b4808740))).map Grid.toRows)
private def box19941_11_gram214_run32 : Option (Grid 12) := box19941_11_gram214_run32Rows.map Grid.ofRows
private theorem box19941_11_gram214_run32_eq : (box19941_11_gram214_run0.bind (run row19941Orientation.signs 32 0x74ba7084b073725354b140517541b72184b0b480874074ba7084b073725354b140517541b72184b0b480874074ba7084b073725354b140517541b72184b0b48074ba7084b073725354b17541b72184b0b480874074ba7084b07372537541b72174ba708472537541b72184b0b4808740)) = box19941_11_gram214_run32 := by decide +kernel

private def box19941_11_gram214_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram214_run32.bind (run row19941Orientation.signs 24 0x74ba7084b073725354b140517541b72184b0b480874074ba7084b073725354b140517541b72184b0b480874074ba7084))).map Grid.toRows)
private def box19941_11_gram214_run64 : Option (Grid 12) := box19941_11_gram214_run64Rows.map Grid.ofRows
private theorem box19941_11_gram214_run64_eq : (box19941_11_gram214_run32.bind (run row19941Orientation.signs 24 0x74ba7084b073725354b140517541b72184b0b480874074ba7084b073725354b140517541b72184b0b480874074ba7084)) = box19941_11_gram214_run64 := by decide +kernel

private theorem box19941_11_gram214_run : box19941_11_gram210_right.bind (run row19941Orientation.signs 88 0x74ba7084b073725354b140517541b72184b0b480874074ba7084b073725354b140517541b72184b0b480874074ba7084b073725354b140517541b72184b0b48074ba7084b073725354b17541b72184b0b480874074ba7084b07372537541b72174ba708472537541b72184b0b480874074ba725340517541b72174ba725354b17541b721b48074ba7084725340517541b72174ba725354b1754184b0b48074ba4051b721a2b5b253a5b154b1b251b051) = box19941_11_gram214_run64 :=
  run_from_eq row19941Orientation.signs 32 56 0x74ba7084b073725354b140517541b72184b0b480874074ba7084b073725354b140517541b72184b0b480874074ba7084b073725354b140517541b72184b0b48074ba7084b073725354b17541b72184b0b480874074ba7084b07372537541b72174ba708472537541b72184b0b480874074ba725340517541b72174ba725354b17541b721b48074ba7084725340517541b72174ba725354b1754184b0b48074ba4051b721a2b5b253a5b154b1b251b051 box19941_11_gram214_run0_eq (run_from_eq row19941Orientation.signs 32 24 0x74ba7084b073725354b140517541b72184b0b480874074ba7084b073725354b140517541b72184b0b480874074ba7084b073725354b140517541b72184b0b48074ba7084b073725354b17541b72184b0b480874074ba7084b07372537541b72174ba708472537541b72184b0b4808740 box19941_11_gram214_run32_eq (box19941_11_gram214_run64_eq))

private def box19941_11_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram214_run64 0 0 3 11 (-89453929917239) false).map Grid.toRows)
private def box19941_11_gram214_left : Option (Grid 12) := box19941_11_gram214_leftRows.map Grid.ofRows
private theorem box19941_11_gram214_left_eq : splitChild? row19941Orientation.signs box19941_11_gram214_run64 0 0 3 11 (-89453929917239) false = box19941_11_gram214_left := by decide +kernel

private def box19941_11_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram214_run64 0 0 3 11 (-89453929917239) true).map Grid.toRows)
private def box19941_11_gram214_right : Option (Grid 12) := box19941_11_gram214_rightRows.map Grid.ofRows
private theorem box19941_11_gram214_right_eq : splitChild? row19941Orientation.signs box19941_11_gram214_run64 0 0 3 11 (-89453929917239) true = box19941_11_gram214_right := by decide +kernel

private def box19941_11_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram214_left.bind (run row19941Orientation.signs 13 0xa1b7b1a7b7a4b7a1b73074ba71baa1b4b7a4708487b3b741b731))).map Grid.toRows)
private def box19941_11_gram215_run0 : Option (Grid 12) := box19941_11_gram215_run0Rows.map Grid.ofRows
private theorem box19941_11_gram215_run0_eq : (box19941_11_gram214_left.bind (run row19941Orientation.signs 13 0xa1b7b1a7b7a4b7a1b73074ba71baa1b4b7a4708487b3b741b731)) = box19941_11_gram215_run0 := by decide +kernel

private theorem box19941_11_gram215_run : box19941_11_gram214_left.bind (run row19941Orientation.signs 13 0xa1b7b1a7b7a4b7a1b73074ba71baa1b4b7a4708487b3b741b731) = box19941_11_gram215_run0 :=
  box19941_11_gram215_run0_eq

def box19941_11_gram215 : Tree 12 := .close 13 0xa1b7b1a7b7a4b7a1b73074ba71baa1b4b7a4708487b3b741b731
private theorem box19941_11_gram215_checked : box19941_11_gram215.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram214_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram215_run (by decide +kernel)

private def box19941_11_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram214_right.bind (run row19941Orientation.signs 32 0xb2a3a263a653b253a37253626532a5b172b1a27172517541b23121306320321074ba71baa3b7a27621b5a1b4b7a472b3b2537253536260526532b74175415021b4802130321074ba21b5b7a4b073b253a2b14051b721b480))).map Grid.toRows)
private def box19941_11_gram216_run0 : Option (Grid 12) := box19941_11_gram216_run0Rows.map Grid.ofRows
private theorem box19941_11_gram216_run0_eq : (box19941_11_gram214_right.bind (run row19941Orientation.signs 32 0xb2a3a263a653b253a37253626532a5b172b1a27172517541b23121306320321074ba71baa3b7a27621b5a1b4b7a472b3b2537253536260526532b74175415021b4802130321074ba21b5b7a4b073b253a2b14051b721b480)) = box19941_11_gram216_run0 := by decide +kernel

private def box19941_11_gram216_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram216_run0.bind (run row19941Orientation.signs 12 0xb2a3a263a653b253a37253626532a5b172b1a27172517541))).map Grid.toRows)
private def box19941_11_gram216_run32 : Option (Grid 12) := box19941_11_gram216_run32Rows.map Grid.ofRows
private theorem box19941_11_gram216_run32_eq : (box19941_11_gram216_run0.bind (run row19941Orientation.signs 12 0xb2a3a263a653b253a37253626532a5b172b1a27172517541)) = box19941_11_gram216_run32 := by decide +kernel

private theorem box19941_11_gram216_run : box19941_11_gram214_right.bind (run row19941Orientation.signs 44 0xb2a3a263a653b253a37253626532a5b172b1a27172517541b23121306320321074ba71baa3b7a27621b5a1b4b7a472b3b2537253536260526532b74175415021b4802130321074ba21b5b7a4b073b253a2b14051b721b480) = box19941_11_gram216_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0xb2a3a263a653b253a37253626532a5b172b1a27172517541b23121306320321074ba71baa3b7a27621b5a1b4b7a472b3b2537253536260526532b74175415021b4802130321074ba21b5b7a4b073b253a2b14051b721b480 box19941_11_gram216_run0_eq (box19941_11_gram216_run32_eq)

def box19941_11_gram216 : Tree 12 := .close 44 0xb2a3a263a653b253a37253626532a5b172b1a27172517541b23121306320321074ba71baa3b7a27621b5a1b4b7a472b3b2537253536260526532b74175415021b4802130321074ba21b5b7a4b073b253a2b14051b721b480
private theorem box19941_11_gram216_checked : box19941_11_gram216.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram214_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram216_run (by decide +kernel)

def box19941_11_gram214 : Tree 12 := .split 88 0x74ba7084b073725354b140517541b72184b0b480874074ba7084b073725354b140517541b72184b0b480874074ba7084b073725354b140517541b72184b0b48074ba7084b073725354b17541b72184b0b480874074ba7084b07372537541b72174ba708472537541b72184b0b480874074ba725340517541b72174ba725354b17541b721b48074ba7084725340517541b72174ba725354b1754184b0b48074ba4051b721a2b5b253a5b154b1b251b051 3 11 (-89453929917239) box19941_11_gram215 box19941_11_gram216
private theorem box19941_11_gram214_checked : box19941_11_gram214.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram210_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram214_run box19941_11_gram214_left_eq box19941_11_gram214_right_eq box19941_11_gram215_checked box19941_11_gram216_checked

def box19941_11_gram210 : Tree 12 := .split 1 0xa1b4 1 11 (89453929917238) box19941_11_gram211 box19941_11_gram214
private theorem box19941_11_gram210_checked : box19941_11_gram210.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram204_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram210_run box19941_11_gram210_left_eq box19941_11_gram210_right_eq box19941_11_gram211_checked box19941_11_gram214_checked

def box19941_11_gram204 : Tree 12 := .split 0 0x0 4 11 (159384271114961) box19941_11_gram205 box19941_11_gram210
private theorem box19941_11_gram204_checked : box19941_11_gram204.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram203_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram204_run box19941_11_gram204_left_eq box19941_11_gram204_right_eq box19941_11_gram205_checked box19941_11_gram210_checked

private def box19941_11_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram203_right.bind (run row19941Orientation.signs 2 0xb253b231))).map Grid.toRows)
private def box19941_11_gram217_run0 : Option (Grid 12) := box19941_11_gram217_run0Rows.map Grid.ofRows
private theorem box19941_11_gram217_run0_eq : (box19941_11_gram203_right.bind (run row19941Orientation.signs 2 0xb253b231)) = box19941_11_gram217_run0 := by decide +kernel

private theorem box19941_11_gram217_run : box19941_11_gram203_right.bind (run row19941Orientation.signs 2 0xb253b231) = box19941_11_gram217_run0 :=
  box19941_11_gram217_run0_eq

def box19941_11_gram217 : Tree 12 := .close 2 0xb253b231
private theorem box19941_11_gram217_checked : box19941_11_gram217.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram203_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram217_run (by decide +kernel)

def box19941_11_gram203 : Tree 12 := .split 0 0x0 3 11 (-66143816184665) box19941_11_gram204 box19941_11_gram217
private theorem box19941_11_gram203_checked : box19941_11_gram203.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram189_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram203_run box19941_11_gram203_left_eq box19941_11_gram203_right_eq box19941_11_gram204_checked box19941_11_gram217_checked

def box19941_11_gram189 : Tree 12 := .split 0 0x0 1 11 (66143816184664) box19941_11_gram190 box19941_11_gram203
theorem box19941_11_gram189_checked : box19941_11_gram189.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram135_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram189_run box19941_11_gram189_left_eq box19941_11_gram189_right_eq box19941_11_gram190_checked box19941_11_gram203_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
