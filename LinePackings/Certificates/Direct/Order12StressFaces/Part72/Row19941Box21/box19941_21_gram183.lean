module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box21.Bounds

/-! # Gram checks for row 19941 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_21_gram183_run : box19941_21_gram182_left.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram182_left :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram182_left

private def box19941_21_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram182_left 0 0 3 11 (-70675871172964) false).map Grid.toRows)
private def box19941_21_gram183_left : Option (Grid 12) := box19941_21_gram183_leftRows.map Grid.ofRows
private theorem box19941_21_gram183_left_eq : splitChild? row19941Orientation.signs box19941_21_gram182_left 0 0 3 11 (-70675871172964) false = box19941_21_gram183_left := by decide +kernel

private def box19941_21_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram182_left 0 0 3 11 (-70675871172964) true).map Grid.toRows)
private def box19941_21_gram183_right : Option (Grid 12) := box19941_21_gram183_rightRows.map Grid.ofRows
private theorem box19941_21_gram183_right_eq : splitChild? row19941Orientation.signs box19941_21_gram182_left 0 0 3 11 (-70675871172964) true = box19941_21_gram183_right := by decide +kernel

private theorem box19941_21_gram184_run : box19941_21_gram183_left.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram183_left :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram183_left

private def box19941_21_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram183_left 0 0 4 11 (70675871172963) false).map Grid.toRows)
private def box19941_21_gram184_left : Option (Grid 12) := box19941_21_gram184_leftRows.map Grid.ofRows
private theorem box19941_21_gram184_left_eq : splitChild? row19941Orientation.signs box19941_21_gram183_left 0 0 4 11 (70675871172963) false = box19941_21_gram184_left := by decide +kernel

private def box19941_21_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram183_left 0 0 4 11 (70675871172963) true).map Grid.toRows)
private def box19941_21_gram184_right : Option (Grid 12) := box19941_21_gram184_rightRows.map Grid.ofRows
private theorem box19941_21_gram184_right_eq : splitChild? row19941Orientation.signs box19941_21_gram183_left 0 0 4 11 (70675871172963) true = box19941_21_gram184_right := by decide +kernel

private theorem box19941_21_gram185_run : box19941_21_gram184_left.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram184_left :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram184_left

private def box19941_21_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram184_left 0 0 1 11 (47813236682661) false).map Grid.toRows)
private def box19941_21_gram185_left : Option (Grid 12) := box19941_21_gram185_leftRows.map Grid.ofRows
private theorem box19941_21_gram185_left_eq : splitChild? row19941Orientation.signs box19941_21_gram184_left 0 0 1 11 (47813236682661) false = box19941_21_gram185_left := by decide +kernel

private def box19941_21_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram184_left 0 0 1 11 (47813236682661) true).map Grid.toRows)
private def box19941_21_gram185_right : Option (Grid 12) := box19941_21_gram185_rightRows.map Grid.ofRows
private theorem box19941_21_gram185_right_eq : splitChild? row19941Orientation.signs box19941_21_gram184_left 0 0 1 11 (47813236682661) true = box19941_21_gram185_right := by decide +kernel

private def box19941_21_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram185_left.bind (run row19941Orientation.signs 6 0xb210b052b210b031b052b231))).map Grid.toRows)
private def box19941_21_gram186_run0 : Option (Grid 12) := box19941_21_gram186_run0Rows.map Grid.ofRows
private theorem box19941_21_gram186_run0_eq : (box19941_21_gram185_left.bind (run row19941Orientation.signs 6 0xb210b052b210b031b052b231)) = box19941_21_gram186_run0 := by decide +kernel

private theorem box19941_21_gram186_run : box19941_21_gram185_left.bind (run row19941Orientation.signs 6 0xb210b052b210b031b052b231) = box19941_21_gram186_run0 :=
  box19941_21_gram186_run0_eq

private def box19941_21_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram186_run0 0 0 4 11 (47813236682661) false).map Grid.toRows)
private def box19941_21_gram186_left : Option (Grid 12) := box19941_21_gram186_leftRows.map Grid.ofRows
private theorem box19941_21_gram186_left_eq : splitChild? row19941Orientation.signs box19941_21_gram186_run0 0 0 4 11 (47813236682661) false = box19941_21_gram186_left := by decide +kernel

private def box19941_21_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram186_run0 0 0 4 11 (47813236682661) true).map Grid.toRows)
private def box19941_21_gram186_right : Option (Grid 12) := box19941_21_gram186_rightRows.map Grid.ofRows
private theorem box19941_21_gram186_right_eq : splitChild? row19941Orientation.signs box19941_21_gram186_run0 0 0 4 11 (47813236682661) true = box19941_21_gram186_right := by decide +kernel

private def box19941_21_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram186_left.bind (run row19941Orientation.signs 3 0xb052b253b310))).map Grid.toRows)
private def box19941_21_gram187_run0 : Option (Grid 12) := box19941_21_gram187_run0Rows.map Grid.ofRows
private theorem box19941_21_gram187_run0_eq : (box19941_21_gram186_left.bind (run row19941Orientation.signs 3 0xb052b253b310)) = box19941_21_gram187_run0 := by decide +kernel

private theorem box19941_21_gram187_run : box19941_21_gram186_left.bind (run row19941Orientation.signs 3 0xb052b253b310) = box19941_21_gram187_run0 :=
  box19941_21_gram187_run0_eq

private def box19941_21_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram187_run0 0 0 3 11 (-103736243436342) false).map Grid.toRows)
private def box19941_21_gram187_left : Option (Grid 12) := box19941_21_gram187_leftRows.map Grid.ofRows
private theorem box19941_21_gram187_left_eq : splitChild? row19941Orientation.signs box19941_21_gram187_run0 0 0 3 11 (-103736243436342) false = box19941_21_gram187_left := by decide +kernel

private def box19941_21_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram187_run0 0 0 3 11 (-103736243436342) true).map Grid.toRows)
private def box19941_21_gram187_right : Option (Grid 12) := box19941_21_gram187_rightRows.map Grid.ofRows
private theorem box19941_21_gram187_right_eq : splitChild? row19941Orientation.signs box19941_21_gram187_run0 0 0 3 11 (-103736243436342) true = box19941_21_gram187_right := by decide +kernel

private theorem box19941_21_gram188_run : box19941_21_gram187_left.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram187_left :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram187_left

private def box19941_21_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram187_left 0 0 1 11 (36381919437510) false).map Grid.toRows)
private def box19941_21_gram188_left : Option (Grid 12) := box19941_21_gram188_leftRows.map Grid.ofRows
private theorem box19941_21_gram188_left_eq : splitChild? row19941Orientation.signs box19941_21_gram187_left 0 0 1 11 (36381919437510) false = box19941_21_gram188_left := by decide +kernel

private def box19941_21_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram187_left 0 0 1 11 (36381919437510) true).map Grid.toRows)
private def box19941_21_gram188_right : Option (Grid 12) := box19941_21_gram188_rightRows.map Grid.ofRows
private theorem box19941_21_gram188_right_eq : splitChild? row19941Orientation.signs box19941_21_gram187_left 0 0 1 11 (36381919437510) true = box19941_21_gram188_right := by decide +kernel

private def box19941_21_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram188_left.bind (run row19941Orientation.signs 10 0x52b3b25353626532321021533251532121b0b031))).map Grid.toRows)
private def box19941_21_gram189_run0 : Option (Grid 12) := box19941_21_gram189_run0Rows.map Grid.ofRows
private theorem box19941_21_gram189_run0_eq : (box19941_21_gram188_left.bind (run row19941Orientation.signs 10 0x52b3b25353626532321021533251532121b0b031)) = box19941_21_gram189_run0 := by decide +kernel

private theorem box19941_21_gram189_run : box19941_21_gram188_left.bind (run row19941Orientation.signs 10 0x52b3b25353626532321021533251532121b0b031) = box19941_21_gram189_run0 :=
  box19941_21_gram189_run0_eq

def box19941_21_gram189 : Tree 12 := .close 10 0x52b3b25353626532321021533251532121b0b031
private theorem box19941_21_gram189_checked : box19941_21_gram189.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram188_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram189_run (by decide +kernel)

private def box19941_21_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram188_right.bind (run row19941Orientation.signs 2 0x10b3b051))).map Grid.toRows)
private def box19941_21_gram190_run0 : Option (Grid 12) := box19941_21_gram190_run0Rows.map Grid.ofRows
private theorem box19941_21_gram190_run0_eq : (box19941_21_gram188_right.bind (run row19941Orientation.signs 2 0x10b3b051)) = box19941_21_gram190_run0 := by decide +kernel

private theorem box19941_21_gram190_run : box19941_21_gram188_right.bind (run row19941Orientation.signs 2 0x10b3b051) = box19941_21_gram190_run0 :=
  box19941_21_gram190_run0_eq

def box19941_21_gram190 : Tree 12 := .close 2 0x10b3b051
private theorem box19941_21_gram190_checked : box19941_21_gram190.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram188_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram190_run (by decide +kernel)

def box19941_21_gram188 : Tree 12 := .split 0 0x0 1 11 (36381919437510) box19941_21_gram189 box19941_21_gram190
private theorem box19941_21_gram188_checked : box19941_21_gram188.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram187_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram188_run box19941_21_gram188_left_eq box19941_21_gram188_right_eq box19941_21_gram189_checked box19941_21_gram190_checked

private def box19941_21_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram187_right.bind (run row19941Orientation.signs 1 0x10b3))).map Grid.toRows)
private def box19941_21_gram191_run0 : Option (Grid 12) := box19941_21_gram191_run0Rows.map Grid.ofRows
private theorem box19941_21_gram191_run0_eq : (box19941_21_gram187_right.bind (run row19941Orientation.signs 1 0x10b3)) = box19941_21_gram191_run0 := by decide +kernel

private theorem box19941_21_gram191_run : box19941_21_gram187_right.bind (run row19941Orientation.signs 1 0x10b3) = box19941_21_gram191_run0 :=
  box19941_21_gram191_run0_eq

def box19941_21_gram191 : Tree 12 := .close 1 0x10b3
private theorem box19941_21_gram191_checked : box19941_21_gram191.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram187_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram191_run (by decide +kernel)

def box19941_21_gram187 : Tree 12 := .split 3 0xb052b253b310 3 11 (-103736243436342) box19941_21_gram188 box19941_21_gram191
private theorem box19941_21_gram187_checked : box19941_21_gram187.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram186_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram187_run box19941_21_gram187_left_eq box19941_21_gram187_right_eq box19941_21_gram188_checked box19941_21_gram191_checked

private def box19941_21_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram186_right.bind (run row19941Orientation.signs 3 0xb052b253b310))).map Grid.toRows)
private def box19941_21_gram192_run0 : Option (Grid 12) := box19941_21_gram192_run0Rows.map Grid.ofRows
private theorem box19941_21_gram192_run0_eq : (box19941_21_gram186_right.bind (run row19941Orientation.signs 3 0xb052b253b310)) = box19941_21_gram192_run0 := by decide +kernel

private theorem box19941_21_gram192_run : box19941_21_gram186_right.bind (run row19941Orientation.signs 3 0xb052b253b310) = box19941_21_gram192_run0 :=
  box19941_21_gram192_run0_eq

private def box19941_21_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram192_run0 0 0 3 11 (-103736243436342) false).map Grid.toRows)
private def box19941_21_gram192_left : Option (Grid 12) := box19941_21_gram192_leftRows.map Grid.ofRows
private theorem box19941_21_gram192_left_eq : splitChild? row19941Orientation.signs box19941_21_gram192_run0 0 0 3 11 (-103736243436342) false = box19941_21_gram192_left := by decide +kernel

private def box19941_21_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram192_run0 0 0 3 11 (-103736243436342) true).map Grid.toRows)
private def box19941_21_gram192_right : Option (Grid 12) := box19941_21_gram192_rightRows.map Grid.ofRows
private theorem box19941_21_gram192_right_eq : splitChild? row19941Orientation.signs box19941_21_gram192_run0 0 0 3 11 (-103736243436342) true = box19941_21_gram192_right := by decide +kernel

private theorem box19941_21_gram193_run : box19941_21_gram192_left.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram192_left :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram192_left

private def box19941_21_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram192_left 0 0 4 11 (59244553927812) false).map Grid.toRows)
private def box19941_21_gram193_left : Option (Grid 12) := box19941_21_gram193_leftRows.map Grid.ofRows
private theorem box19941_21_gram193_left_eq : splitChild? row19941Orientation.signs box19941_21_gram192_left 0 0 4 11 (59244553927812) false = box19941_21_gram193_left := by decide +kernel

private def box19941_21_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram192_left 0 0 4 11 (59244553927812) true).map Grid.toRows)
private def box19941_21_gram193_right : Option (Grid 12) := box19941_21_gram193_rightRows.map Grid.ofRows
private theorem box19941_21_gram193_right_eq : splitChild? row19941Orientation.signs box19941_21_gram192_left 0 0 4 11 (59244553927812) true = box19941_21_gram193_right := by decide +kernel

private theorem box19941_21_gram194_run : box19941_21_gram193_left.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram193_left :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram193_left

private def box19941_21_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram193_left 0 0 1 11 (36381919437510) false).map Grid.toRows)
private def box19941_21_gram194_left : Option (Grid 12) := box19941_21_gram194_leftRows.map Grid.ofRows
private theorem box19941_21_gram194_left_eq : splitChild? row19941Orientation.signs box19941_21_gram193_left 0 0 1 11 (36381919437510) false = box19941_21_gram194_left := by decide +kernel

private def box19941_21_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram193_left 0 0 1 11 (36381919437510) true).map Grid.toRows)
private def box19941_21_gram194_right : Option (Grid 12) := box19941_21_gram194_rightRows.map Grid.ofRows
private theorem box19941_21_gram194_right_eq : splitChild? row19941Orientation.signs box19941_21_gram193_left 0 0 1 11 (36381919437510) true = box19941_21_gram194_right := by decide +kernel

private def box19941_21_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram194_left.bind (run row19941Orientation.signs 10 0x52b3b25353626532321021533251532121b0b031))).map Grid.toRows)
private def box19941_21_gram195_run0 : Option (Grid 12) := box19941_21_gram195_run0Rows.map Grid.ofRows
private theorem box19941_21_gram195_run0_eq : (box19941_21_gram194_left.bind (run row19941Orientation.signs 10 0x52b3b25353626532321021533251532121b0b031)) = box19941_21_gram195_run0 := by decide +kernel

private theorem box19941_21_gram195_run : box19941_21_gram194_left.bind (run row19941Orientation.signs 10 0x52b3b25353626532321021533251532121b0b031) = box19941_21_gram195_run0 :=
  box19941_21_gram195_run0_eq

def box19941_21_gram195 : Tree 12 := .close 10 0x52b3b25353626532321021533251532121b0b031
private theorem box19941_21_gram195_checked : box19941_21_gram195.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram194_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram195_run (by decide +kernel)

private def box19941_21_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram194_right.bind (run row19941Orientation.signs 2 0x10b3b051))).map Grid.toRows)
private def box19941_21_gram196_run0 : Option (Grid 12) := box19941_21_gram196_run0Rows.map Grid.ofRows
private theorem box19941_21_gram196_run0_eq : (box19941_21_gram194_right.bind (run row19941Orientation.signs 2 0x10b3b051)) = box19941_21_gram196_run0 := by decide +kernel

private theorem box19941_21_gram196_run : box19941_21_gram194_right.bind (run row19941Orientation.signs 2 0x10b3b051) = box19941_21_gram196_run0 :=
  box19941_21_gram196_run0_eq

def box19941_21_gram196 : Tree 12 := .close 2 0x10b3b051
private theorem box19941_21_gram196_checked : box19941_21_gram196.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram194_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram196_run (by decide +kernel)

def box19941_21_gram194 : Tree 12 := .split 0 0x0 1 11 (36381919437510) box19941_21_gram195 box19941_21_gram196
private theorem box19941_21_gram194_checked : box19941_21_gram194.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram193_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram194_run box19941_21_gram194_left_eq box19941_21_gram194_right_eq box19941_21_gram195_checked box19941_21_gram196_checked

private theorem box19941_21_gram197_run : box19941_21_gram193_right.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram193_right :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram193_right

private def box19941_21_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram193_right 0 0 1 11 (36381919437510) false).map Grid.toRows)
private def box19941_21_gram197_left : Option (Grid 12) := box19941_21_gram197_leftRows.map Grid.ofRows
private theorem box19941_21_gram197_left_eq : splitChild? row19941Orientation.signs box19941_21_gram193_right 0 0 1 11 (36381919437510) false = box19941_21_gram197_left := by decide +kernel

private def box19941_21_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram193_right 0 0 1 11 (36381919437510) true).map Grid.toRows)
private def box19941_21_gram197_right : Option (Grid 12) := box19941_21_gram197_rightRows.map Grid.ofRows
private theorem box19941_21_gram197_right_eq : splitChild? row19941Orientation.signs box19941_21_gram193_right 0 0 1 11 (36381919437510) true = box19941_21_gram197_right := by decide +kernel

private def box19941_21_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram197_left.bind (run row19941Orientation.signs 10 0x52b3b25353626532321021533251532121b0b031))).map Grid.toRows)
private def box19941_21_gram198_run0 : Option (Grid 12) := box19941_21_gram198_run0Rows.map Grid.ofRows
private theorem box19941_21_gram198_run0_eq : (box19941_21_gram197_left.bind (run row19941Orientation.signs 10 0x52b3b25353626532321021533251532121b0b031)) = box19941_21_gram198_run0 := by decide +kernel

private theorem box19941_21_gram198_run : box19941_21_gram197_left.bind (run row19941Orientation.signs 10 0x52b3b25353626532321021533251532121b0b031) = box19941_21_gram198_run0 :=
  box19941_21_gram198_run0_eq

def box19941_21_gram198 : Tree 12 := .close 10 0x52b3b25353626532321021533251532121b0b031
private theorem box19941_21_gram198_checked : box19941_21_gram198.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram197_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram198_run (by decide +kernel)

private def box19941_21_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram197_right.bind (run row19941Orientation.signs 2 0x10b3b051))).map Grid.toRows)
private def box19941_21_gram199_run0 : Option (Grid 12) := box19941_21_gram199_run0Rows.map Grid.ofRows
private theorem box19941_21_gram199_run0_eq : (box19941_21_gram197_right.bind (run row19941Orientation.signs 2 0x10b3b051)) = box19941_21_gram199_run0 := by decide +kernel

private theorem box19941_21_gram199_run : box19941_21_gram197_right.bind (run row19941Orientation.signs 2 0x10b3b051) = box19941_21_gram199_run0 :=
  box19941_21_gram199_run0_eq

def box19941_21_gram199 : Tree 12 := .close 2 0x10b3b051
private theorem box19941_21_gram199_checked : box19941_21_gram199.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram197_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram199_run (by decide +kernel)

def box19941_21_gram197 : Tree 12 := .split 0 0x0 1 11 (36381919437510) box19941_21_gram198 box19941_21_gram199
private theorem box19941_21_gram197_checked : box19941_21_gram197.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram193_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram197_run box19941_21_gram197_left_eq box19941_21_gram197_right_eq box19941_21_gram198_checked box19941_21_gram199_checked

def box19941_21_gram193 : Tree 12 := .split 0 0x0 4 11 (59244553927812) box19941_21_gram194 box19941_21_gram197
private theorem box19941_21_gram193_checked : box19941_21_gram193.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram192_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram193_run box19941_21_gram193_left_eq box19941_21_gram193_right_eq box19941_21_gram194_checked box19941_21_gram197_checked

private def box19941_21_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram192_right.bind (run row19941Orientation.signs 1 0x10b3))).map Grid.toRows)
private def box19941_21_gram200_run0 : Option (Grid 12) := box19941_21_gram200_run0Rows.map Grid.ofRows
private theorem box19941_21_gram200_run0_eq : (box19941_21_gram192_right.bind (run row19941Orientation.signs 1 0x10b3)) = box19941_21_gram200_run0 := by decide +kernel

private theorem box19941_21_gram200_run : box19941_21_gram192_right.bind (run row19941Orientation.signs 1 0x10b3) = box19941_21_gram200_run0 :=
  box19941_21_gram200_run0_eq

def box19941_21_gram200 : Tree 12 := .close 1 0x10b3
private theorem box19941_21_gram200_checked : box19941_21_gram200.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram192_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram200_run (by decide +kernel)

def box19941_21_gram192 : Tree 12 := .split 3 0xb052b253b310 3 11 (-103736243436342) box19941_21_gram193 box19941_21_gram200
private theorem box19941_21_gram192_checked : box19941_21_gram192.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram186_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram192_run box19941_21_gram192_left_eq box19941_21_gram192_right_eq box19941_21_gram193_checked box19941_21_gram200_checked

def box19941_21_gram186 : Tree 12 := .split 6 0xb210b052b210b031b052b231 4 11 (47813236682661) box19941_21_gram187 box19941_21_gram192
private theorem box19941_21_gram186_checked : box19941_21_gram186.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram185_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram186_run box19941_21_gram186_left_eq box19941_21_gram186_right_eq box19941_21_gram187_checked box19941_21_gram192_checked

private def box19941_21_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram185_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_21_gram201_run0 : Option (Grid 12) := box19941_21_gram201_run0Rows.map Grid.ofRows
private theorem box19941_21_gram201_run0_eq : (box19941_21_gram185_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_21_gram201_run0 := by decide +kernel

private theorem box19941_21_gram201_run : box19941_21_gram185_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_21_gram201_run0 :=
  box19941_21_gram201_run0_eq

private def box19941_21_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram201_run0 0 0 3 11 (-93538505663266) false).map Grid.toRows)
private def box19941_21_gram201_left : Option (Grid 12) := box19941_21_gram201_leftRows.map Grid.ofRows
private theorem box19941_21_gram201_left_eq : splitChild? row19941Orientation.signs box19941_21_gram201_run0 0 0 3 11 (-93538505663266) false = box19941_21_gram201_left := by decide +kernel

private def box19941_21_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram201_run0 0 0 3 11 (-93538505663266) true).map Grid.toRows)
private def box19941_21_gram201_right : Option (Grid 12) := box19941_21_gram201_rightRows.map Grid.ofRows
private theorem box19941_21_gram201_right_eq : splitChild? row19941Orientation.signs box19941_21_gram201_run0 0 0 3 11 (-93538505663266) true = box19941_21_gram201_right := by decide +kernel

private theorem box19941_21_gram202_run : box19941_21_gram201_left.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram201_left :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram201_left

private def box19941_21_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram201_left 0 0 4 11 (47813236682661) false).map Grid.toRows)
private def box19941_21_gram202_left : Option (Grid 12) := box19941_21_gram202_leftRows.map Grid.ofRows
private theorem box19941_21_gram202_left_eq : splitChild? row19941Orientation.signs box19941_21_gram201_left 0 0 4 11 (47813236682661) false = box19941_21_gram202_left := by decide +kernel

private def box19941_21_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram201_left 0 0 4 11 (47813236682661) true).map Grid.toRows)
private def box19941_21_gram202_right : Option (Grid 12) := box19941_21_gram202_rightRows.map Grid.ofRows
private theorem box19941_21_gram202_right_eq : splitChild? row19941Orientation.signs box19941_21_gram201_left 0 0 4 11 (47813236682661) true = box19941_21_gram202_right := by decide +kernel

private def box19941_21_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram202_left.bind (run row19941Orientation.signs 7 0x54b3b453543143b143ba43b554b1))).map Grid.toRows)
private def box19941_21_gram203_run0 : Option (Grid 12) := box19941_21_gram203_run0Rows.map Grid.ofRows
private theorem box19941_21_gram203_run0_eq : (box19941_21_gram202_left.bind (run row19941Orientation.signs 7 0x54b3b453543143b143ba43b554b1)) = box19941_21_gram203_run0 := by decide +kernel

private theorem box19941_21_gram203_run : box19941_21_gram202_left.bind (run row19941Orientation.signs 7 0x54b3b453543143b143ba43b554b1) = box19941_21_gram203_run0 :=
  box19941_21_gram203_run0_eq

def box19941_21_gram203 : Tree 12 := .close 7 0x54b3b453543143b143ba43b554b1
private theorem box19941_21_gram203_checked : box19941_21_gram203.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram202_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram203_run (by decide +kernel)

private def box19941_21_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram202_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_21_gram204_run0 : Option (Grid 12) := box19941_21_gram204_run0Rows.map Grid.ofRows
private theorem box19941_21_gram204_run0_eq : (box19941_21_gram202_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_21_gram204_run0 := by decide +kernel

private theorem box19941_21_gram204_run : box19941_21_gram202_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_21_gram204_run0 :=
  box19941_21_gram204_run0_eq

private def box19941_21_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram204_run0 0 0 1 11 (59244553927812) false).map Grid.toRows)
private def box19941_21_gram204_left : Option (Grid 12) := box19941_21_gram204_leftRows.map Grid.ofRows
private theorem box19941_21_gram204_left_eq : splitChild? row19941Orientation.signs box19941_21_gram204_run0 0 0 1 11 (59244553927812) false = box19941_21_gram204_left := by decide +kernel

private def box19941_21_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram204_run0 0 0 1 11 (59244553927812) true).map Grid.toRows)
private def box19941_21_gram204_right : Option (Grid 12) := box19941_21_gram204_rightRows.map Grid.ofRows
private theorem box19941_21_gram204_right_eq : splitChild? row19941Orientation.signs box19941_21_gram204_run0 0 0 1 11 (59244553927812) true = box19941_21_gram204_right := by decide +kernel

private def box19941_21_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram204_left.bind (run row19941Orientation.signs 5 0xb43143ba43b554b1a3b1))).map Grid.toRows)
private def box19941_21_gram205_run0 : Option (Grid 12) := box19941_21_gram205_run0Rows.map Grid.ofRows
private theorem box19941_21_gram205_run0_eq : (box19941_21_gram204_left.bind (run row19941Orientation.signs 5 0xb43143ba43b554b1a3b1)) = box19941_21_gram205_run0 := by decide +kernel

private theorem box19941_21_gram205_run : box19941_21_gram204_left.bind (run row19941Orientation.signs 5 0xb43143ba43b554b1a3b1) = box19941_21_gram205_run0 :=
  box19941_21_gram205_run0_eq

def box19941_21_gram205 : Tree 12 := .close 5 0xb43143ba43b554b1a3b1
private theorem box19941_21_gram205_checked : box19941_21_gram205.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram204_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram205_run (by decide +kernel)

private def box19941_21_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram204_right.bind (run row19941Orientation.signs 3 0x43baa3b1b051))).map Grid.toRows)
private def box19941_21_gram206_run0 : Option (Grid 12) := box19941_21_gram206_run0Rows.map Grid.ofRows
private theorem box19941_21_gram206_run0_eq : (box19941_21_gram204_right.bind (run row19941Orientation.signs 3 0x43baa3b1b051)) = box19941_21_gram206_run0 := by decide +kernel

private theorem box19941_21_gram206_run : box19941_21_gram204_right.bind (run row19941Orientation.signs 3 0x43baa3b1b051) = box19941_21_gram206_run0 :=
  box19941_21_gram206_run0_eq

private def box19941_21_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram206_run0 0 0 4 11 (59244553927812) false).map Grid.toRows)
private def box19941_21_gram206_left : Option (Grid 12) := box19941_21_gram206_leftRows.map Grid.ofRows
private theorem box19941_21_gram206_left_eq : splitChild? row19941Orientation.signs box19941_21_gram206_run0 0 0 4 11 (59244553927812) false = box19941_21_gram206_left := by decide +kernel

private def box19941_21_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram206_run0 0 0 4 11 (59244553927812) true).map Grid.toRows)
private def box19941_21_gram206_right : Option (Grid 12) := box19941_21_gram206_rightRows.map Grid.ofRows
private theorem box19941_21_gram206_right_eq : splitChild? row19941Orientation.signs box19941_21_gram206_run0 0 0 4 11 (59244553927812) true = box19941_21_gram206_right := by decide +kernel

private def box19941_21_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram206_left.bind (run row19941Orientation.signs 3 0x10b3b04343b1))).map Grid.toRows)
private def box19941_21_gram207_run0 : Option (Grid 12) := box19941_21_gram207_run0Rows.map Grid.ofRows
private theorem box19941_21_gram207_run0_eq : (box19941_21_gram206_left.bind (run row19941Orientation.signs 3 0x10b3b04343b1)) = box19941_21_gram207_run0 := by decide +kernel

private theorem box19941_21_gram207_run : box19941_21_gram206_left.bind (run row19941Orientation.signs 3 0x10b3b04343b1) = box19941_21_gram207_run0 :=
  box19941_21_gram207_run0_eq

def box19941_21_gram207 : Tree 12 := .close 3 0x10b3b04343b1
private theorem box19941_21_gram207_checked : box19941_21_gram207.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram206_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram207_run (by decide +kernel)

private def box19941_21_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram206_right.bind (run row19941Orientation.signs 4 0x10b3b04343b143ba))).map Grid.toRows)
private def box19941_21_gram208_run0 : Option (Grid 12) := box19941_21_gram208_run0Rows.map Grid.ofRows
private theorem box19941_21_gram208_run0_eq : (box19941_21_gram206_right.bind (run row19941Orientation.signs 4 0x10b3b04343b143ba)) = box19941_21_gram208_run0 := by decide +kernel

private theorem box19941_21_gram208_run : box19941_21_gram206_right.bind (run row19941Orientation.signs 4 0x10b3b04343b143ba) = box19941_21_gram208_run0 :=
  box19941_21_gram208_run0_eq

def box19941_21_gram208 : Tree 12 := .close 4 0x10b3b04343b143ba
private theorem box19941_21_gram208_checked : box19941_21_gram208.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram206_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram208_run (by decide +kernel)

def box19941_21_gram206 : Tree 12 := .split 3 0x43baa3b1b051 4 11 (59244553927812) box19941_21_gram207 box19941_21_gram208
private theorem box19941_21_gram206_checked : box19941_21_gram206.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram204_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram206_run box19941_21_gram206_left_eq box19941_21_gram206_right_eq box19941_21_gram207_checked box19941_21_gram208_checked

def box19941_21_gram204 : Tree 12 := .split 1 0xa1b4 1 11 (59244553927812) box19941_21_gram205 box19941_21_gram206
private theorem box19941_21_gram204_checked : box19941_21_gram204.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram202_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram204_run box19941_21_gram204_left_eq box19941_21_gram204_right_eq box19941_21_gram205_checked box19941_21_gram206_checked

def box19941_21_gram202 : Tree 12 := .split 0 0x0 4 11 (47813236682661) box19941_21_gram203 box19941_21_gram204
private theorem box19941_21_gram202_checked : box19941_21_gram202.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram201_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram202_run box19941_21_gram202_left_eq box19941_21_gram202_right_eq box19941_21_gram203_checked box19941_21_gram204_checked

private def box19941_21_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram201_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_21_gram209_run0 : Option (Grid 12) := box19941_21_gram209_run0Rows.map Grid.ofRows
private theorem box19941_21_gram209_run0_eq : (box19941_21_gram201_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_21_gram209_run0 := by decide +kernel

private theorem box19941_21_gram209_run : box19941_21_gram201_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_21_gram209_run0 :=
  box19941_21_gram209_run0_eq

def box19941_21_gram209 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_21_gram209_checked : box19941_21_gram209.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram201_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram209_run (by decide +kernel)

def box19941_21_gram201 : Tree 12 := .split 1 0xb051 3 11 (-93538505663266) box19941_21_gram202 box19941_21_gram209
private theorem box19941_21_gram201_checked : box19941_21_gram201.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram185_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram201_run box19941_21_gram201_left_eq box19941_21_gram201_right_eq box19941_21_gram202_checked box19941_21_gram209_checked

def box19941_21_gram185 : Tree 12 := .split 0 0x0 1 11 (47813236682661) box19941_21_gram186 box19941_21_gram201
private theorem box19941_21_gram185_checked : box19941_21_gram185.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram184_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram185_run box19941_21_gram185_left_eq box19941_21_gram185_right_eq box19941_21_gram186_checked box19941_21_gram201_checked

private theorem box19941_21_gram210_run : box19941_21_gram184_right.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram184_right :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram184_right

private def box19941_21_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram184_right 0 0 4 11 (93538505663265) false).map Grid.toRows)
private def box19941_21_gram210_left : Option (Grid 12) := box19941_21_gram210_leftRows.map Grid.ofRows
private theorem box19941_21_gram210_left_eq : splitChild? row19941Orientation.signs box19941_21_gram184_right 0 0 4 11 (93538505663265) false = box19941_21_gram210_left := by decide +kernel

private def box19941_21_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram184_right 0 0 4 11 (93538505663265) true).map Grid.toRows)
private def box19941_21_gram210_right : Option (Grid 12) := box19941_21_gram210_rightRows.map Grid.ofRows
private theorem box19941_21_gram210_right_eq : splitChild? row19941Orientation.signs box19941_21_gram184_right 0 0 4 11 (93538505663265) true = box19941_21_gram210_right := by decide +kernel

private theorem box19941_21_gram211_run : box19941_21_gram210_left.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram210_left :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram210_left

private def box19941_21_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram210_left 0 0 1 11 (47813236682661) false).map Grid.toRows)
private def box19941_21_gram211_left : Option (Grid 12) := box19941_21_gram211_leftRows.map Grid.ofRows
private theorem box19941_21_gram211_left_eq : splitChild? row19941Orientation.signs box19941_21_gram210_left 0 0 1 11 (47813236682661) false = box19941_21_gram211_left := by decide +kernel

private def box19941_21_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram210_left 0 0 1 11 (47813236682661) true).map Grid.toRows)
private def box19941_21_gram211_right : Option (Grid 12) := box19941_21_gram211_rightRows.map Grid.ofRows
private theorem box19941_21_gram211_right_eq : splitChild? row19941Orientation.signs box19941_21_gram210_left 0 0 1 11 (47813236682661) true = box19941_21_gram211_right := by decide +kernel

private def box19941_21_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram211_left.bind (run row19941Orientation.signs 11 0xb253b310b210b052b21043baa3b1b031a1b4b052b231))).map Grid.toRows)
private def box19941_21_gram212_run0 : Option (Grid 12) := box19941_21_gram212_run0Rows.map Grid.ofRows
private theorem box19941_21_gram212_run0_eq : (box19941_21_gram211_left.bind (run row19941Orientation.signs 11 0xb253b310b210b052b21043baa3b1b031a1b4b052b231)) = box19941_21_gram212_run0 := by decide +kernel

private theorem box19941_21_gram212_run : box19941_21_gram211_left.bind (run row19941Orientation.signs 11 0xb253b310b210b052b21043baa3b1b031a1b4b052b231) = box19941_21_gram212_run0 :=
  box19941_21_gram212_run0_eq

private def box19941_21_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram212_run0 0 0 3 11 (-103734176836139) false).map Grid.toRows)
private def box19941_21_gram212_left : Option (Grid 12) := box19941_21_gram212_leftRows.map Grid.ofRows
private theorem box19941_21_gram212_left_eq : splitChild? row19941Orientation.signs box19941_21_gram212_run0 0 0 3 11 (-103734176836139) false = box19941_21_gram212_left := by decide +kernel

private def box19941_21_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram212_run0 0 0 3 11 (-103734176836139) true).map Grid.toRows)
private def box19941_21_gram212_right : Option (Grid 12) := box19941_21_gram212_rightRows.map Grid.ofRows
private theorem box19941_21_gram212_right_eq : splitChild? row19941Orientation.signs box19941_21_gram212_run0 0 0 3 11 (-103734176836139) true = box19941_21_gram212_right := by decide +kernel

private theorem box19941_21_gram213_run : box19941_21_gram212_left.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram212_left :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram212_left

private def box19941_21_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram212_left 0 0 4 11 (82107188418114) false).map Grid.toRows)
private def box19941_21_gram213_left : Option (Grid 12) := box19941_21_gram213_leftRows.map Grid.ofRows
private theorem box19941_21_gram213_left_eq : splitChild? row19941Orientation.signs box19941_21_gram212_left 0 0 4 11 (82107188418114) false = box19941_21_gram213_left := by decide +kernel

private def box19941_21_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram212_left 0 0 4 11 (82107188418114) true).map Grid.toRows)
private def box19941_21_gram213_right : Option (Grid 12) := box19941_21_gram213_rightRows.map Grid.ofRows
private theorem box19941_21_gram213_right_eq : splitChild? row19941Orientation.signs box19941_21_gram212_left 0 0 4 11 (82107188418114) true = box19941_21_gram213_right := by decide +kernel

private def box19941_21_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram213_left.bind (run row19941Orientation.signs 1 0xb052))).map Grid.toRows)
private def box19941_21_gram214_run0 : Option (Grid 12) := box19941_21_gram214_run0Rows.map Grid.ofRows
private theorem box19941_21_gram214_run0_eq : (box19941_21_gram213_left.bind (run row19941Orientation.signs 1 0xb052)) = box19941_21_gram214_run0 := by decide +kernel

private theorem box19941_21_gram214_run : box19941_21_gram213_left.bind (run row19941Orientation.signs 1 0xb052) = box19941_21_gram214_run0 :=
  box19941_21_gram214_run0_eq

private def box19941_21_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram214_run0 0 0 1 11 (36381919437510) false).map Grid.toRows)
private def box19941_21_gram214_left : Option (Grid 12) := box19941_21_gram214_leftRows.map Grid.ofRows
private theorem box19941_21_gram214_left_eq : splitChild? row19941Orientation.signs box19941_21_gram214_run0 0 0 1 11 (36381919437510) false = box19941_21_gram214_left := by decide +kernel

private def box19941_21_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram214_run0 0 0 1 11 (36381919437510) true).map Grid.toRows)
private def box19941_21_gram214_right : Option (Grid 12) := box19941_21_gram214_rightRows.map Grid.ofRows
private theorem box19941_21_gram214_right_eq : splitChild? row19941Orientation.signs box19941_21_gram214_run0 0 0 1 11 (36381919437510) true = box19941_21_gram214_right := by decide +kernel

private def box19941_21_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram214_left.bind (run row19941Orientation.signs 10 0x52b3b25353626532321021533251532121b0b031))).map Grid.toRows)
private def box19941_21_gram215_run0 : Option (Grid 12) := box19941_21_gram215_run0Rows.map Grid.ofRows
private theorem box19941_21_gram215_run0_eq : (box19941_21_gram214_left.bind (run row19941Orientation.signs 10 0x52b3b25353626532321021533251532121b0b031)) = box19941_21_gram215_run0 := by decide +kernel

private theorem box19941_21_gram215_run : box19941_21_gram214_left.bind (run row19941Orientation.signs 10 0x52b3b25353626532321021533251532121b0b031) = box19941_21_gram215_run0 :=
  box19941_21_gram215_run0_eq

def box19941_21_gram215 : Tree 12 := .close 10 0x52b3b25353626532321021533251532121b0b031
private theorem box19941_21_gram215_checked : box19941_21_gram215.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram214_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram215_run (by decide +kernel)

private def box19941_21_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram214_right.bind (run row19941Orientation.signs 2 0x10b3b051))).map Grid.toRows)
private def box19941_21_gram216_run0 : Option (Grid 12) := box19941_21_gram216_run0Rows.map Grid.ofRows
private theorem box19941_21_gram216_run0_eq : (box19941_21_gram214_right.bind (run row19941Orientation.signs 2 0x10b3b051)) = box19941_21_gram216_run0 := by decide +kernel

private theorem box19941_21_gram216_run : box19941_21_gram214_right.bind (run row19941Orientation.signs 2 0x10b3b051) = box19941_21_gram216_run0 :=
  box19941_21_gram216_run0_eq

def box19941_21_gram216 : Tree 12 := .close 2 0x10b3b051
private theorem box19941_21_gram216_checked : box19941_21_gram216.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram214_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram216_run (by decide +kernel)

def box19941_21_gram214 : Tree 12 := .split 1 0xb052 1 11 (36381919437510) box19941_21_gram215 box19941_21_gram216
private theorem box19941_21_gram214_checked : box19941_21_gram214.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram213_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram214_run box19941_21_gram214_left_eq box19941_21_gram214_right_eq box19941_21_gram215_checked box19941_21_gram216_checked

private def box19941_21_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram213_right.bind (run row19941Orientation.signs 13 0xb253215321b03210b07370b121b0b073b05270b1b7a1a1b4b253))).map Grid.toRows)
private def box19941_21_gram217_run0 : Option (Grid 12) := box19941_21_gram217_run0Rows.map Grid.ofRows
private theorem box19941_21_gram217_run0_eq : (box19941_21_gram213_right.bind (run row19941Orientation.signs 13 0xb253215321b03210b07370b121b0b073b05270b1b7a1a1b4b253)) = box19941_21_gram217_run0 := by decide +kernel

private theorem box19941_21_gram217_run : box19941_21_gram213_right.bind (run row19941Orientation.signs 13 0xb253215321b03210b07370b121b0b073b05270b1b7a1a1b4b253) = box19941_21_gram217_run0 :=
  box19941_21_gram217_run0_eq

private def box19941_21_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram217_run0 0 0 1 11 (36381919437510) false).map Grid.toRows)
private def box19941_21_gram217_left : Option (Grid 12) := box19941_21_gram217_leftRows.map Grid.ofRows
private theorem box19941_21_gram217_left_eq : splitChild? row19941Orientation.signs box19941_21_gram217_run0 0 0 1 11 (36381919437510) false = box19941_21_gram217_left := by decide +kernel

private def box19941_21_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram217_run0 0 0 1 11 (36381919437510) true).map Grid.toRows)
private def box19941_21_gram217_right : Option (Grid 12) := box19941_21_gram217_rightRows.map Grid.ofRows
private theorem box19941_21_gram217_right_eq : splitChild? row19941Orientation.signs box19941_21_gram217_run0 0 0 1 11 (36381919437510) true = box19941_21_gram217_right := by decide +kernel

private def box19941_21_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram217_left.bind (run row19941Orientation.signs 19 0xb2535362532121b03210b25321535362b05265323251532121b0b253b05253b1b03163203210))).map Grid.toRows)
private def box19941_21_gram218_run0 : Option (Grid 12) := box19941_21_gram218_run0Rows.map Grid.ofRows
private theorem box19941_21_gram218_run0_eq : (box19941_21_gram217_left.bind (run row19941Orientation.signs 19 0xb2535362532121b03210b25321535362b05265323251532121b0b253b05253b1b03163203210)) = box19941_21_gram218_run0 := by decide +kernel

private theorem box19941_21_gram218_run : box19941_21_gram217_left.bind (run row19941Orientation.signs 19 0xb2535362532121b03210b25321535362b05265323251532121b0b253b05253b1b03163203210) = box19941_21_gram218_run0 :=
  box19941_21_gram218_run0_eq

def box19941_21_gram218 : Tree 12 := .close 19 0xb2535362532121b03210b25321535362b05265323251532121b0b253b05253b1b03163203210
private theorem box19941_21_gram218_checked : box19941_21_gram218.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram217_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram218_run (by decide +kernel)

private def box19941_21_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram217_right.bind (run row19941Orientation.signs 3 0xb45354b143b1))).map Grid.toRows)
private def box19941_21_gram219_run0 : Option (Grid 12) := box19941_21_gram219_run0Rows.map Grid.ofRows
private theorem box19941_21_gram219_run0_eq : (box19941_21_gram217_right.bind (run row19941Orientation.signs 3 0xb45354b143b1)) = box19941_21_gram219_run0 := by decide +kernel

private theorem box19941_21_gram219_run : box19941_21_gram217_right.bind (run row19941Orientation.signs 3 0xb45354b143b1) = box19941_21_gram219_run0 :=
  box19941_21_gram219_run0_eq

def box19941_21_gram219 : Tree 12 := .close 3 0xb45354b143b1
private theorem box19941_21_gram219_checked : box19941_21_gram219.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram217_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram219_run (by decide +kernel)

def box19941_21_gram217 : Tree 12 := .split 13 0xb253215321b03210b07370b121b0b073b05270b1b7a1a1b4b253 1 11 (36381919437510) box19941_21_gram218 box19941_21_gram219
private theorem box19941_21_gram217_checked : box19941_21_gram217.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram213_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram217_run box19941_21_gram217_left_eq box19941_21_gram217_right_eq box19941_21_gram218_checked box19941_21_gram219_checked

def box19941_21_gram213 : Tree 12 := .split 0 0x0 4 11 (82107188418114) box19941_21_gram214 box19941_21_gram217
private theorem box19941_21_gram213_checked : box19941_21_gram213.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram212_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram213_run box19941_21_gram213_left_eq box19941_21_gram213_right_eq box19941_21_gram214_checked box19941_21_gram217_checked

private def box19941_21_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram212_right.bind (run row19941Orientation.signs 2 0x10b3b052))).map Grid.toRows)
private def box19941_21_gram220_run0 : Option (Grid 12) := box19941_21_gram220_run0Rows.map Grid.ofRows
private theorem box19941_21_gram220_run0_eq : (box19941_21_gram212_right.bind (run row19941Orientation.signs 2 0x10b3b052)) = box19941_21_gram220_run0 := by decide +kernel

private theorem box19941_21_gram220_run : box19941_21_gram212_right.bind (run row19941Orientation.signs 2 0x10b3b052) = box19941_21_gram220_run0 :=
  box19941_21_gram220_run0_eq

def box19941_21_gram220 : Tree 12 := .close 2 0x10b3b052
private theorem box19941_21_gram220_checked : box19941_21_gram220.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram212_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram220_run (by decide +kernel)

def box19941_21_gram212 : Tree 12 := .split 11 0xb253b310b210b052b21043baa3b1b031a1b4b052b231 3 11 (-103734176836139) box19941_21_gram213 box19941_21_gram220
private theorem box19941_21_gram212_checked : box19941_21_gram212.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram211_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram212_run box19941_21_gram212_left_eq box19941_21_gram212_right_eq box19941_21_gram213_checked box19941_21_gram220_checked

private def box19941_21_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram211_right.bind (run row19941Orientation.signs 2 0xa1b4b051))).map Grid.toRows)
private def box19941_21_gram221_run0 : Option (Grid 12) := box19941_21_gram221_run0Rows.map Grid.ofRows
private theorem box19941_21_gram221_run0_eq : (box19941_21_gram211_right.bind (run row19941Orientation.signs 2 0xa1b4b051)) = box19941_21_gram221_run0 := by decide +kernel

private theorem box19941_21_gram221_run : box19941_21_gram211_right.bind (run row19941Orientation.signs 2 0xa1b4b051) = box19941_21_gram221_run0 :=
  box19941_21_gram221_run0_eq

private def box19941_21_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram221_run0 0 0 3 11 (-93538505663266) false).map Grid.toRows)
private def box19941_21_gram221_left : Option (Grid 12) := box19941_21_gram221_leftRows.map Grid.ofRows
private theorem box19941_21_gram221_left_eq : splitChild? row19941Orientation.signs box19941_21_gram221_run0 0 0 3 11 (-93538505663266) false = box19941_21_gram221_left := by decide +kernel

private def box19941_21_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram221_run0 0 0 3 11 (-93538505663266) true).map Grid.toRows)
private def box19941_21_gram221_right : Option (Grid 12) := box19941_21_gram221_rightRows.map Grid.ofRows
private theorem box19941_21_gram221_right_eq : splitChild? row19941Orientation.signs box19941_21_gram221_run0 0 0 3 11 (-93538505663266) true = box19941_21_gram221_right := by decide +kernel

private theorem box19941_21_gram222_run : box19941_21_gram221_left.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram221_left :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram221_left

private def box19941_21_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram221_left 0 0 1 11 (59244553927812) false).map Grid.toRows)
private def box19941_21_gram222_left : Option (Grid 12) := box19941_21_gram222_leftRows.map Grid.ofRows
private theorem box19941_21_gram222_left_eq : splitChild? row19941Orientation.signs box19941_21_gram221_left 0 0 1 11 (59244553927812) false = box19941_21_gram222_left := by decide +kernel

private def box19941_21_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram221_left 0 0 1 11 (59244553927812) true).map Grid.toRows)
private def box19941_21_gram222_right : Option (Grid 12) := box19941_21_gram222_rightRows.map Grid.ofRows
private theorem box19941_21_gram222_right_eq : splitChild? row19941Orientation.signs box19941_21_gram221_left 0 0 1 11 (59244553927812) true = box19941_21_gram222_right := by decide +kernel

private def box19941_21_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram222_left.bind (run row19941Orientation.signs 5 0xb43143ba43b554b1a3b1))).map Grid.toRows)
private def box19941_21_gram223_run0 : Option (Grid 12) := box19941_21_gram223_run0Rows.map Grid.ofRows
private theorem box19941_21_gram223_run0_eq : (box19941_21_gram222_left.bind (run row19941Orientation.signs 5 0xb43143ba43b554b1a3b1)) = box19941_21_gram223_run0 := by decide +kernel

private theorem box19941_21_gram223_run : box19941_21_gram222_left.bind (run row19941Orientation.signs 5 0xb43143ba43b554b1a3b1) = box19941_21_gram223_run0 :=
  box19941_21_gram223_run0_eq

def box19941_21_gram223 : Tree 12 := .close 5 0xb43143ba43b554b1a3b1
private theorem box19941_21_gram223_checked : box19941_21_gram223.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram222_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram223_run (by decide +kernel)

private def box19941_21_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram222_right.bind (run row19941Orientation.signs 2 0xb051b731))).map Grid.toRows)
private def box19941_21_gram224_run0 : Option (Grid 12) := box19941_21_gram224_run0Rows.map Grid.ofRows
private theorem box19941_21_gram224_run0_eq : (box19941_21_gram222_right.bind (run row19941Orientation.signs 2 0xb051b731)) = box19941_21_gram224_run0 := by decide +kernel

private theorem box19941_21_gram224_run : box19941_21_gram222_right.bind (run row19941Orientation.signs 2 0xb051b731) = box19941_21_gram224_run0 :=
  box19941_21_gram224_run0_eq

private def box19941_21_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram224_run0 0 0 4 11 (82107188418114) false).map Grid.toRows)
private def box19941_21_gram224_left : Option (Grid 12) := box19941_21_gram224_leftRows.map Grid.ofRows
private theorem box19941_21_gram224_left_eq : splitChild? row19941Orientation.signs box19941_21_gram224_run0 0 0 4 11 (82107188418114) false = box19941_21_gram224_left := by decide +kernel

private def box19941_21_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram224_run0 0 0 4 11 (82107188418114) true).map Grid.toRows)
private def box19941_21_gram224_right : Option (Grid 12) := box19941_21_gram224_rightRows.map Grid.ofRows
private theorem box19941_21_gram224_right_eq : splitChild? row19941Orientation.signs box19941_21_gram224_run0 0 0 4 11 (82107188418114) true = box19941_21_gram224_right := by decide +kernel

private def box19941_21_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram224_left.bind (run row19941Orientation.signs 13 0x10b3b031b0a3a073a3b1a0517051a34175ba43b5a5b4a1b454b1))).map Grid.toRows)
private def box19941_21_gram225_run0 : Option (Grid 12) := box19941_21_gram225_run0Rows.map Grid.ofRows
private theorem box19941_21_gram225_run0_eq : (box19941_21_gram224_left.bind (run row19941Orientation.signs 13 0x10b3b031b0a3a073a3b1a0517051a34175ba43b5a5b4a1b454b1)) = box19941_21_gram225_run0 := by decide +kernel

private theorem box19941_21_gram225_run : box19941_21_gram224_left.bind (run row19941Orientation.signs 13 0x10b3b031b0a3a073a3b1a0517051a34175ba43b5a5b4a1b454b1) = box19941_21_gram225_run0 :=
  box19941_21_gram225_run0_eq

def box19941_21_gram225 : Tree 12 := .close 13 0x10b3b031b0a3a073a3b1a0517051a34175ba43b5a5b4a1b454b1
private theorem box19941_21_gram225_checked : box19941_21_gram225.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram224_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram225_run (by decide +kernel)

private def box19941_21_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram224_right.bind (run row19941Orientation.signs 5 0xb07370b1b7a171baa1b4))).map Grid.toRows)
private def box19941_21_gram226_run0 : Option (Grid 12) := box19941_21_gram226_run0Rows.map Grid.ofRows
private theorem box19941_21_gram226_run0_eq : (box19941_21_gram224_right.bind (run row19941Orientation.signs 5 0xb07370b1b7a171baa1b4)) = box19941_21_gram226_run0 := by decide +kernel

private theorem box19941_21_gram226_run : box19941_21_gram224_right.bind (run row19941Orientation.signs 5 0xb07370b1b7a171baa1b4) = box19941_21_gram226_run0 :=
  box19941_21_gram226_run0_eq

def box19941_21_gram226 : Tree 12 := .close 5 0xb07370b1b7a171baa1b4
private theorem box19941_21_gram226_checked : box19941_21_gram226.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram224_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram226_run (by decide +kernel)

def box19941_21_gram224 : Tree 12 := .split 2 0xb051b731 4 11 (82107188418114) box19941_21_gram225 box19941_21_gram226
private theorem box19941_21_gram224_checked : box19941_21_gram224.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram222_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram224_run box19941_21_gram224_left_eq box19941_21_gram224_right_eq box19941_21_gram225_checked box19941_21_gram226_checked

def box19941_21_gram222 : Tree 12 := .split 0 0x0 1 11 (59244553927812) box19941_21_gram223 box19941_21_gram224
private theorem box19941_21_gram222_checked : box19941_21_gram222.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram221_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram222_run box19941_21_gram222_left_eq box19941_21_gram222_right_eq box19941_21_gram223_checked box19941_21_gram224_checked

private def box19941_21_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram221_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_21_gram227_run0 : Option (Grid 12) := box19941_21_gram227_run0Rows.map Grid.ofRows
private theorem box19941_21_gram227_run0_eq : (box19941_21_gram221_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_21_gram227_run0 := by decide +kernel

private theorem box19941_21_gram227_run : box19941_21_gram221_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_21_gram227_run0 :=
  box19941_21_gram227_run0_eq

def box19941_21_gram227 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_21_gram227_checked : box19941_21_gram227.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram221_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram227_run (by decide +kernel)

def box19941_21_gram221 : Tree 12 := .split 2 0xa1b4b051 3 11 (-93538505663266) box19941_21_gram222 box19941_21_gram227
private theorem box19941_21_gram221_checked : box19941_21_gram221.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram211_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram221_run box19941_21_gram221_left_eq box19941_21_gram221_right_eq box19941_21_gram222_checked box19941_21_gram227_checked

def box19941_21_gram211 : Tree 12 := .split 0 0x0 1 11 (47813236682661) box19941_21_gram212 box19941_21_gram221
private theorem box19941_21_gram211_checked : box19941_21_gram211.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram210_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram211_run box19941_21_gram211_left_eq box19941_21_gram211_right_eq box19941_21_gram212_checked box19941_21_gram221_checked

private theorem box19941_21_gram228_run : box19941_21_gram210_right.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram210_right :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram210_right

private def box19941_21_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram210_right 0 0 1 11 (47813236682661) false).map Grid.toRows)
private def box19941_21_gram228_left : Option (Grid 12) := box19941_21_gram228_leftRows.map Grid.ofRows
private theorem box19941_21_gram228_left_eq : splitChild? row19941Orientation.signs box19941_21_gram210_right 0 0 1 11 (47813236682661) false = box19941_21_gram228_left := by decide +kernel

private def box19941_21_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram210_right 0 0 1 11 (47813236682661) true).map Grid.toRows)
private def box19941_21_gram228_right : Option (Grid 12) := box19941_21_gram228_rightRows.map Grid.ofRows
private theorem box19941_21_gram228_right_eq : splitChild? row19941Orientation.signs box19941_21_gram210_right 0 0 1 11 (47813236682661) true = box19941_21_gram228_right := by decide +kernel

private def box19941_21_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram228_left.bind (run row19941Orientation.signs 13 0xb253b310b210b052b21043b774b1b7a1b031a1b4b05254b1b231))).map Grid.toRows)
private def box19941_21_gram229_run0 : Option (Grid 12) := box19941_21_gram229_run0Rows.map Grid.ofRows
private theorem box19941_21_gram229_run0_eq : (box19941_21_gram228_left.bind (run row19941Orientation.signs 13 0xb253b310b210b052b21043b774b1b7a1b031a1b4b05254b1b231)) = box19941_21_gram229_run0 := by decide +kernel

private theorem box19941_21_gram229_run : box19941_21_gram228_left.bind (run row19941Orientation.signs 13 0xb253b310b210b052b21043b774b1b7a1b031a1b4b05254b1b231) = box19941_21_gram229_run0 :=
  box19941_21_gram229_run0_eq

private def box19941_21_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram229_run0 0 0 3 11 (-103734176836139) false).map Grid.toRows)
private def box19941_21_gram229_left : Option (Grid 12) := box19941_21_gram229_leftRows.map Grid.ofRows
private theorem box19941_21_gram229_left_eq : splitChild? row19941Orientation.signs box19941_21_gram229_run0 0 0 3 11 (-103734176836139) false = box19941_21_gram229_left := by decide +kernel

private def box19941_21_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram229_run0 0 0 3 11 (-103734176836139) true).map Grid.toRows)
private def box19941_21_gram229_right : Option (Grid 12) := box19941_21_gram229_rightRows.map Grid.ofRows
private theorem box19941_21_gram229_right_eq : splitChild? row19941Orientation.signs box19941_21_gram229_run0 0 0 3 11 (-103734176836139) true = box19941_21_gram229_right := by decide +kernel

private def box19941_21_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram229_left.bind (run row19941Orientation.signs 6 0xb052605271b3b07350b270b1))).map Grid.toRows)
private def box19941_21_gram230_run0 : Option (Grid 12) := box19941_21_gram230_run0Rows.map Grid.ofRows
private theorem box19941_21_gram230_run0_eq : (box19941_21_gram229_left.bind (run row19941Orientation.signs 6 0xb052605271b3b07350b270b1)) = box19941_21_gram230_run0 := by decide +kernel

private theorem box19941_21_gram230_run : box19941_21_gram229_left.bind (run row19941Orientation.signs 6 0xb052605271b3b07350b270b1) = box19941_21_gram230_run0 :=
  box19941_21_gram230_run0_eq

private def box19941_21_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram230_run0 0 0 4 11 (104969822908416) false).map Grid.toRows)
private def box19941_21_gram230_left : Option (Grid 12) := box19941_21_gram230_leftRows.map Grid.ofRows
private theorem box19941_21_gram230_left_eq : splitChild? row19941Orientation.signs box19941_21_gram230_run0 0 0 4 11 (104969822908416) false = box19941_21_gram230_left := by decide +kernel

private def box19941_21_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram230_run0 0 0 4 11 (104969822908416) true).map Grid.toRows)
private def box19941_21_gram230_right : Option (Grid 12) := box19941_21_gram230_rightRows.map Grid.ofRows
private theorem box19941_21_gram230_right_eq : splitChild? row19941Orientation.signs box19941_21_gram230_run0 0 0 4 11 (104969822908416) true = box19941_21_gram230_right := by decide +kernel

private def box19941_21_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram230_left.bind (run row19941Orientation.signs 32 0x52b3b253536232102153536221b0321021535362b0523210215353623210b253215321b03210b073b0526532b7a121b071b3b073b253215370b1b7a163203210a1b421b0))).map Grid.toRows)
private def box19941_21_gram231_run0 : Option (Grid 12) := box19941_21_gram231_run0Rows.map Grid.ofRows
private theorem box19941_21_gram231_run0_eq : (box19941_21_gram230_left.bind (run row19941Orientation.signs 32 0x52b3b253536232102153536221b0321021535362b0523210215353623210b253215321b03210b073b0526532b7a121b071b3b073b253215370b1b7a163203210a1b421b0)) = box19941_21_gram231_run0 := by decide +kernel

private def box19941_21_gram231_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram231_run0.bind (run row19941Orientation.signs 2 0x52b3b253))).map Grid.toRows)
private def box19941_21_gram231_run32 : Option (Grid 12) := box19941_21_gram231_run32Rows.map Grid.ofRows
private theorem box19941_21_gram231_run32_eq : (box19941_21_gram231_run0.bind (run row19941Orientation.signs 2 0x52b3b253)) = box19941_21_gram231_run32 := by decide +kernel

private theorem box19941_21_gram231_run : box19941_21_gram230_left.bind (run row19941Orientation.signs 34 0x52b3b253536232102153536221b0321021535362b0523210215353623210b253215321b03210b073b0526532b7a121b071b3b073b253215370b1b7a163203210a1b421b0) = box19941_21_gram231_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0x52b3b253536232102153536221b0321021535362b0523210215353623210b253215321b03210b073b0526532b7a121b071b3b073b253215370b1b7a163203210a1b421b0 box19941_21_gram231_run0_eq (box19941_21_gram231_run32_eq)

def box19941_21_gram231 : Tree 12 := .close 34 0x52b3b253536232102153536221b0321021535362b0523210215353623210b253215321b03210b073b0526532b7a121b071b3b073b253215370b1b7a163203210a1b421b0
private theorem box19941_21_gram231_checked : box19941_21_gram231.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram230_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram231_run (by decide +kernel)

private def box19941_21_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram230_right.bind (run row19941Orientation.signs 17 0xb45353625341324043b542b554b3b25353626532324043b542b554b343b140b16320))).map Grid.toRows)
private def box19941_21_gram232_run0 : Option (Grid 12) := box19941_21_gram232_run0Rows.map Grid.ofRows
private theorem box19941_21_gram232_run0_eq : (box19941_21_gram230_right.bind (run row19941Orientation.signs 17 0xb45353625341324043b542b554b3b25353626532324043b542b554b343b140b16320)) = box19941_21_gram232_run0 := by decide +kernel

private theorem box19941_21_gram232_run : box19941_21_gram230_right.bind (run row19941Orientation.signs 17 0xb45353625341324043b542b554b3b25353626532324043b542b554b343b140b16320) = box19941_21_gram232_run0 :=
  box19941_21_gram232_run0_eq

def box19941_21_gram232 : Tree 12 := .close 17 0xb45353625341324043b542b554b3b25353626532324043b542b554b343b140b16320
private theorem box19941_21_gram232_checked : box19941_21_gram232.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram230_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram232_run (by decide +kernel)

def box19941_21_gram230 : Tree 12 := .split 6 0xb052605271b3b07350b270b1 4 11 (104969822908416) box19941_21_gram231 box19941_21_gram232
private theorem box19941_21_gram230_checked : box19941_21_gram230.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram229_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram230_run box19941_21_gram230_left_eq box19941_21_gram230_right_eq box19941_21_gram231_checked box19941_21_gram232_checked

private def box19941_21_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram229_right.bind (run row19941Orientation.signs 2 0x10b3b052))).map Grid.toRows)
private def box19941_21_gram233_run0 : Option (Grid 12) := box19941_21_gram233_run0Rows.map Grid.ofRows
private theorem box19941_21_gram233_run0_eq : (box19941_21_gram229_right.bind (run row19941Orientation.signs 2 0x10b3b052)) = box19941_21_gram233_run0 := by decide +kernel

private theorem box19941_21_gram233_run : box19941_21_gram229_right.bind (run row19941Orientation.signs 2 0x10b3b052) = box19941_21_gram233_run0 :=
  box19941_21_gram233_run0_eq

def box19941_21_gram233 : Tree 12 := .close 2 0x10b3b052
private theorem box19941_21_gram233_checked : box19941_21_gram233.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram229_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram233_run (by decide +kernel)

def box19941_21_gram229 : Tree 12 := .split 13 0xb253b310b210b052b21043b774b1b7a1b031a1b4b05254b1b231 3 11 (-103734176836139) box19941_21_gram230 box19941_21_gram233
private theorem box19941_21_gram229_checked : box19941_21_gram229.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram228_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram229_run box19941_21_gram229_left_eq box19941_21_gram229_right_eq box19941_21_gram230_checked box19941_21_gram233_checked

private def box19941_21_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram228_right.bind (run row19941Orientation.signs 2 0xa1b4b051))).map Grid.toRows)
private def box19941_21_gram234_run0 : Option (Grid 12) := box19941_21_gram234_run0Rows.map Grid.ofRows
private theorem box19941_21_gram234_run0_eq : (box19941_21_gram228_right.bind (run row19941Orientation.signs 2 0xa1b4b051)) = box19941_21_gram234_run0 := by decide +kernel

private theorem box19941_21_gram234_run : box19941_21_gram228_right.bind (run row19941Orientation.signs 2 0xa1b4b051) = box19941_21_gram234_run0 :=
  box19941_21_gram234_run0_eq

private def box19941_21_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram234_run0 0 0 3 11 (-93538505663266) false).map Grid.toRows)
private def box19941_21_gram234_left : Option (Grid 12) := box19941_21_gram234_leftRows.map Grid.ofRows
private theorem box19941_21_gram234_left_eq : splitChild? row19941Orientation.signs box19941_21_gram234_run0 0 0 3 11 (-93538505663266) false = box19941_21_gram234_left := by decide +kernel

private def box19941_21_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram234_run0 0 0 3 11 (-93538505663266) true).map Grid.toRows)
private def box19941_21_gram234_right : Option (Grid 12) := box19941_21_gram234_rightRows.map Grid.ofRows
private theorem box19941_21_gram234_right_eq : splitChild? row19941Orientation.signs box19941_21_gram234_run0 0 0 3 11 (-93538505663266) true = box19941_21_gram234_right := by decide +kernel

private theorem box19941_21_gram235_run : box19941_21_gram234_left.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram234_left :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram234_left

private def box19941_21_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram234_left 0 0 1 11 (59244553927812) false).map Grid.toRows)
private def box19941_21_gram235_left : Option (Grid 12) := box19941_21_gram235_leftRows.map Grid.ofRows
private theorem box19941_21_gram235_left_eq : splitChild? row19941Orientation.signs box19941_21_gram234_left 0 0 1 11 (59244553927812) false = box19941_21_gram235_left := by decide +kernel

private def box19941_21_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram234_left 0 0 1 11 (59244553927812) true).map Grid.toRows)
private def box19941_21_gram235_right : Option (Grid 12) := box19941_21_gram235_rightRows.map Grid.ofRows
private theorem box19941_21_gram235_right_eq : splitChild? row19941Orientation.signs box19941_21_gram234_left 0 0 1 11 (59244553927812) true = box19941_21_gram235_right := by decide +kernel

private def box19941_21_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram235_left.bind (run row19941Orientation.signs 5 0xb051b031503153b1b051))).map Grid.toRows)
private def box19941_21_gram236_run0 : Option (Grid 12) := box19941_21_gram236_run0Rows.map Grid.ofRows
private theorem box19941_21_gram236_run0_eq : (box19941_21_gram235_left.bind (run row19941Orientation.signs 5 0xb051b031503153b1b051)) = box19941_21_gram236_run0 := by decide +kernel

private theorem box19941_21_gram236_run : box19941_21_gram235_left.bind (run row19941Orientation.signs 5 0xb051b031503153b1b051) = box19941_21_gram236_run0 :=
  box19941_21_gram236_run0_eq

def box19941_21_gram236 : Tree 12 := .close 5 0xb051b031503153b1b051
private theorem box19941_21_gram236_checked : box19941_21_gram236.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram235_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram236_run (by decide +kernel)

private def box19941_21_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram235_right.bind (run row19941Orientation.signs 11 0xb7a1b74174bab7a4b75474ba75a4a5b174b154b1b731))).map Grid.toRows)
private def box19941_21_gram237_run0 : Option (Grid 12) := box19941_21_gram237_run0Rows.map Grid.ofRows
private theorem box19941_21_gram237_run0_eq : (box19941_21_gram235_right.bind (run row19941Orientation.signs 11 0xb7a1b74174bab7a4b75474ba75a4a5b174b154b1b731)) = box19941_21_gram237_run0 := by decide +kernel

private theorem box19941_21_gram237_run : box19941_21_gram235_right.bind (run row19941Orientation.signs 11 0xb7a1b74174bab7a4b75474ba75a4a5b174b154b1b731) = box19941_21_gram237_run0 :=
  box19941_21_gram237_run0_eq

def box19941_21_gram237 : Tree 12 := .close 11 0xb7a1b74174bab7a4b75474ba75a4a5b174b154b1b731
private theorem box19941_21_gram237_checked : box19941_21_gram237.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram235_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram237_run (by decide +kernel)

def box19941_21_gram235 : Tree 12 := .split 0 0x0 1 11 (59244553927812) box19941_21_gram236 box19941_21_gram237
private theorem box19941_21_gram235_checked : box19941_21_gram235.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram234_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram235_run box19941_21_gram235_left_eq box19941_21_gram235_right_eq box19941_21_gram236_checked box19941_21_gram237_checked

private def box19941_21_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram234_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_21_gram238_run0 : Option (Grid 12) := box19941_21_gram238_run0Rows.map Grid.ofRows
private theorem box19941_21_gram238_run0_eq : (box19941_21_gram234_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_21_gram238_run0 := by decide +kernel

private theorem box19941_21_gram238_run : box19941_21_gram234_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_21_gram238_run0 :=
  box19941_21_gram238_run0_eq

def box19941_21_gram238 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_21_gram238_checked : box19941_21_gram238.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram234_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram238_run (by decide +kernel)

def box19941_21_gram234 : Tree 12 := .split 2 0xa1b4b051 3 11 (-93538505663266) box19941_21_gram235 box19941_21_gram238
private theorem box19941_21_gram234_checked : box19941_21_gram234.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram228_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram234_run box19941_21_gram234_left_eq box19941_21_gram234_right_eq box19941_21_gram235_checked box19941_21_gram238_checked

def box19941_21_gram228 : Tree 12 := .split 0 0x0 1 11 (47813236682661) box19941_21_gram229 box19941_21_gram234
private theorem box19941_21_gram228_checked : box19941_21_gram228.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram210_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram228_run box19941_21_gram228_left_eq box19941_21_gram228_right_eq box19941_21_gram229_checked box19941_21_gram234_checked

def box19941_21_gram210 : Tree 12 := .split 0 0x0 4 11 (93538505663265) box19941_21_gram211 box19941_21_gram228
private theorem box19941_21_gram210_checked : box19941_21_gram210.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram184_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram210_run box19941_21_gram210_left_eq box19941_21_gram210_right_eq box19941_21_gram211_checked box19941_21_gram228_checked

def box19941_21_gram184 : Tree 12 := .split 0 0x0 4 11 (70675871172963) box19941_21_gram185 box19941_21_gram210
private theorem box19941_21_gram184_checked : box19941_21_gram184.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram183_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram184_run box19941_21_gram184_left_eq box19941_21_gram184_right_eq box19941_21_gram185_checked box19941_21_gram210_checked

private def box19941_21_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram183_right.bind (run row19941Orientation.signs 2 0xb253b231))).map Grid.toRows)
private def box19941_21_gram239_run0 : Option (Grid 12) := box19941_21_gram239_run0Rows.map Grid.ofRows
private theorem box19941_21_gram239_run0_eq : (box19941_21_gram183_right.bind (run row19941Orientation.signs 2 0xb253b231)) = box19941_21_gram239_run0 := by decide +kernel

private theorem box19941_21_gram239_run : box19941_21_gram183_right.bind (run row19941Orientation.signs 2 0xb253b231) = box19941_21_gram239_run0 :=
  box19941_21_gram239_run0_eq

def box19941_21_gram239 : Tree 12 := .close 2 0xb253b231
private theorem box19941_21_gram239_checked : box19941_21_gram239.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram183_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram239_run (by decide +kernel)

def box19941_21_gram183 : Tree 12 := .split 0 0x0 3 11 (-70675871172964) box19941_21_gram184 box19941_21_gram239
theorem box19941_21_gram183_checked : box19941_21_gram183.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram182_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram183_run box19941_21_gram183_left_eq box19941_21_gram183_right_eq box19941_21_gram184_checked box19941_21_gram239_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
