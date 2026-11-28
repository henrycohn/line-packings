module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box12.Bounds

/-! # Gram checks for row 30129 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30129_12_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram1_right.bind (run row30129Orientation.signs 2 0xb4855041))).map Grid.toRows)
private def box30129_12_gram105_run0 : Option (Grid 12) := box30129_12_gram105_run0Rows.map Grid.ofRows
private theorem box30129_12_gram105_run0_eq : (box30129_12_gram1_right.bind (run row30129Orientation.signs 2 0xb4855041)) = box30129_12_gram105_run0 := by decide +kernel

private theorem box30129_12_gram105_run : box30129_12_gram1_right.bind (run row30129Orientation.signs 2 0xb4855041) = box30129_12_gram105_run0 :=
  box30129_12_gram105_run0_eq

private def box30129_12_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram105_run0 0 0 2 8 (-138796424582923) false).map Grid.toRows)
private def box30129_12_gram105_left : Option (Grid 12) := box30129_12_gram105_leftRows.map Grid.ofRows
private theorem box30129_12_gram105_left_eq : splitChild? row30129Orientation.signs box30129_12_gram105_run0 0 0 2 8 (-138796424582923) false = box30129_12_gram105_left := by decide +kernel

private def box30129_12_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram105_run0 0 0 2 8 (-138796424582923) true).map Grid.toRows)
private def box30129_12_gram105_right : Option (Grid 12) := box30129_12_gram105_rightRows.map Grid.ofRows
private theorem box30129_12_gram105_right_eq : splitChild? row30129Orientation.signs box30129_12_gram105_run0 0 0 2 8 (-138796424582923) true = box30129_12_gram105_right := by decide +kernel

private theorem box30129_12_gram106_run : box30129_12_gram105_left.bind (run row30129Orientation.signs 0 0x0) = box30129_12_gram105_left :=
  run_from_zero row30129Orientation.signs 0 box30129_12_gram105_left

private def box30129_12_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram105_left 0 0 5 8 (-85982480814152) false).map Grid.toRows)
private def box30129_12_gram106_left : Option (Grid 12) := box30129_12_gram106_leftRows.map Grid.ofRows
private theorem box30129_12_gram106_left_eq : splitChild? row30129Orientation.signs box30129_12_gram105_left 0 0 5 8 (-85982480814152) false = box30129_12_gram106_left := by decide +kernel

private def box30129_12_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram105_left 0 0 5 8 (-85982480814152) true).map Grid.toRows)
private def box30129_12_gram106_right : Option (Grid 12) := box30129_12_gram106_rightRows.map Grid.ofRows
private theorem box30129_12_gram106_right_eq : splitChild? row30129Orientation.signs box30129_12_gram105_left 0 0 5 8 (-85982480814152) true = box30129_12_gram106_right := by decide +kernel

private def box30129_12_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram106_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_12_gram107_run0 : Option (Grid 12) := box30129_12_gram107_run0Rows.map Grid.ofRows
private theorem box30129_12_gram107_run0_eq : (box30129_12_gram106_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_12_gram107_run0 := by decide +kernel

private theorem box30129_12_gram107_run : box30129_12_gram106_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_12_gram107_run0 :=
  box30129_12_gram107_run0_eq

def box30129_12_gram107 : Tree 12 := .close 1 0x8054
private theorem box30129_12_gram107_checked : box30129_12_gram107.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram106_left = true :=
  Tree.checkToFrom_close_eq box30129_12_gram107_run (by decide +kernel)

private theorem box30129_12_gram108_run : box30129_12_gram106_right.bind (run row30129Orientation.signs 0 0x0) = box30129_12_gram106_right :=
  run_from_zero row30129Orientation.signs 0 box30129_12_gram106_right

private def box30129_12_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram106_right 0 0 4 5 (160423391992112) false).map Grid.toRows)
private def box30129_12_gram108_left : Option (Grid 12) := box30129_12_gram108_leftRows.map Grid.ofRows
private theorem box30129_12_gram108_left_eq : splitChild? row30129Orientation.signs box30129_12_gram106_right 0 0 4 5 (160423391992112) false = box30129_12_gram108_left := by decide +kernel

private def box30129_12_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram106_right 0 0 4 5 (160423391992112) true).map Grid.toRows)
private def box30129_12_gram108_right : Option (Grid 12) := box30129_12_gram108_rightRows.map Grid.ofRows
private theorem box30129_12_gram108_right_eq : splitChild? row30129Orientation.signs box30129_12_gram106_right 0 0 4 5 (160423391992112) true = box30129_12_gram108_right := by decide +kernel

private theorem box30129_12_gram109_run : box30129_12_gram108_left.bind (run row30129Orientation.signs 0 0x0) = box30129_12_gram108_left :=
  run_from_zero row30129Orientation.signs 0 box30129_12_gram108_left

private def box30129_12_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram108_left 0 0 2 8 (-173693487255782) false).map Grid.toRows)
private def box30129_12_gram109_left : Option (Grid 12) := box30129_12_gram109_leftRows.map Grid.ofRows
private theorem box30129_12_gram109_left_eq : splitChild? row30129Orientation.signs box30129_12_gram108_left 0 0 2 8 (-173693487255782) false = box30129_12_gram109_left := by decide +kernel

private def box30129_12_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram108_left 0 0 2 8 (-173693487255782) true).map Grid.toRows)
private def box30129_12_gram109_right : Option (Grid 12) := box30129_12_gram109_rightRows.map Grid.ofRows
private theorem box30129_12_gram109_right_eq : splitChild? row30129Orientation.signs box30129_12_gram108_left 0 0 2 8 (-173693487255782) true = box30129_12_gram109_right := by decide +kernel

private def box30129_12_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram109_left.bind (run row30129Orientation.signs 4 0x8652658286528562))).map Grid.toRows)
private def box30129_12_gram110_run0 : Option (Grid 12) := box30129_12_gram110_run0Rows.map Grid.ofRows
private theorem box30129_12_gram110_run0_eq : (box30129_12_gram109_left.bind (run row30129Orientation.signs 4 0x8652658286528562)) = box30129_12_gram110_run0 := by decide +kernel

private theorem box30129_12_gram110_run : box30129_12_gram109_left.bind (run row30129Orientation.signs 4 0x8652658286528562) = box30129_12_gram110_run0 :=
  box30129_12_gram110_run0_eq

private def box30129_12_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram110_run0 0 0 4 5 (138794929577721) false).map Grid.toRows)
private def box30129_12_gram110_left : Option (Grid 12) := box30129_12_gram110_leftRows.map Grid.ofRows
private theorem box30129_12_gram110_left_eq : splitChild? row30129Orientation.signs box30129_12_gram110_run0 0 0 4 5 (138794929577721) false = box30129_12_gram110_left := by decide +kernel

private def box30129_12_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram110_run0 0 0 4 5 (138794929577721) true).map Grid.toRows)
private def box30129_12_gram110_right : Option (Grid 12) := box30129_12_gram110_rightRows.map Grid.ofRows
private theorem box30129_12_gram110_right_eq : splitChild? row30129Orientation.signs box30129_12_gram110_run0 0 0 4 5 (138794929577721) true = box30129_12_gram110_right := by decide +kernel

private theorem box30129_12_gram111_run : box30129_12_gram110_left.bind (run row30129Orientation.signs 0 0x0) = box30129_12_gram110_left :=
  run_from_zero row30129Orientation.signs 0 box30129_12_gram110_left

private def box30129_12_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram110_left 0 0 5 8 (-66840398542409) false).map Grid.toRows)
private def box30129_12_gram111_left : Option (Grid 12) := box30129_12_gram111_leftRows.map Grid.ofRows
private theorem box30129_12_gram111_left_eq : splitChild? row30129Orientation.signs box30129_12_gram110_left 0 0 5 8 (-66840398542409) false = box30129_12_gram111_left := by decide +kernel

private def box30129_12_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram110_left 0 0 5 8 (-66840398542409) true).map Grid.toRows)
private def box30129_12_gram111_right : Option (Grid 12) := box30129_12_gram111_rightRows.map Grid.ofRows
private theorem box30129_12_gram111_right_eq : splitChild? row30129Orientation.signs box30129_12_gram110_left 0 0 5 8 (-66840398542409) true = box30129_12_gram111_right := by decide +kernel

private def box30129_12_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram111_left.bind (run row30129Orientation.signs 8 0x856265b8865265b886b5658286526582))).map Grid.toRows)
private def box30129_12_gram112_run0 : Option (Grid 12) := box30129_12_gram112_run0Rows.map Grid.ofRows
private theorem box30129_12_gram112_run0_eq : (box30129_12_gram111_left.bind (run row30129Orientation.signs 8 0x856265b8865265b886b5658286526582)) = box30129_12_gram112_run0 := by decide +kernel

private theorem box30129_12_gram112_run : box30129_12_gram111_left.bind (run row30129Orientation.signs 8 0x856265b8865265b886b5658286526582) = box30129_12_gram112_run0 :=
  box30129_12_gram112_run0_eq

def box30129_12_gram112 : Tree 12 := .close 8 0x856265b8865265b886b5658286526582
private theorem box30129_12_gram112_checked : box30129_12_gram112.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram111_left = true :=
  Tree.checkToFrom_close_eq box30129_12_gram112_run (by decide +kernel)

private def box30129_12_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram111_right.bind (run row30129Orientation.signs 2 0x856265b8))).map Grid.toRows)
private def box30129_12_gram113_run0 : Option (Grid 12) := box30129_12_gram113_run0Rows.map Grid.ofRows
private theorem box30129_12_gram113_run0_eq : (box30129_12_gram111_right.bind (run row30129Orientation.signs 2 0x856265b8)) = box30129_12_gram113_run0 := by decide +kernel

private theorem box30129_12_gram113_run : box30129_12_gram111_right.bind (run row30129Orientation.signs 2 0x856265b8) = box30129_12_gram113_run0 :=
  box30129_12_gram113_run0_eq

def box30129_12_gram113 : Tree 12 := .close 2 0x856265b8
private theorem box30129_12_gram113_checked : box30129_12_gram113.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram111_right = true :=
  Tree.checkToFrom_close_eq box30129_12_gram113_run (by decide +kernel)

def box30129_12_gram111 : Tree 12 := .split 0 0x0 5 8 (-66840398542409) box30129_12_gram112 box30129_12_gram113
private theorem box30129_12_gram111_checked : box30129_12_gram111.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram110_left = true :=
  Tree.checkToFrom_split_eq box30129_12_gram111_run box30129_12_gram111_left_eq box30129_12_gram111_right_eq box30129_12_gram112_checked box30129_12_gram113_checked

private theorem box30129_12_gram114_run : box30129_12_gram110_right.bind (run row30129Orientation.signs 0 0x0) = box30129_12_gram110_right :=
  run_from_zero row30129Orientation.signs 0 box30129_12_gram110_right

private def box30129_12_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram110_right 0 0 5 8 (-66840398542409) false).map Grid.toRows)
private def box30129_12_gram114_left : Option (Grid 12) := box30129_12_gram114_leftRows.map Grid.ofRows
private theorem box30129_12_gram114_left_eq : splitChild? row30129Orientation.signs box30129_12_gram110_right 0 0 5 8 (-66840398542409) false = box30129_12_gram114_left := by decide +kernel

private def box30129_12_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram110_right 0 0 5 8 (-66840398542409) true).map Grid.toRows)
private def box30129_12_gram114_right : Option (Grid 12) := box30129_12_gram114_rightRows.map Grid.ofRows
private theorem box30129_12_gram114_right_eq : splitChild? row30129Orientation.signs box30129_12_gram110_right 0 0 5 8 (-66840398542409) true = box30129_12_gram114_right := by decide +kernel

private def box30129_12_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram114_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_12_gram115_run0 : Option (Grid 12) := box30129_12_gram115_run0Rows.map Grid.ofRows
private theorem box30129_12_gram115_run0_eq : (box30129_12_gram114_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_12_gram115_run0 := by decide +kernel

private theorem box30129_12_gram115_run : box30129_12_gram114_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_12_gram115_run0 :=
  box30129_12_gram115_run0_eq

def box30129_12_gram115 : Tree 12 := .close 1 0x8054
private theorem box30129_12_gram115_checked : box30129_12_gram115.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram114_left = true :=
  Tree.checkToFrom_close_eq box30129_12_gram115_run (by decide +kernel)

private def box30129_12_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram114_right.bind (run row30129Orientation.signs 2 0x856265b8))).map Grid.toRows)
private def box30129_12_gram116_run0 : Option (Grid 12) := box30129_12_gram116_run0Rows.map Grid.ofRows
private theorem box30129_12_gram116_run0_eq : (box30129_12_gram114_right.bind (run row30129Orientation.signs 2 0x856265b8)) = box30129_12_gram116_run0 := by decide +kernel

private theorem box30129_12_gram116_run : box30129_12_gram114_right.bind (run row30129Orientation.signs 2 0x856265b8) = box30129_12_gram116_run0 :=
  box30129_12_gram116_run0_eq

def box30129_12_gram116 : Tree 12 := .close 2 0x856265b8
private theorem box30129_12_gram116_checked : box30129_12_gram116.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram114_right = true :=
  Tree.checkToFrom_close_eq box30129_12_gram116_run (by decide +kernel)

def box30129_12_gram114 : Tree 12 := .split 0 0x0 5 8 (-66840398542409) box30129_12_gram115 box30129_12_gram116
private theorem box30129_12_gram114_checked : box30129_12_gram114.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram110_right = true :=
  Tree.checkToFrom_split_eq box30129_12_gram114_run box30129_12_gram114_left_eq box30129_12_gram114_right_eq box30129_12_gram115_checked box30129_12_gram116_checked

def box30129_12_gram110 : Tree 12 := .split 4 0x8652658286528562 4 5 (138794929577721) box30129_12_gram111 box30129_12_gram114
private theorem box30129_12_gram110_checked : box30129_12_gram110.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram109_left = true :=
  Tree.checkToFrom_split_eq box30129_12_gram110_run box30129_12_gram110_left_eq box30129_12_gram110_right_eq box30129_12_gram111_checked box30129_12_gram114_checked

private def box30129_12_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram109_right.bind (run row30129Orientation.signs 2 0x65828652))).map Grid.toRows)
private def box30129_12_gram117_run0 : Option (Grid 12) := box30129_12_gram117_run0Rows.map Grid.ofRows
private theorem box30129_12_gram117_run0_eq : (box30129_12_gram109_right.bind (run row30129Orientation.signs 2 0x65828652)) = box30129_12_gram117_run0 := by decide +kernel

private theorem box30129_12_gram117_run : box30129_12_gram109_right.bind (run row30129Orientation.signs 2 0x65828652) = box30129_12_gram117_run0 :=
  box30129_12_gram117_run0_eq

private def box30129_12_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram117_run0 0 0 5 8 (-56285321149305) false).map Grid.toRows)
private def box30129_12_gram117_left : Option (Grid 12) := box30129_12_gram117_leftRows.map Grid.ofRows
private theorem box30129_12_gram117_left_eq : splitChild? row30129Orientation.signs box30129_12_gram117_run0 0 0 5 8 (-56285321149305) false = box30129_12_gram117_left := by decide +kernel

private def box30129_12_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram117_run0 0 0 5 8 (-56285321149305) true).map Grid.toRows)
private def box30129_12_gram117_right : Option (Grid 12) := box30129_12_gram117_rightRows.map Grid.ofRows
private theorem box30129_12_gram117_right_eq : splitChild? row30129Orientation.signs box30129_12_gram117_run0 0 0 5 8 (-56285321149305) true = box30129_12_gram117_right := by decide +kernel

private def box30129_12_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram117_left.bind (run row30129Orientation.signs 6 0x86b542b8b485b285b2656582))).map Grid.toRows)
private def box30129_12_gram118_run0 : Option (Grid 12) := box30129_12_gram118_run0Rows.map Grid.ofRows
private theorem box30129_12_gram118_run0_eq : (box30129_12_gram117_left.bind (run row30129Orientation.signs 6 0x86b542b8b485b285b2656582)) = box30129_12_gram118_run0 := by decide +kernel

private theorem box30129_12_gram118_run : box30129_12_gram117_left.bind (run row30129Orientation.signs 6 0x86b542b8b485b285b2656582) = box30129_12_gram118_run0 :=
  box30129_12_gram118_run0_eq

private def box30129_12_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram118_run0 0 0 4 5 (138794929577721) false).map Grid.toRows)
private def box30129_12_gram118_left : Option (Grid 12) := box30129_12_gram118_leftRows.map Grid.ofRows
private theorem box30129_12_gram118_left_eq : splitChild? row30129Orientation.signs box30129_12_gram118_run0 0 0 4 5 (138794929577721) false = box30129_12_gram118_left := by decide +kernel

private def box30129_12_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram118_run0 0 0 4 5 (138794929577721) true).map Grid.toRows)
private def box30129_12_gram118_right : Option (Grid 12) := box30129_12_gram118_rightRows.map Grid.ofRows
private theorem box30129_12_gram118_right_eq : splitChild? row30129Orientation.signs box30129_12_gram118_run0 0 0 4 5 (138794929577721) true = box30129_12_gram118_right := by decide +kernel

private def box30129_12_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram118_left.bind (run row30129Orientation.signs 22 0x86b5658286b5658286526582865286b565828652405186b5658286525042425164b886b52194915465828652))).map Grid.toRows)
private def box30129_12_gram119_run0 : Option (Grid 12) := box30129_12_gram119_run0Rows.map Grid.ofRows
private theorem box30129_12_gram119_run0_eq : (box30129_12_gram118_left.bind (run row30129Orientation.signs 22 0x86b5658286b5658286526582865286b565828652405186b5658286525042425164b886b52194915465828652)) = box30129_12_gram119_run0 := by decide +kernel

private theorem box30129_12_gram119_run : box30129_12_gram118_left.bind (run row30129Orientation.signs 22 0x86b5658286b5658286526582865286b565828652405186b5658286525042425164b886b52194915465828652) = box30129_12_gram119_run0 :=
  box30129_12_gram119_run0_eq

private def box30129_12_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram119_run0 0 0 2 8 (-156244955919353) false).map Grid.toRows)
private def box30129_12_gram119_left : Option (Grid 12) := box30129_12_gram119_leftRows.map Grid.ofRows
private theorem box30129_12_gram119_left_eq : splitChild? row30129Orientation.signs box30129_12_gram119_run0 0 0 2 8 (-156244955919353) false = box30129_12_gram119_left := by decide +kernel

private def box30129_12_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram119_run0 0 0 2 8 (-156244955919353) true).map Grid.toRows)
private def box30129_12_gram119_right : Option (Grid 12) := box30129_12_gram119_rightRows.map Grid.ofRows
private theorem box30129_12_gram119_right_eq : splitChild? row30129Orientation.signs box30129_12_gram119_run0 0 0 2 8 (-156244955919353) true = box30129_12_gram119_right := by decide +kernel

private def box30129_12_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram119_left.bind (run row30129Orientation.signs 13 0x82b5b2658265658465828562865264b8b58686b5658285628652))).map Grid.toRows)
private def box30129_12_gram120_run0 : Option (Grid 12) := box30129_12_gram120_run0Rows.map Grid.ofRows
private theorem box30129_12_gram120_run0_eq : (box30129_12_gram119_left.bind (run row30129Orientation.signs 13 0x82b5b2658265658465828562865264b8b58686b5658285628652)) = box30129_12_gram120_run0 := by decide +kernel

private theorem box30129_12_gram120_run : box30129_12_gram119_left.bind (run row30129Orientation.signs 13 0x82b5b2658265658465828562865264b8b58686b5658285628652) = box30129_12_gram120_run0 :=
  box30129_12_gram120_run0_eq

def box30129_12_gram120 : Tree 12 := .close 13 0x82b5b2658265658465828562865264b8b58686b5658285628652
private theorem box30129_12_gram120_checked : box30129_12_gram120.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram119_left = true :=
  Tree.checkToFrom_close_eq box30129_12_gram120_run (by decide +kernel)

private def box30129_12_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram119_right.bind (run row30129Orientation.signs 22 0x65416420612064b842b8b28686b5648521546054658240628652504264b842b8b28686b56485b28560546582))).map Grid.toRows)
private def box30129_12_gram121_run0 : Option (Grid 12) := box30129_12_gram121_run0Rows.map Grid.ofRows
private theorem box30129_12_gram121_run0_eq : (box30129_12_gram119_right.bind (run row30129Orientation.signs 22 0x65416420612064b842b8b28686b5648521546054658240628652504264b842b8b28686b56485b28560546582)) = box30129_12_gram121_run0 := by decide +kernel

private theorem box30129_12_gram121_run : box30129_12_gram119_right.bind (run row30129Orientation.signs 22 0x65416420612064b842b8b28686b5648521546054658240628652504264b842b8b28686b56485b28560546582) = box30129_12_gram121_run0 :=
  box30129_12_gram121_run0_eq

def box30129_12_gram121 : Tree 12 := .close 22 0x65416420612064b842b8b28686b5648521546054658240628652504264b842b8b28686b56485b28560546582
private theorem box30129_12_gram121_checked : box30129_12_gram121.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram119_right = true :=
  Tree.checkToFrom_close_eq box30129_12_gram121_run (by decide +kernel)

def box30129_12_gram119 : Tree 12 := .split 22 0x86b5658286b5658286526582865286b565828652405186b5658286525042425164b886b52194915465828652 2 8 (-156244955919353) box30129_12_gram120 box30129_12_gram121
private theorem box30129_12_gram119_checked : box30129_12_gram119.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram118_left = true :=
  Tree.checkToFrom_split_eq box30129_12_gram119_run box30129_12_gram119_left_eq box30129_12_gram119_right_eq box30129_12_gram120_checked box30129_12_gram121_checked

private def box30129_12_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram118_right.bind (run row30129Orientation.signs 19 0x86b5658264b886b56582865286b56582865286b581b5ba85b594b485b1949854915465828652))).map Grid.toRows)
private def box30129_12_gram122_run0 : Option (Grid 12) := box30129_12_gram122_run0Rows.map Grid.ofRows
private theorem box30129_12_gram122_run0_eq : (box30129_12_gram118_right.bind (run row30129Orientation.signs 19 0x86b5658264b886b56582865286b56582865286b581b5ba85b594b485b1949854915465828652)) = box30129_12_gram122_run0 := by decide +kernel

private theorem box30129_12_gram122_run : box30129_12_gram118_right.bind (run row30129Orientation.signs 19 0x86b5658264b886b56582865286b56582865286b581b5ba85b594b485b1949854915465828652) = box30129_12_gram122_run0 :=
  box30129_12_gram122_run0_eq

private def box30129_12_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram122_run0 0 0 2 8 (-156244955919353) false).map Grid.toRows)
private def box30129_12_gram122_left : Option (Grid 12) := box30129_12_gram122_leftRows.map Grid.ofRows
private theorem box30129_12_gram122_left_eq : splitChild? row30129Orientation.signs box30129_12_gram122_run0 0 0 2 8 (-156244955919353) false = box30129_12_gram122_left := by decide +kernel

private def box30129_12_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram122_run0 0 0 2 8 (-156244955919353) true).map Grid.toRows)
private def box30129_12_gram122_right : Option (Grid 12) := box30129_12_gram122_rightRows.map Grid.ofRows
private theorem box30129_12_gram122_right_eq : splitChild? row30129Orientation.signs box30129_12_gram122_run0 0 0 2 8 (-156244955919353) true = box30129_12_gram122_right := by decide +kernel

private def box30129_12_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram122_left.bind (run row30129Orientation.signs 15 0x654164b861b8619886b5b18561b481949684985496826582856286526152))).map Grid.toRows)
private def box30129_12_gram123_run0 : Option (Grid 12) := box30129_12_gram123_run0Rows.map Grid.ofRows
private theorem box30129_12_gram123_run0_eq : (box30129_12_gram122_left.bind (run row30129Orientation.signs 15 0x654164b861b8619886b5b18561b481949684985496826582856286526152)) = box30129_12_gram123_run0 := by decide +kernel

private theorem box30129_12_gram123_run : box30129_12_gram122_left.bind (run row30129Orientation.signs 15 0x654164b861b8619886b5b18561b481949684985496826582856286526152) = box30129_12_gram123_run0 :=
  box30129_12_gram123_run0_eq

def box30129_12_gram123 : Tree 12 := .close 15 0x654164b861b8619886b5b18561b481949684985496826582856286526152
private theorem box30129_12_gram123_checked : box30129_12_gram123.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram122_left = true :=
  Tree.checkToFrom_close_eq box30129_12_gram123_run (by decide +kernel)

private def box30129_12_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram122_right.bind (run row30129Orientation.signs 17 0x654164b8619886b5648561b46582865261529642425121ba64b8b28686b5a2856582))).map Grid.toRows)
private def box30129_12_gram124_run0 : Option (Grid 12) := box30129_12_gram124_run0Rows.map Grid.ofRows
private theorem box30129_12_gram124_run0_eq : (box30129_12_gram122_right.bind (run row30129Orientation.signs 17 0x654164b8619886b5648561b46582865261529642425121ba64b8b28686b5a2856582)) = box30129_12_gram124_run0 := by decide +kernel

private theorem box30129_12_gram124_run : box30129_12_gram122_right.bind (run row30129Orientation.signs 17 0x654164b8619886b5648561b46582865261529642425121ba64b8b28686b5a2856582) = box30129_12_gram124_run0 :=
  box30129_12_gram124_run0_eq

def box30129_12_gram124 : Tree 12 := .close 17 0x654164b8619886b5648561b46582865261529642425121ba64b8b28686b5a2856582
private theorem box30129_12_gram124_checked : box30129_12_gram124.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram122_right = true :=
  Tree.checkToFrom_close_eq box30129_12_gram124_run (by decide +kernel)

def box30129_12_gram122 : Tree 12 := .split 19 0x86b5658264b886b56582865286b56582865286b581b5ba85b594b485b1949854915465828652 2 8 (-156244955919353) box30129_12_gram123 box30129_12_gram124
private theorem box30129_12_gram122_checked : box30129_12_gram122.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram118_right = true :=
  Tree.checkToFrom_split_eq box30129_12_gram122_run box30129_12_gram122_left_eq box30129_12_gram122_right_eq box30129_12_gram123_checked box30129_12_gram124_checked

def box30129_12_gram118 : Tree 12 := .split 6 0x86b542b8b485b285b2656582 4 5 (138794929577721) box30129_12_gram119 box30129_12_gram122
private theorem box30129_12_gram118_checked : box30129_12_gram118.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram117_left = true :=
  Tree.checkToFrom_split_eq box30129_12_gram118_run box30129_12_gram118_left_eq box30129_12_gram118_right_eq box30129_12_gram119_checked box30129_12_gram122_checked

private def box30129_12_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram117_right.bind (run row30129Orientation.signs 4 0x856265b886b58652))).map Grid.toRows)
private def box30129_12_gram125_run0 : Option (Grid 12) := box30129_12_gram125_run0Rows.map Grid.ofRows
private theorem box30129_12_gram125_run0_eq : (box30129_12_gram117_right.bind (run row30129Orientation.signs 4 0x856265b886b58652)) = box30129_12_gram125_run0 := by decide +kernel

private theorem box30129_12_gram125_run : box30129_12_gram117_right.bind (run row30129Orientation.signs 4 0x856265b886b58652) = box30129_12_gram125_run0 :=
  box30129_12_gram125_run0_eq

def box30129_12_gram125 : Tree 12 := .close 4 0x856265b886b58652
private theorem box30129_12_gram125_checked : box30129_12_gram125.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram117_right = true :=
  Tree.checkToFrom_close_eq box30129_12_gram125_run (by decide +kernel)

def box30129_12_gram117 : Tree 12 := .split 2 0x65828652 5 8 (-56285321149305) box30129_12_gram118 box30129_12_gram125
private theorem box30129_12_gram117_checked : box30129_12_gram117.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram109_right = true :=
  Tree.checkToFrom_split_eq box30129_12_gram117_run box30129_12_gram117_left_eq box30129_12_gram117_right_eq box30129_12_gram118_checked box30129_12_gram125_checked

def box30129_12_gram109 : Tree 12 := .split 0 0x0 2 8 (-173693487255782) box30129_12_gram110 box30129_12_gram117
private theorem box30129_12_gram109_checked : box30129_12_gram109.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram108_left = true :=
  Tree.checkToFrom_split_eq box30129_12_gram109_run box30129_12_gram109_left_eq box30129_12_gram109_right_eq box30129_12_gram110_checked box30129_12_gram117_checked

private theorem box30129_12_gram126_run : box30129_12_gram108_right.bind (run row30129Orientation.signs 0 0x0) = box30129_12_gram108_right :=
  run_from_zero row30129Orientation.signs 0 box30129_12_gram108_right

private def box30129_12_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram108_right 0 0 2 8 (-173693487255782) false).map Grid.toRows)
private def box30129_12_gram126_left : Option (Grid 12) := box30129_12_gram126_leftRows.map Grid.ofRows
private theorem box30129_12_gram126_left_eq : splitChild? row30129Orientation.signs box30129_12_gram108_right 0 0 2 8 (-173693487255782) false = box30129_12_gram126_left := by decide +kernel

private def box30129_12_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram108_right 0 0 2 8 (-173693487255782) true).map Grid.toRows)
private def box30129_12_gram126_right : Option (Grid 12) := box30129_12_gram126_rightRows.map Grid.ofRows
private theorem box30129_12_gram126_right_eq : splitChild? row30129Orientation.signs box30129_12_gram108_right 0 0 2 8 (-173693487255782) true = box30129_12_gram126_right := by decide +kernel

private def box30129_12_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram126_left.bind (run row30129Orientation.signs 2 0x80548562))).map Grid.toRows)
private def box30129_12_gram127_run0 : Option (Grid 12) := box30129_12_gram127_run0Rows.map Grid.ofRows
private theorem box30129_12_gram127_run0_eq : (box30129_12_gram126_left.bind (run row30129Orientation.signs 2 0x80548562)) = box30129_12_gram127_run0 := by decide +kernel

private theorem box30129_12_gram127_run : box30129_12_gram126_left.bind (run row30129Orientation.signs 2 0x80548562) = box30129_12_gram127_run0 :=
  box30129_12_gram127_run0_eq

def box30129_12_gram127 : Tree 12 := .close 2 0x80548562
private theorem box30129_12_gram127_checked : box30129_12_gram127.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram126_left = true :=
  Tree.checkToFrom_close_eq box30129_12_gram127_run (by decide +kernel)

private def box30129_12_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram126_right.bind (run row30129Orientation.signs 2 0x65828652))).map Grid.toRows)
private def box30129_12_gram128_run0 : Option (Grid 12) := box30129_12_gram128_run0Rows.map Grid.ofRows
private theorem box30129_12_gram128_run0_eq : (box30129_12_gram126_right.bind (run row30129Orientation.signs 2 0x65828652)) = box30129_12_gram128_run0 := by decide +kernel

private theorem box30129_12_gram128_run : box30129_12_gram126_right.bind (run row30129Orientation.signs 2 0x65828652) = box30129_12_gram128_run0 :=
  box30129_12_gram128_run0_eq

private def box30129_12_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram128_run0 0 0 5 8 (-56285321149305) false).map Grid.toRows)
private def box30129_12_gram128_left : Option (Grid 12) := box30129_12_gram128_leftRows.map Grid.ofRows
private theorem box30129_12_gram128_left_eq : splitChild? row30129Orientation.signs box30129_12_gram128_run0 0 0 5 8 (-56285321149305) false = box30129_12_gram128_left := by decide +kernel

private def box30129_12_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram128_run0 0 0 5 8 (-56285321149305) true).map Grid.toRows)
private def box30129_12_gram128_right : Option (Grid 12) := box30129_12_gram128_rightRows.map Grid.ofRows
private theorem box30129_12_gram128_right_eq : splitChild? row30129Orientation.signs box30129_12_gram128_run0 0 0 5 8 (-56285321149305) true = box30129_12_gram128_right := by decide +kernel

private def box30129_12_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram128_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_12_gram129_run0 : Option (Grid 12) := box30129_12_gram129_run0Rows.map Grid.ofRows
private theorem box30129_12_gram129_run0_eq : (box30129_12_gram128_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_12_gram129_run0 := by decide +kernel

private theorem box30129_12_gram129_run : box30129_12_gram128_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_12_gram129_run0 :=
  box30129_12_gram129_run0_eq

def box30129_12_gram129 : Tree 12 := .close 1 0x8054
private theorem box30129_12_gram129_checked : box30129_12_gram129.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram128_left = true :=
  Tree.checkToFrom_close_eq box30129_12_gram129_run (by decide +kernel)

private def box30129_12_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram128_right.bind (run row30129Orientation.signs 4 0x856265b886b58652))).map Grid.toRows)
private def box30129_12_gram130_run0 : Option (Grid 12) := box30129_12_gram130_run0Rows.map Grid.ofRows
private theorem box30129_12_gram130_run0_eq : (box30129_12_gram128_right.bind (run row30129Orientation.signs 4 0x856265b886b58652)) = box30129_12_gram130_run0 := by decide +kernel

private theorem box30129_12_gram130_run : box30129_12_gram128_right.bind (run row30129Orientation.signs 4 0x856265b886b58652) = box30129_12_gram130_run0 :=
  box30129_12_gram130_run0_eq

def box30129_12_gram130 : Tree 12 := .close 4 0x856265b886b58652
private theorem box30129_12_gram130_checked : box30129_12_gram130.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram128_right = true :=
  Tree.checkToFrom_close_eq box30129_12_gram130_run (by decide +kernel)

def box30129_12_gram128 : Tree 12 := .split 2 0x65828652 5 8 (-56285321149305) box30129_12_gram129 box30129_12_gram130
private theorem box30129_12_gram128_checked : box30129_12_gram128.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram126_right = true :=
  Tree.checkToFrom_split_eq box30129_12_gram128_run box30129_12_gram128_left_eq box30129_12_gram128_right_eq box30129_12_gram129_checked box30129_12_gram130_checked

def box30129_12_gram126 : Tree 12 := .split 0 0x0 2 8 (-173693487255782) box30129_12_gram127 box30129_12_gram128
private theorem box30129_12_gram126_checked : box30129_12_gram126.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram108_right = true :=
  Tree.checkToFrom_split_eq box30129_12_gram126_run box30129_12_gram126_left_eq box30129_12_gram126_right_eq box30129_12_gram127_checked box30129_12_gram128_checked

def box30129_12_gram108 : Tree 12 := .split 0 0x0 4 5 (160423391992112) box30129_12_gram109 box30129_12_gram126
private theorem box30129_12_gram108_checked : box30129_12_gram108.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram106_right = true :=
  Tree.checkToFrom_split_eq box30129_12_gram108_run box30129_12_gram108_left_eq box30129_12_gram108_right_eq box30129_12_gram109_checked box30129_12_gram126_checked

def box30129_12_gram106 : Tree 12 := .split 0 0x0 5 8 (-85982480814152) box30129_12_gram107 box30129_12_gram108
private theorem box30129_12_gram106_checked : box30129_12_gram106.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram105_left = true :=
  Tree.checkToFrom_split_eq box30129_12_gram106_run box30129_12_gram106_left_eq box30129_12_gram106_right_eq box30129_12_gram107_checked box30129_12_gram108_checked

private theorem box30129_12_gram131_run : box30129_12_gram105_right.bind (run row30129Orientation.signs 0 0x0) = box30129_12_gram105_right :=
  run_from_zero row30129Orientation.signs 0 box30129_12_gram105_right

private def box30129_12_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram105_right 0 0 5 8 (-85982480814152) false).map Grid.toRows)
private def box30129_12_gram131_left : Option (Grid 12) := box30129_12_gram131_leftRows.map Grid.ofRows
private theorem box30129_12_gram131_left_eq : splitChild? row30129Orientation.signs box30129_12_gram105_right 0 0 5 8 (-85982480814152) false = box30129_12_gram131_left := by decide +kernel

private def box30129_12_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram105_right 0 0 5 8 (-85982480814152) true).map Grid.toRows)
private def box30129_12_gram131_right : Option (Grid 12) := box30129_12_gram131_rightRows.map Grid.ofRows
private theorem box30129_12_gram131_right_eq : splitChild? row30129Orientation.signs box30129_12_gram105_right 0 0 5 8 (-85982480814152) true = box30129_12_gram131_right := by decide +kernel

private def box30129_12_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram131_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_12_gram132_run0 : Option (Grid 12) := box30129_12_gram132_run0Rows.map Grid.ofRows
private theorem box30129_12_gram132_run0_eq : (box30129_12_gram131_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_12_gram132_run0 := by decide +kernel

private theorem box30129_12_gram132_run : box30129_12_gram131_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_12_gram132_run0 :=
  box30129_12_gram132_run0_eq

def box30129_12_gram132 : Tree 12 := .close 1 0x8054
private theorem box30129_12_gram132_checked : box30129_12_gram132.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram131_left = true :=
  Tree.checkToFrom_close_eq box30129_12_gram132_run (by decide +kernel)

private theorem box30129_12_gram133_run : box30129_12_gram131_right.bind (run row30129Orientation.signs 0 0x0) = box30129_12_gram131_right :=
  run_from_zero row30129Orientation.signs 0 box30129_12_gram131_right

private def box30129_12_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram131_right 0 0 4 5 (160423391992112) false).map Grid.toRows)
private def box30129_12_gram133_left : Option (Grid 12) := box30129_12_gram133_leftRows.map Grid.ofRows
private theorem box30129_12_gram133_left_eq : splitChild? row30129Orientation.signs box30129_12_gram131_right 0 0 4 5 (160423391992112) false = box30129_12_gram133_left := by decide +kernel

private def box30129_12_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram131_right 0 0 4 5 (160423391992112) true).map Grid.toRows)
private def box30129_12_gram133_right : Option (Grid 12) := box30129_12_gram133_rightRows.map Grid.ofRows
private theorem box30129_12_gram133_right_eq : splitChild? row30129Orientation.signs box30129_12_gram131_right 0 0 4 5 (160423391992112) true = box30129_12_gram133_right := by decide +kernel

private def box30129_12_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram133_left.bind (run row30129Orientation.signs 3 0xb19491544251))).map Grid.toRows)
private def box30129_12_gram134_run0 : Option (Grid 12) := box30129_12_gram134_run0Rows.map Grid.ofRows
private theorem box30129_12_gram134_run0_eq : (box30129_12_gram133_left.bind (run row30129Orientation.signs 3 0xb19491544251)) = box30129_12_gram134_run0 := by decide +kernel

private theorem box30129_12_gram134_run : box30129_12_gram133_left.bind (run row30129Orientation.signs 3 0xb19491544251) = box30129_12_gram134_run0 :=
  box30129_12_gram134_run0_eq

private def box30129_12_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram134_run0 0 0 2 8 (-103899361910065) false).map Grid.toRows)
private def box30129_12_gram134_left : Option (Grid 12) := box30129_12_gram134_leftRows.map Grid.ofRows
private theorem box30129_12_gram134_left_eq : splitChild? row30129Orientation.signs box30129_12_gram134_run0 0 0 2 8 (-103899361910065) false = box30129_12_gram134_left := by decide +kernel

private def box30129_12_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram134_run0 0 0 2 8 (-103899361910065) true).map Grid.toRows)
private def box30129_12_gram134_right : Option (Grid 12) := box30129_12_gram134_rightRows.map Grid.ofRows
private theorem box30129_12_gram134_right_eq : splitChild? row30129Orientation.signs box30129_12_gram134_run0 0 0 2 8 (-103899361910065) true = box30129_12_gram134_right := by decide +kernel

private def box30129_12_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram134_left.bind (run row30129Orientation.signs 1 0x8652))).map Grid.toRows)
private def box30129_12_gram135_run0 : Option (Grid 12) := box30129_12_gram135_run0Rows.map Grid.ofRows
private theorem box30129_12_gram135_run0_eq : (box30129_12_gram134_left.bind (run row30129Orientation.signs 1 0x8652)) = box30129_12_gram135_run0 := by decide +kernel

private theorem box30129_12_gram135_run : box30129_12_gram134_left.bind (run row30129Orientation.signs 1 0x8652) = box30129_12_gram135_run0 :=
  box30129_12_gram135_run0_eq

private def box30129_12_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram135_run0 0 0 5 8 (-56285321149305) false).map Grid.toRows)
private def box30129_12_gram135_left : Option (Grid 12) := box30129_12_gram135_leftRows.map Grid.ofRows
private theorem box30129_12_gram135_left_eq : splitChild? row30129Orientation.signs box30129_12_gram135_run0 0 0 5 8 (-56285321149305) false = box30129_12_gram135_left := by decide +kernel

private def box30129_12_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram135_run0 0 0 5 8 (-56285321149305) true).map Grid.toRows)
private def box30129_12_gram135_right : Option (Grid 12) := box30129_12_gram135_rightRows.map Grid.ofRows
private theorem box30129_12_gram135_right_eq : splitChild? row30129Orientation.signs box30129_12_gram135_run0 0 0 5 8 (-56285321149305) true = box30129_12_gram135_right := by decide +kernel

private def box30129_12_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram135_left.bind (run row30129Orientation.signs 23 0x2194425164b842b886b5b2652194658242b886b5658286b5658286b5b265658286b5ba85b485b285a28598546582))).map Grid.toRows)
private def box30129_12_gram136_run0 : Option (Grid 12) := box30129_12_gram136_run0Rows.map Grid.ofRows
private theorem box30129_12_gram136_run0_eq : (box30129_12_gram135_left.bind (run row30129Orientation.signs 23 0x2194425164b842b886b5b2652194658242b886b5658286b5658286b5b265658286b5ba85b485b285a28598546582)) = box30129_12_gram136_run0 := by decide +kernel

private theorem box30129_12_gram136_run : box30129_12_gram135_left.bind (run row30129Orientation.signs 23 0x2194425164b842b886b5b2652194658242b886b5658286b5658286b5b265658286b5ba85b485b285a28598546582) = box30129_12_gram136_run0 :=
  box30129_12_gram136_run0_eq

private def box30129_12_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram136_run0 0 0 4 5 (138794929577721) false).map Grid.toRows)
private def box30129_12_gram136_left : Option (Grid 12) := box30129_12_gram136_leftRows.map Grid.ofRows
private theorem box30129_12_gram136_left_eq : splitChild? row30129Orientation.signs box30129_12_gram136_run0 0 0 4 5 (138794929577721) false = box30129_12_gram136_left := by decide +kernel

private def box30129_12_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram136_run0 0 0 4 5 (138794929577721) true).map Grid.toRows)
private def box30129_12_gram136_right : Option (Grid 12) := box30129_12_gram136_rightRows.map Grid.ofRows
private theorem box30129_12_gram136_right_eq : splitChild? row30129Orientation.signs box30129_12_gram136_run0 0 0 4 5 (138794929577721) true = box30129_12_gram136_right := by decide +kernel

private def box30129_12_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram136_left.bind (run row30129Orientation.signs 32 0x50b4b06240624052504250b1b120b0546054b0624062605250b164b864b5b185b265b194b0926582b482b0628152904290512194b28460545042405142b8b49886b5b265b29491546582984250424251))).map Grid.toRows)
private def box30129_12_gram137_run0 : Option (Grid 12) := box30129_12_gram137_run0Rows.map Grid.ofRows
private theorem box30129_12_gram137_run0_eq : (box30129_12_gram136_left.bind (run row30129Orientation.signs 32 0x50b4b06240624052504250b1b120b0546054b0624062605250b164b864b5b185b265b194b0926582b482b0628152904290512194b28460545042405142b8b49886b5b265b29491546582984250424251)) = box30129_12_gram137_run0 := by decide +kernel

private def box30129_12_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram137_run0.bind (run row30129Orientation.signs 8 0x50b4b06240624052504250b1b120b054))).map Grid.toRows)
private def box30129_12_gram137_run32 : Option (Grid 12) := box30129_12_gram137_run32Rows.map Grid.ofRows
private theorem box30129_12_gram137_run32_eq : (box30129_12_gram137_run0.bind (run row30129Orientation.signs 8 0x50b4b06240624052504250b1b120b054)) = box30129_12_gram137_run32 := by decide +kernel

private theorem box30129_12_gram137_run : box30129_12_gram136_left.bind (run row30129Orientation.signs 40 0x50b4b06240624052504250b1b120b0546054b0624062605250b164b864b5b185b265b194b0926582b482b0628152904290512194b28460545042405142b8b49886b5b265b29491546582984250424251) = box30129_12_gram137_run32 :=
  run_from_eq row30129Orientation.signs 32 8 0x50b4b06240624052504250b1b120b0546054b0624062605250b164b864b5b185b265b194b0926582b482b0628152904290512194b28460545042405142b8b49886b5b265b29491546582984250424251 box30129_12_gram137_run0_eq (box30129_12_gram137_run32_eq)

def box30129_12_gram137 : Tree 12 := .close 40 0x50b4b06240624052504250b1b120b0546054b0624062605250b164b864b5b185b265b194b0926582b482b0628152904290512194b28460545042405142b8b49886b5b265b29491546582984250424251
private theorem box30129_12_gram137_checked : box30129_12_gram137.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram136_left = true :=
  Tree.checkToFrom_close_eq box30129_12_gram137_run (by decide +kernel)

private def box30129_12_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram136_right.bind (run row30129Orientation.signs 32 0xb790b71090a7b054905470547063b06240624052a942764260425042a0b150b1b7a14251a04121b06420b12042b864b560b572a56485b265b294b0546582b062406250424251405142b886b564b5b26571a4b0a4b594b294b084a254215460546582806280526052a042504242519051405142b886b564b57195b485a485b26575a4b194915421546582a052504242515041))).map Grid.toRows)
private def box30129_12_gram138_run0 : Option (Grid 12) := box30129_12_gram138_run0Rows.map Grid.ofRows
private theorem box30129_12_gram138_run0_eq : (box30129_12_gram136_right.bind (run row30129Orientation.signs 32 0xb790b71090a7b054905470547063b06240624052a942764260425042a0b150b1b7a14251a04121b06420b12042b864b560b572a56485b265b294b0546582b062406250424251405142b886b564b5b26571a4b0a4b594b294b084a254215460546582806280526052a042504242519051405142b886b564b57195b485a485b26575a4b194915421546582a052504242515041)) = box30129_12_gram138_run0 := by decide +kernel

private def box30129_12_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram138_run0.bind (run row30129Orientation.signs 32 0xb790b71090a7b054905470547063b06240624052a942764260425042a0b150b1b7a14251a04121b06420b12042b864b560b572a56485b265b294b0546582b062406250424251405142b886b564b5b26571a4))).map Grid.toRows)
private def box30129_12_gram138_run32 : Option (Grid 12) := box30129_12_gram138_run32Rows.map Grid.ofRows
private theorem box30129_12_gram138_run32_eq : (box30129_12_gram138_run0.bind (run row30129Orientation.signs 32 0xb790b71090a7b054905470547063b06240624052a942764260425042a0b150b1b7a14251a04121b06420b12042b864b560b572a56485b265b294b0546582b062406250424251405142b886b564b5b26571a4)) = box30129_12_gram138_run32 := by decide +kernel

private def box30129_12_gram138_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram138_run32.bind (run row30129Orientation.signs 9 0xb790b71090a7b054905470547063b0624062))).map Grid.toRows)
private def box30129_12_gram138_run64 : Option (Grid 12) := box30129_12_gram138_run64Rows.map Grid.ofRows
private theorem box30129_12_gram138_run64_eq : (box30129_12_gram138_run32.bind (run row30129Orientation.signs 9 0xb790b71090a7b054905470547063b0624062)) = box30129_12_gram138_run64 := by decide +kernel

private theorem box30129_12_gram138_run : box30129_12_gram136_right.bind (run row30129Orientation.signs 73 0xb790b71090a7b054905470547063b06240624052a942764260425042a0b150b1b7a14251a04121b06420b12042b864b560b572a56485b265b294b0546582b062406250424251405142b886b564b5b26571a4b0a4b594b294b084a254215460546582806280526052a042504242519051405142b886b564b57195b485a485b26575a4b194915421546582a052504242515041) = box30129_12_gram138_run64 :=
  run_from_eq row30129Orientation.signs 32 41 0xb790b71090a7b054905470547063b06240624052a942764260425042a0b150b1b7a14251a04121b06420b12042b864b560b572a56485b265b294b0546582b062406250424251405142b886b564b5b26571a4b0a4b594b294b084a254215460546582806280526052a042504242519051405142b886b564b57195b485a485b26575a4b194915421546582a052504242515041 box30129_12_gram138_run0_eq (run_from_eq row30129Orientation.signs 32 9 0xb790b71090a7b054905470547063b06240624052a942764260425042a0b150b1b7a14251a04121b06420b12042b864b560b572a56485b265b294b0546582b062406250424251405142b886b564b5b26571a4 box30129_12_gram138_run32_eq (box30129_12_gram138_run64_eq))

def box30129_12_gram138 : Tree 12 := .close 73 0xb790b71090a7b054905470547063b06240624052a942764260425042a0b150b1b7a14251a04121b06420b12042b864b560b572a56485b265b294b0546582b062406250424251405142b886b564b5b26571a4b0a4b594b294b084a254215460546582806280526052a042504242519051405142b886b564b57195b485a485b26575a4b194915421546582a052504242515041
private theorem box30129_12_gram138_checked : box30129_12_gram138.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram136_right = true :=
  Tree.checkToFrom_close_eq box30129_12_gram138_run (by decide +kernel)

def box30129_12_gram136 : Tree 12 := .split 23 0x2194425164b842b886b5b2652194658242b886b5658286b5658286b5b265658286b5ba85b485b285a28598546582 4 5 (138794929577721) box30129_12_gram137 box30129_12_gram138
private theorem box30129_12_gram136_checked : box30129_12_gram136.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram135_left = true :=
  Tree.checkToFrom_split_eq box30129_12_gram136_run box30129_12_gram136_left_eq box30129_12_gram136_right_eq box30129_12_gram137_checked box30129_12_gram138_checked

private def box30129_12_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram135_right.bind (run row30129Orientation.signs 23 0x64b8b28686b5219465828652425142b8b28686b521946582865242b8b28686b5658286b56582865286b565828652))).map Grid.toRows)
private def box30129_12_gram139_run0 : Option (Grid 12) := box30129_12_gram139_run0Rows.map Grid.ofRows
private theorem box30129_12_gram139_run0_eq : (box30129_12_gram135_right.bind (run row30129Orientation.signs 23 0x64b8b28686b5219465828652425142b8b28686b521946582865242b8b28686b5658286b56582865286b565828652)) = box30129_12_gram139_run0 := by decide +kernel

private theorem box30129_12_gram139_run : box30129_12_gram135_right.bind (run row30129Orientation.signs 23 0x64b8b28686b5219465828652425142b8b28686b521946582865242b8b28686b5658286b56582865286b565828652) = box30129_12_gram139_run0 :=
  box30129_12_gram139_run0_eq

private def box30129_12_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram139_run0 0 0 4 5 (138794929577721) false).map Grid.toRows)
private def box30129_12_gram139_left : Option (Grid 12) := box30129_12_gram139_leftRows.map Grid.ofRows
private theorem box30129_12_gram139_left_eq : splitChild? row30129Orientation.signs box30129_12_gram139_run0 0 0 4 5 (138794929577721) false = box30129_12_gram139_left := by decide +kernel

private def box30129_12_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram139_run0 0 0 4 5 (138794929577721) true).map Grid.toRows)
private def box30129_12_gram139_right : Option (Grid 12) := box30129_12_gram139_rightRows.map Grid.ofRows
private theorem box30129_12_gram139_right_eq : splitChild? row30129Orientation.signs box30129_12_gram139_run0 0 0 4 5 (138794929577721) true = box30129_12_gram139_right := by decide +kernel

private def box30129_12_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram139_left.bind (run row30129Orientation.signs 9 0x205150414062605450424051645250424251))).map Grid.toRows)
private def box30129_12_gram140_run0 : Option (Grid 12) := box30129_12_gram140_run0Rows.map Grid.ofRows
private theorem box30129_12_gram140_run0_eq : (box30129_12_gram139_left.bind (run row30129Orientation.signs 9 0x205150414062605450424051645250424251)) = box30129_12_gram140_run0 := by decide +kernel

private theorem box30129_12_gram140_run : box30129_12_gram139_left.bind (run row30129Orientation.signs 9 0x205150414062605450424051645250424251) = box30129_12_gram140_run0 :=
  box30129_12_gram140_run0_eq

def box30129_12_gram140 : Tree 12 := .close 9 0x205150414062605450424051645250424251
private theorem box30129_12_gram140_checked : box30129_12_gram140.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram139_left = true :=
  Tree.checkToFrom_close_eq box30129_12_gram140_run (by decide +kernel)

private def box30129_12_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram139_right.bind (run row30129Orientation.signs 16 0x64204210605440624251405164b842b8b4856485608521548052504242515041))).map Grid.toRows)
private def box30129_12_gram141_run0 : Option (Grid 12) := box30129_12_gram141_run0Rows.map Grid.ofRows
private theorem box30129_12_gram141_run0_eq : (box30129_12_gram139_right.bind (run row30129Orientation.signs 16 0x64204210605440624251405164b842b8b4856485608521548052504242515041)) = box30129_12_gram141_run0 := by decide +kernel

private theorem box30129_12_gram141_run : box30129_12_gram139_right.bind (run row30129Orientation.signs 16 0x64204210605440624251405164b842b8b4856485608521548052504242515041) = box30129_12_gram141_run0 :=
  box30129_12_gram141_run0_eq

def box30129_12_gram141 : Tree 12 := .close 16 0x64204210605440624251405164b842b8b4856485608521548052504242515041
private theorem box30129_12_gram141_checked : box30129_12_gram141.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram139_right = true :=
  Tree.checkToFrom_close_eq box30129_12_gram141_run (by decide +kernel)

def box30129_12_gram139 : Tree 12 := .split 23 0x64b8b28686b5219465828652425142b8b28686b521946582865242b8b28686b5658286b56582865286b565828652 4 5 (138794929577721) box30129_12_gram140 box30129_12_gram141
private theorem box30129_12_gram139_checked : box30129_12_gram139.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram135_right = true :=
  Tree.checkToFrom_split_eq box30129_12_gram139_run box30129_12_gram139_left_eq box30129_12_gram139_right_eq box30129_12_gram140_checked box30129_12_gram141_checked

def box30129_12_gram135 : Tree 12 := .split 1 0x8652 5 8 (-56285321149305) box30129_12_gram136 box30129_12_gram139
private theorem box30129_12_gram135_checked : box30129_12_gram135.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram134_left = true :=
  Tree.checkToFrom_split_eq box30129_12_gram135_run box30129_12_gram135_left_eq box30129_12_gram135_right_eq box30129_12_gram136_checked box30129_12_gram139_checked

private theorem box30129_12_gram142_run : box30129_12_gram134_right.bind (run row30129Orientation.signs 0 0x0) = box30129_12_gram134_right :=
  run_from_zero row30129Orientation.signs 0 box30129_12_gram134_right

private def box30129_12_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram134_right 0 0 5 8 (-56285321149305) false).map Grid.toRows)
private def box30129_12_gram142_left : Option (Grid 12) := box30129_12_gram142_leftRows.map Grid.ofRows
private theorem box30129_12_gram142_left_eq : splitChild? row30129Orientation.signs box30129_12_gram134_right 0 0 5 8 (-56285321149305) false = box30129_12_gram142_left := by decide +kernel

private def box30129_12_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram134_right 0 0 5 8 (-56285321149305) true).map Grid.toRows)
private def box30129_12_gram142_right : Option (Grid 12) := box30129_12_gram142_rightRows.map Grid.ofRows
private theorem box30129_12_gram142_right_eq : splitChild? row30129Orientation.signs box30129_12_gram134_right 0 0 5 8 (-56285321149305) true = box30129_12_gram142_right := by decide +kernel

private def box30129_12_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram142_left.bind (run row30129Orientation.signs 32 0x504150b2b0624062605250b14251502142b864b521b5b265b194b28421546582b562b062b152b052605250424251405164b842b8b498b265b284215486b26582b56298425042425142b8b265b284215486b26582b56242b8b265b28486b26582b56242512194b28486b2425142b82194b28442512194425121ba42b886b5ba85b485b285a285b1859854))).map Grid.toRows)
private def box30129_12_gram143_run0 : Option (Grid 12) := box30129_12_gram143_run0Rows.map Grid.ofRows
private theorem box30129_12_gram143_run0_eq : (box30129_12_gram142_left.bind (run row30129Orientation.signs 32 0x504150b2b0624062605250b14251502142b864b521b5b265b194b28421546582b562b062b152b052605250424251405164b842b8b498b265b284215486b26582b56298425042425142b8b265b284215486b26582b56242b8b265b28486b26582b56242512194b28486b2425142b82194b28442512194425121ba42b886b5ba85b485b285a285b1859854)) = box30129_12_gram143_run0 := by decide +kernel

private def box30129_12_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram143_run0.bind (run row30129Orientation.signs 32 0x504150b2b0624062605250b14251502142b864b521b5b265b194b28421546582b562b062b152b052605250424251405164b842b8b498b265b284215486b26582b56298425042425142b8))).map Grid.toRows)
private def box30129_12_gram143_run32 : Option (Grid 12) := box30129_12_gram143_run32Rows.map Grid.ofRows
private theorem box30129_12_gram143_run32_eq : (box30129_12_gram143_run0.bind (run row30129Orientation.signs 32 0x504150b2b0624062605250b14251502142b864b521b5b265b194b28421546582b562b062b152b052605250424251405164b842b8b498b265b284215486b26582b56298425042425142b8)) = box30129_12_gram143_run32 := by decide +kernel

private def box30129_12_gram143_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram143_run32.bind (run row30129Orientation.signs 5 0x504150b2b06240626052))).map Grid.toRows)
private def box30129_12_gram143_run64 : Option (Grid 12) := box30129_12_gram143_run64Rows.map Grid.ofRows
private theorem box30129_12_gram143_run64_eq : (box30129_12_gram143_run32.bind (run row30129Orientation.signs 5 0x504150b2b06240626052)) = box30129_12_gram143_run64 := by decide +kernel

private theorem box30129_12_gram143_run : box30129_12_gram142_left.bind (run row30129Orientation.signs 69 0x504150b2b0624062605250b14251502142b864b521b5b265b194b28421546582b562b062b152b052605250424251405164b842b8b498b265b284215486b26582b56298425042425142b8b265b284215486b26582b56242b8b265b28486b26582b56242512194b28486b2425142b82194b28442512194425121ba42b886b5ba85b485b285a285b1859854) = box30129_12_gram143_run64 :=
  run_from_eq row30129Orientation.signs 32 37 0x504150b2b0624062605250b14251502142b864b521b5b265b194b28421546582b562b062b152b052605250424251405164b842b8b498b265b284215486b26582b56298425042425142b8b265b284215486b26582b56242b8b265b28486b26582b56242512194b28486b2425142b82194b28442512194425121ba42b886b5ba85b485b285a285b1859854 box30129_12_gram143_run0_eq (run_from_eq row30129Orientation.signs 32 5 0x504150b2b0624062605250b14251502142b864b521b5b265b194b28421546582b562b062b152b052605250424251405164b842b8b498b265b284215486b26582b56298425042425142b8 box30129_12_gram143_run32_eq (box30129_12_gram143_run64_eq))

def box30129_12_gram143 : Tree 12 := .close 69 0x504150b2b0624062605250b14251502142b864b521b5b265b194b28421546582b562b062b152b052605250424251405164b842b8b498b265b284215486b26582b56298425042425142b8b265b284215486b26582b56242b8b265b28486b26582b56242512194b28486b2425142b82194b28442512194425121ba42b886b5ba85b485b285a285b1859854
private theorem box30129_12_gram143_checked : box30129_12_gram143.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram142_left = true :=
  Tree.checkToFrom_close_eq box30129_12_gram143_run (by decide +kernel)

private def box30129_12_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram142_right.bind (run row30129Orientation.signs 32 0xb51050b2b062b152b052605250b1b185b265b284b1846582b562b0628152b05260525042405142b886b5b265b284b482b5625042425142b82185b2652194b2846582425142b886b5b26521946582425142b886b5b26581a42194658242b886b5a485b28565828652))).map Grid.toRows)
private def box30129_12_gram144_run0 : Option (Grid 12) := box30129_12_gram144_run0Rows.map Grid.ofRows
private theorem box30129_12_gram144_run0_eq : (box30129_12_gram142_right.bind (run row30129Orientation.signs 32 0xb51050b2b062b152b052605250b1b185b265b284b1846582b562b0628152b05260525042405142b886b5b265b284b482b5625042425142b82185b2652194b2846582425142b886b5b26521946582425142b886b5b26581a42194658242b886b5a485b28565828652)) = box30129_12_gram144_run0 := by decide +kernel

private def box30129_12_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram144_run0.bind (run row30129Orientation.signs 20 0xb51050b2b062b152b052605250b1b185b265b284b1846582b562b0628152b05260525042405142b8))).map Grid.toRows)
private def box30129_12_gram144_run32 : Option (Grid 12) := box30129_12_gram144_run32Rows.map Grid.ofRows
private theorem box30129_12_gram144_run32_eq : (box30129_12_gram144_run0.bind (run row30129Orientation.signs 20 0xb51050b2b062b152b052605250b1b185b265b284b1846582b562b0628152b05260525042405142b8)) = box30129_12_gram144_run32 := by decide +kernel

private theorem box30129_12_gram144_run : box30129_12_gram142_right.bind (run row30129Orientation.signs 52 0xb51050b2b062b152b052605250b1b185b265b284b1846582b562b0628152b05260525042405142b886b5b265b284b482b5625042425142b82185b2652194b2846582425142b886b5b26521946582425142b886b5b26581a42194658242b886b5a485b28565828652) = box30129_12_gram144_run32 :=
  run_from_eq row30129Orientation.signs 32 20 0xb51050b2b062b152b052605250b1b185b265b284b1846582b562b0628152b05260525042405142b886b5b265b284b482b5625042425142b82185b2652194b2846582425142b886b5b26521946582425142b886b5b26581a42194658242b886b5a485b28565828652 box30129_12_gram144_run0_eq (box30129_12_gram144_run32_eq)

def box30129_12_gram144 : Tree 12 := .close 52 0xb51050b2b062b152b052605250b1b185b265b284b1846582b562b0628152b05260525042405142b886b5b265b284b482b5625042425142b82185b2652194b2846582425142b886b5b26521946582425142b886b5b26581a42194658242b886b5a485b28565828652
private theorem box30129_12_gram144_checked : box30129_12_gram144.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram142_right = true :=
  Tree.checkToFrom_close_eq box30129_12_gram144_run (by decide +kernel)

def box30129_12_gram142 : Tree 12 := .split 0 0x0 5 8 (-56285321149305) box30129_12_gram143 box30129_12_gram144
private theorem box30129_12_gram142_checked : box30129_12_gram142.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram134_right = true :=
  Tree.checkToFrom_split_eq box30129_12_gram142_run box30129_12_gram142_left_eq box30129_12_gram142_right_eq box30129_12_gram143_checked box30129_12_gram144_checked

def box30129_12_gram134 : Tree 12 := .split 3 0xb19491544251 2 8 (-103899361910065) box30129_12_gram135 box30129_12_gram142
private theorem box30129_12_gram134_checked : box30129_12_gram134.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram133_left = true :=
  Tree.checkToFrom_split_eq box30129_12_gram134_run box30129_12_gram134_left_eq box30129_12_gram134_right_eq box30129_12_gram135_checked box30129_12_gram142_checked

private def box30129_12_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram133_right.bind (run row30129Orientation.signs 8 0x2195b48575a481a471a498549154a451))).map Grid.toRows)
private def box30129_12_gram145_run0 : Option (Grid 12) := box30129_12_gram145_run0Rows.map Grid.ofRows
private theorem box30129_12_gram145_run0_eq : (box30129_12_gram133_right.bind (run row30129Orientation.signs 8 0x2195b48575a481a471a498549154a451)) = box30129_12_gram145_run0 := by decide +kernel

private theorem box30129_12_gram145_run : box30129_12_gram133_right.bind (run row30129Orientation.signs 8 0x2195b48575a481a471a498549154a451) = box30129_12_gram145_run0 :=
  box30129_12_gram145_run0_eq

private def box30129_12_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram145_run0 0 0 2 8 (-103899361910065) false).map Grid.toRows)
private def box30129_12_gram145_left : Option (Grid 12) := box30129_12_gram145_leftRows.map Grid.ofRows
private theorem box30129_12_gram145_left_eq : splitChild? row30129Orientation.signs box30129_12_gram145_run0 0 0 2 8 (-103899361910065) false = box30129_12_gram145_left := by decide +kernel

private def box30129_12_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram145_run0 0 0 2 8 (-103899361910065) true).map Grid.toRows)
private def box30129_12_gram145_right : Option (Grid 12) := box30129_12_gram145_rightRows.map Grid.ofRows
private theorem box30129_12_gram145_right_eq : splitChild? row30129Orientation.signs box30129_12_gram145_run0 0 0 2 8 (-103899361910065) true = box30129_12_gram145_right := by decide +kernel

private theorem box30129_12_gram146_run : box30129_12_gram145_left.bind (run row30129Orientation.signs 0 0x0) = box30129_12_gram145_left :=
  run_from_zero row30129Orientation.signs 0 box30129_12_gram145_left

private def box30129_12_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram145_left 0 0 5 8 (-56285321149305) false).map Grid.toRows)
private def box30129_12_gram146_left : Option (Grid 12) := box30129_12_gram146_leftRows.map Grid.ofRows
private theorem box30129_12_gram146_left_eq : splitChild? row30129Orientation.signs box30129_12_gram145_left 0 0 5 8 (-56285321149305) false = box30129_12_gram146_left := by decide +kernel

private def box30129_12_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram145_left 0 0 5 8 (-56285321149305) true).map Grid.toRows)
private def box30129_12_gram146_right : Option (Grid 12) := box30129_12_gram146_rightRows.map Grid.ofRows
private theorem box30129_12_gram146_right_eq : splitChild? row30129Orientation.signs box30129_12_gram145_left 0 0 5 8 (-56285321149305) true = box30129_12_gram146_right := by decide +kernel

private def box30129_12_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram146_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_12_gram147_run0 : Option (Grid 12) := box30129_12_gram147_run0Rows.map Grid.ofRows
private theorem box30129_12_gram147_run0_eq : (box30129_12_gram146_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_12_gram147_run0 := by decide +kernel

private theorem box30129_12_gram147_run : box30129_12_gram146_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_12_gram147_run0 :=
  box30129_12_gram147_run0_eq

def box30129_12_gram147 : Tree 12 := .close 1 0x8054
private theorem box30129_12_gram147_checked : box30129_12_gram147.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram146_left = true :=
  Tree.checkToFrom_close_eq box30129_12_gram147_run (by decide +kernel)

private def box30129_12_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram146_right.bind (run row30129Orientation.signs 32 0x64b842b8b28686b56085217465825082806286528052504142b8b28686b5608565828652405186b565825082806286b560856582806286528052504186b5648565824051504186b572a5b285a28565828652))).map Grid.toRows)
private def box30129_12_gram148_run0 : Option (Grid 12) := box30129_12_gram148_run0Rows.map Grid.ofRows
private theorem box30129_12_gram148_run0_eq : (box30129_12_gram146_right.bind (run row30129Orientation.signs 32 0x64b842b8b28686b56085217465825082806286528052504142b8b28686b5608565828652405186b565825082806286b560856582806286528052504186b5648565824051504186b572a5b285a28565828652)) = box30129_12_gram148_run0 := by decide +kernel

private def box30129_12_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram148_run0.bind (run row30129Orientation.signs 9 0x64b842b8b28686b560852174658250828062))).map Grid.toRows)
private def box30129_12_gram148_run32 : Option (Grid 12) := box30129_12_gram148_run32Rows.map Grid.ofRows
private theorem box30129_12_gram148_run32_eq : (box30129_12_gram148_run0.bind (run row30129Orientation.signs 9 0x64b842b8b28686b560852174658250828062)) = box30129_12_gram148_run32 := by decide +kernel

private theorem box30129_12_gram148_run : box30129_12_gram146_right.bind (run row30129Orientation.signs 41 0x64b842b8b28686b56085217465825082806286528052504142b8b28686b5608565828652405186b565825082806286b560856582806286528052504186b5648565824051504186b572a5b285a28565828652) = box30129_12_gram148_run32 :=
  run_from_eq row30129Orientation.signs 32 9 0x64b842b8b28686b56085217465825082806286528052504142b8b28686b5608565828652405186b565825082806286b560856582806286528052504186b5648565824051504186b572a5b285a28565828652 box30129_12_gram148_run0_eq (box30129_12_gram148_run32_eq)

private def box30129_12_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram148_run32 0 0 4 5 (182051854406503) false).map Grid.toRows)
private def box30129_12_gram148_left : Option (Grid 12) := box30129_12_gram148_leftRows.map Grid.ofRows
private theorem box30129_12_gram148_left_eq : splitChild? row30129Orientation.signs box30129_12_gram148_run32 0 0 4 5 (182051854406503) false = box30129_12_gram148_left := by decide +kernel

private def box30129_12_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram148_run32 0 0 4 5 (182051854406503) true).map Grid.toRows)
private def box30129_12_gram148_right : Option (Grid 12) := box30129_12_gram148_rightRows.map Grid.ofRows
private theorem box30129_12_gram148_right_eq : splitChild? row30129Orientation.signs box30129_12_gram148_run32 0 0 4 5 (182051854406503) true = box30129_12_gram148_right := by decide +kernel

private def box30129_12_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram148_left.bind (run row30129Orientation.signs 7 0x6541612021949154604242514051))).map Grid.toRows)
private def box30129_12_gram149_run0 : Option (Grid 12) := box30129_12_gram149_run0Rows.map Grid.ofRows
private theorem box30129_12_gram149_run0_eq : (box30129_12_gram148_left.bind (run row30129Orientation.signs 7 0x6541612021949154604242514051)) = box30129_12_gram149_run0 := by decide +kernel

private theorem box30129_12_gram149_run : box30129_12_gram148_left.bind (run row30129Orientation.signs 7 0x6541612021949154604242514051) = box30129_12_gram149_run0 :=
  box30129_12_gram149_run0_eq

def box30129_12_gram149 : Tree 12 := .close 7 0x6541612021949154604242514051
private theorem box30129_12_gram149_checked : box30129_12_gram149.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram148_left = true :=
  Tree.checkToFrom_close_eq box30129_12_gram149_run (by decide +kernel)

private def box30129_12_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram148_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_12_gram150_run0 : Option (Grid 12) := box30129_12_gram150_run0Rows.map Grid.ofRows
private theorem box30129_12_gram150_run0_eq : (box30129_12_gram148_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_12_gram150_run0 := by decide +kernel

private theorem box30129_12_gram150_run : box30129_12_gram148_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_12_gram150_run0 :=
  box30129_12_gram150_run0_eq

def box30129_12_gram150 : Tree 12 := .close 1 0x8054
private theorem box30129_12_gram150_checked : box30129_12_gram150.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram148_right = true :=
  Tree.checkToFrom_close_eq box30129_12_gram150_run (by decide +kernel)

def box30129_12_gram148 : Tree 12 := .split 41 0x64b842b8b28686b56085217465825082806286528052504142b8b28686b5608565828652405186b565825082806286b560856582806286528052504186b5648565824051504186b572a5b285a28565828652 4 5 (182051854406503) box30129_12_gram149 box30129_12_gram150
private theorem box30129_12_gram148_checked : box30129_12_gram148.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram146_right = true :=
  Tree.checkToFrom_split_eq box30129_12_gram148_run box30129_12_gram148_left_eq box30129_12_gram148_right_eq box30129_12_gram149_checked box30129_12_gram150_checked

def box30129_12_gram146 : Tree 12 := .split 0 0x0 5 8 (-56285321149305) box30129_12_gram147 box30129_12_gram148
private theorem box30129_12_gram146_checked : box30129_12_gram146.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram145_left = true :=
  Tree.checkToFrom_split_eq box30129_12_gram146_run box30129_12_gram146_left_eq box30129_12_gram146_right_eq box30129_12_gram147_checked box30129_12_gram148_checked

private theorem box30129_12_gram151_run : box30129_12_gram145_right.bind (run row30129Orientation.signs 0 0x0) = box30129_12_gram145_right :=
  run_from_zero row30129Orientation.signs 0 box30129_12_gram145_right

private def box30129_12_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram145_right 0 0 5 8 (-56285321149305) false).map Grid.toRows)
private def box30129_12_gram151_left : Option (Grid 12) := box30129_12_gram151_leftRows.map Grid.ofRows
private theorem box30129_12_gram151_left_eq : splitChild? row30129Orientation.signs box30129_12_gram145_right 0 0 5 8 (-56285321149305) false = box30129_12_gram151_left := by decide +kernel

private def box30129_12_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram145_right 0 0 5 8 (-56285321149305) true).map Grid.toRows)
private def box30129_12_gram151_right : Option (Grid 12) := box30129_12_gram151_rightRows.map Grid.ofRows
private theorem box30129_12_gram151_right_eq : splitChild? row30129Orientation.signs box30129_12_gram145_right 0 0 5 8 (-56285321149305) true = box30129_12_gram151_right := by decide +kernel

private def box30129_12_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram151_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_12_gram152_run0 : Option (Grid 12) := box30129_12_gram152_run0Rows.map Grid.ofRows
private theorem box30129_12_gram152_run0_eq : (box30129_12_gram151_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_12_gram152_run0 := by decide +kernel

private theorem box30129_12_gram152_run : box30129_12_gram151_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_12_gram152_run0 :=
  box30129_12_gram152_run0_eq

def box30129_12_gram152 : Tree 12 := .close 1 0x8054
private theorem box30129_12_gram152_checked : box30129_12_gram152.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram151_left = true :=
  Tree.checkToFrom_close_eq box30129_12_gram152_run (by decide +kernel)

private def box30129_12_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram151_right.bind (run row30129Orientation.signs 18 0x42b8b26521746582425186b52174658242b886b5b265658286b572a5b285a28565828652))).map Grid.toRows)
private def box30129_12_gram153_run0 : Option (Grid 12) := box30129_12_gram153_run0Rows.map Grid.ofRows
private theorem box30129_12_gram153_run0_eq : (box30129_12_gram151_right.bind (run row30129Orientation.signs 18 0x42b8b26521746582425186b52174658242b886b5b265658286b572a5b285a28565828652)) = box30129_12_gram153_run0 := by decide +kernel

private theorem box30129_12_gram153_run : box30129_12_gram151_right.bind (run row30129Orientation.signs 18 0x42b8b26521746582425186b52174658242b886b5b265658286b572a5b285a28565828652) = box30129_12_gram153_run0 :=
  box30129_12_gram153_run0_eq

private def box30129_12_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram153_run0 0 0 4 5 (182051854406503) false).map Grid.toRows)
private def box30129_12_gram153_left : Option (Grid 12) := box30129_12_gram153_leftRows.map Grid.ofRows
private theorem box30129_12_gram153_left_eq : splitChild? row30129Orientation.signs box30129_12_gram153_run0 0 0 4 5 (182051854406503) false = box30129_12_gram153_left := by decide +kernel

private def box30129_12_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram153_run0 0 0 4 5 (182051854406503) true).map Grid.toRows)
private def box30129_12_gram153_right : Option (Grid 12) := box30129_12_gram153_rightRows.map Grid.ofRows
private theorem box30129_12_gram153_right_eq : splitChild? row30129Orientation.signs box30129_12_gram153_run0 0 0 4 5 (182051854406503) true = box30129_12_gram153_right := by decide +kernel

private def box30129_12_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram153_left.bind (run row30129Orientation.signs 32 0xb65161206085b1658052504250b161b5b1856154b092b06260529081645142b8619886b5b28496826582806264528152615280526052984242519051504164b886b52185b194219491548152425140515041))).map Grid.toRows)
private def box30129_12_gram154_run0 : Option (Grid 12) := box30129_12_gram154_run0Rows.map Grid.ofRows
private theorem box30129_12_gram154_run0_eq : (box30129_12_gram153_left.bind (run row30129Orientation.signs 32 0xb65161206085b1658052504250b161b5b1856154b092b06260529081645142b8619886b5b28496826582806264528152615280526052984242519051504164b886b52185b194219491548152425140515041)) = box30129_12_gram154_run0 := by decide +kernel

private def box30129_12_gram154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram154_run0.bind (run row30129Orientation.signs 9 0xb65161206085b1658052504250b161b5b185))).map Grid.toRows)
private def box30129_12_gram154_run32 : Option (Grid 12) := box30129_12_gram154_run32Rows.map Grid.ofRows
private theorem box30129_12_gram154_run32_eq : (box30129_12_gram154_run0.bind (run row30129Orientation.signs 9 0xb65161206085b1658052504250b161b5b185)) = box30129_12_gram154_run32 := by decide +kernel

private theorem box30129_12_gram154_run : box30129_12_gram153_left.bind (run row30129Orientation.signs 41 0xb65161206085b1658052504250b161b5b1856154b092b06260529081645142b8619886b5b28496826582806264528152615280526052984242519051504164b886b52185b194219491548152425140515041) = box30129_12_gram154_run32 :=
  run_from_eq row30129Orientation.signs 32 9 0xb65161206085b1658052504250b161b5b1856154b092b06260529081645142b8619886b5b28496826582806264528152615280526052984242519051504164b886b52185b194219491548152425140515041 box30129_12_gram154_run0_eq (box30129_12_gram154_run32_eq)

def box30129_12_gram154 : Tree 12 := .close 41 0xb65161206085b1658052504250b161b5b1856154b092b06260529081645142b8619886b5b28496826582806264528152615280526052984242519051504164b886b52185b194219491548152425140515041
private theorem box30129_12_gram154_checked : box30129_12_gram154.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram153_left = true :=
  Tree.checkToFrom_close_eq box30129_12_gram154_run (by decide +kernel)

private def box30129_12_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram153_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_12_gram155_run0 : Option (Grid 12) := box30129_12_gram155_run0Rows.map Grid.ofRows
private theorem box30129_12_gram155_run0_eq : (box30129_12_gram153_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_12_gram155_run0 := by decide +kernel

private theorem box30129_12_gram155_run : box30129_12_gram153_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_12_gram155_run0 :=
  box30129_12_gram155_run0_eq

def box30129_12_gram155 : Tree 12 := .close 1 0x8054
private theorem box30129_12_gram155_checked : box30129_12_gram155.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram153_right = true :=
  Tree.checkToFrom_close_eq box30129_12_gram155_run (by decide +kernel)

def box30129_12_gram153 : Tree 12 := .split 18 0x42b8b26521746582425186b52174658242b886b5b265658286b572a5b285a28565828652 4 5 (182051854406503) box30129_12_gram154 box30129_12_gram155
private theorem box30129_12_gram153_checked : box30129_12_gram153.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram151_right = true :=
  Tree.checkToFrom_split_eq box30129_12_gram153_run box30129_12_gram153_left_eq box30129_12_gram153_right_eq box30129_12_gram154_checked box30129_12_gram155_checked

def box30129_12_gram151 : Tree 12 := .split 0 0x0 5 8 (-56285321149305) box30129_12_gram152 box30129_12_gram153
private theorem box30129_12_gram151_checked : box30129_12_gram151.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram145_right = true :=
  Tree.checkToFrom_split_eq box30129_12_gram151_run box30129_12_gram151_left_eq box30129_12_gram151_right_eq box30129_12_gram152_checked box30129_12_gram153_checked

def box30129_12_gram145 : Tree 12 := .split 8 0x2195b48575a481a471a498549154a451 2 8 (-103899361910065) box30129_12_gram146 box30129_12_gram151
private theorem box30129_12_gram145_checked : box30129_12_gram145.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram133_right = true :=
  Tree.checkToFrom_split_eq box30129_12_gram145_run box30129_12_gram145_left_eq box30129_12_gram145_right_eq box30129_12_gram146_checked box30129_12_gram151_checked

def box30129_12_gram133 : Tree 12 := .split 0 0x0 4 5 (160423391992112) box30129_12_gram134 box30129_12_gram145
private theorem box30129_12_gram133_checked : box30129_12_gram133.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram131_right = true :=
  Tree.checkToFrom_split_eq box30129_12_gram133_run box30129_12_gram133_left_eq box30129_12_gram133_right_eq box30129_12_gram134_checked box30129_12_gram145_checked

def box30129_12_gram131 : Tree 12 := .split 0 0x0 5 8 (-85982480814152) box30129_12_gram132 box30129_12_gram133
private theorem box30129_12_gram131_checked : box30129_12_gram131.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram105_right = true :=
  Tree.checkToFrom_split_eq box30129_12_gram131_run box30129_12_gram131_left_eq box30129_12_gram131_right_eq box30129_12_gram132_checked box30129_12_gram133_checked

def box30129_12_gram105 : Tree 12 := .split 2 0xb4855041 2 8 (-138796424582923) box30129_12_gram106 box30129_12_gram131
theorem box30129_12_gram105_checked : box30129_12_gram105.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box30129_12_gram105_run box30129_12_gram105_left_eq box30129_12_gram105_right_eq box30129_12_gram106_checked box30129_12_gram131_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
