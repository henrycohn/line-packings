module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box07.Bounds

/-! # Gram checks for row 19941 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_7_gram102_run : box19941_7_gram2_right.bind (run row19941Orientation.signs 0 0x0) = box19941_7_gram2_right :=
  run_from_zero row19941Orientation.signs 0 box19941_7_gram2_right

private def box19941_7_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram2_right 0 0 4 11 (158290810099673) false).map Grid.toRows)
private def box19941_7_gram102_left : Option (Grid 12) := box19941_7_gram102_leftRows.map Grid.ofRows
private theorem box19941_7_gram102_left_eq : splitChild? row19941Orientation.signs box19941_7_gram2_right 0 0 4 11 (158290810099673) false = box19941_7_gram102_left := by decide +kernel

private def box19941_7_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram2_right 0 0 4 11 (158290810099673) true).map Grid.toRows)
private def box19941_7_gram102_right : Option (Grid 12) := box19941_7_gram102_rightRows.map Grid.ofRows
private theorem box19941_7_gram102_right_eq : splitChild? row19941Orientation.signs box19941_7_gram2_right 0 0 4 11 (158290810099673) true = box19941_7_gram102_right := by decide +kernel

private theorem box19941_7_gram103_run : box19941_7_gram102_left.bind (run row19941Orientation.signs 0 0x0) = box19941_7_gram102_left :=
  run_from_zero row19941Orientation.signs 0 box19941_7_gram102_left

private def box19941_7_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram102_left 0 0 1 11 (64341176766531) false).map Grid.toRows)
private def box19941_7_gram103_left : Option (Grid 12) := box19941_7_gram103_leftRows.map Grid.ofRows
private theorem box19941_7_gram103_left_eq : splitChild? row19941Orientation.signs box19941_7_gram102_left 0 0 1 11 (64341176766531) false = box19941_7_gram103_left := by decide +kernel

private def box19941_7_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram102_left 0 0 1 11 (64341176766531) true).map Grid.toRows)
private def box19941_7_gram103_right : Option (Grid 12) := box19941_7_gram103_rightRows.map Grid.ofRows
private theorem box19941_7_gram103_right_eq : splitChild? row19941Orientation.signs box19941_7_gram102_left 0 0 1 11 (64341176766531) true = box19941_7_gram103_right := by decide +kernel

private def box19941_7_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram103_left.bind (run row19941Orientation.signs 3 0x74baa1b4b731))).map Grid.toRows)
private def box19941_7_gram104_run0 : Option (Grid 12) := box19941_7_gram104_run0Rows.map Grid.ofRows
private theorem box19941_7_gram104_run0_eq : (box19941_7_gram103_left.bind (run row19941Orientation.signs 3 0x74baa1b4b731)) = box19941_7_gram104_run0 := by decide +kernel

private theorem box19941_7_gram104_run : box19941_7_gram103_left.bind (run row19941Orientation.signs 3 0x74baa1b4b731) = box19941_7_gram104_run0 :=
  box19941_7_gram104_run0_eq

private def box19941_7_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram104_run0 0 0 3 11 (-158290810099674) false).map Grid.toRows)
private def box19941_7_gram104_left : Option (Grid 12) := box19941_7_gram104_leftRows.map Grid.ofRows
private theorem box19941_7_gram104_left_eq : splitChild? row19941Orientation.signs box19941_7_gram104_run0 0 0 3 11 (-158290810099674) false = box19941_7_gram104_left := by decide +kernel

private def box19941_7_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram104_run0 0 0 3 11 (-158290810099674) true).map Grid.toRows)
private def box19941_7_gram104_right : Option (Grid 12) := box19941_7_gram104_rightRows.map Grid.ofRows
private theorem box19941_7_gram104_right_eq : splitChild? row19941Orientation.signs box19941_7_gram104_run0 0 0 3 11 (-158290810099674) true = box19941_7_gram104_right := by decide +kernel

private def box19941_7_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram104_left.bind (run row19941Orientation.signs 2 0xb1a7b731))).map Grid.toRows)
private def box19941_7_gram105_run0 : Option (Grid 12) := box19941_7_gram105_run0Rows.map Grid.ofRows
private theorem box19941_7_gram105_run0_eq : (box19941_7_gram104_left.bind (run row19941Orientation.signs 2 0xb1a7b731)) = box19941_7_gram105_run0 := by decide +kernel

private theorem box19941_7_gram105_run : box19941_7_gram104_left.bind (run row19941Orientation.signs 2 0xb1a7b731) = box19941_7_gram105_run0 :=
  box19941_7_gram105_run0_eq

def box19941_7_gram105 : Tree 12 := .close 2 0xb1a7b731
private theorem box19941_7_gram105_checked : box19941_7_gram105.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram104_left = true :=
  Tree.checkToFrom_close_eq box19941_7_gram105_run (by decide +kernel)

private theorem box19941_7_gram106_run : box19941_7_gram104_right.bind (run row19941Orientation.signs 0 0x0) = box19941_7_gram104_right :=
  run_from_zero row19941Orientation.signs 0 box19941_7_gram104_right

private def box19941_7_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram104_right 0 0 1 11 (40853768433245) false).map Grid.toRows)
private def box19941_7_gram106_left : Option (Grid 12) := box19941_7_gram106_leftRows.map Grid.ofRows
private theorem box19941_7_gram106_left_eq : splitChild? row19941Orientation.signs box19941_7_gram104_right 0 0 1 11 (40853768433245) false = box19941_7_gram106_left := by decide +kernel

private def box19941_7_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram104_right 0 0 1 11 (40853768433245) true).map Grid.toRows)
private def box19941_7_gram106_right : Option (Grid 12) := box19941_7_gram106_rightRows.map Grid.ofRows
private theorem box19941_7_gram106_right_eq : splitChild? row19941Orientation.signs box19941_7_gram104_right 0 0 1 11 (40853768433245) true = box19941_7_gram106_right := by decide +kernel

private def box19941_7_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram106_left.bind (run row19941Orientation.signs 23 0xb4a774b5b7a4b74343b774b5b7a474b5b475b7a474b5b47575b4b7a175ba74ba74b5a1b4a5b175b154b1b7a1b731))).map Grid.toRows)
private def box19941_7_gram107_run0 : Option (Grid 12) := box19941_7_gram107_run0Rows.map Grid.ofRows
private theorem box19941_7_gram107_run0_eq : (box19941_7_gram106_left.bind (run row19941Orientation.signs 23 0xb4a774b5b7a4b74343b774b5b7a474b5b475b7a474b5b47575b4b7a175ba74ba74b5a1b4a5b175b154b1b7a1b731)) = box19941_7_gram107_run0 := by decide +kernel

private theorem box19941_7_gram107_run : box19941_7_gram106_left.bind (run row19941Orientation.signs 23 0xb4a774b5b7a4b74343b774b5b7a474b5b475b7a474b5b47575b4b7a175ba74ba74b5a1b4a5b175b154b1b7a1b731) = box19941_7_gram107_run0 :=
  box19941_7_gram107_run0_eq

def box19941_7_gram107 : Tree 12 := .close 23 0xb4a774b5b7a4b74343b774b5b7a474b5b475b7a474b5b47575b4b7a175ba74ba74b5a1b4a5b175b154b1b7a1b731
private theorem box19941_7_gram107_checked : box19941_7_gram107.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram106_left = true :=
  Tree.checkToFrom_close_eq box19941_7_gram107_run (by decide +kernel)

private def box19941_7_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram106_right.bind (run row19941Orientation.signs 8 0xb471b74174ba71baa1b4b7a474b1b731))).map Grid.toRows)
private def box19941_7_gram108_run0 : Option (Grid 12) := box19941_7_gram108_run0Rows.map Grid.ofRows
private theorem box19941_7_gram108_run0_eq : (box19941_7_gram106_right.bind (run row19941Orientation.signs 8 0xb471b74174ba71baa1b4b7a474b1b731)) = box19941_7_gram108_run0 := by decide +kernel

private theorem box19941_7_gram108_run : box19941_7_gram106_right.bind (run row19941Orientation.signs 8 0xb471b74174ba71baa1b4b7a474b1b731) = box19941_7_gram108_run0 :=
  box19941_7_gram108_run0_eq

def box19941_7_gram108 : Tree 12 := .close 8 0xb471b74174ba71baa1b4b7a474b1b731
private theorem box19941_7_gram108_checked : box19941_7_gram108.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram106_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram108_run (by decide +kernel)

def box19941_7_gram106 : Tree 12 := .split 0 0x0 1 11 (40853768433245) box19941_7_gram107 box19941_7_gram108
private theorem box19941_7_gram106_checked : box19941_7_gram106.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram104_right = true :=
  Tree.checkToFrom_split_eq box19941_7_gram106_run box19941_7_gram106_left_eq box19941_7_gram106_right_eq box19941_7_gram107_checked box19941_7_gram108_checked

def box19941_7_gram104 : Tree 12 := .split 3 0x74baa1b4b731 3 11 (-158290810099674) box19941_7_gram105 box19941_7_gram106
private theorem box19941_7_gram104_checked : box19941_7_gram104.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram103_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram104_run box19941_7_gram104_left_eq box19941_7_gram104_right_eq box19941_7_gram105_checked box19941_7_gram106_checked

private def box19941_7_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram103_right.bind (run row19941Orientation.signs 11 0x74b1b47174ba71baa1b7b1a7b74174ba71baa1b4b731))).map Grid.toRows)
private def box19941_7_gram109_run0 : Option (Grid 12) := box19941_7_gram109_run0Rows.map Grid.ofRows
private theorem box19941_7_gram109_run0_eq : (box19941_7_gram103_right.bind (run row19941Orientation.signs 11 0x74b1b47174ba71baa1b7b1a7b74174ba71baa1b4b731)) = box19941_7_gram109_run0 := by decide +kernel

private theorem box19941_7_gram109_run : box19941_7_gram103_right.bind (run row19941Orientation.signs 11 0x74b1b47174ba71baa1b7b1a7b74174ba71baa1b4b731) = box19941_7_gram109_run0 :=
  box19941_7_gram109_run0_eq

def box19941_7_gram109 : Tree 12 := .close 11 0x74b1b47174ba71baa1b7b1a7b74174ba71baa1b4b731
private theorem box19941_7_gram109_checked : box19941_7_gram109.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram103_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram109_run (by decide +kernel)

def box19941_7_gram103 : Tree 12 := .split 0 0x0 1 11 (64341176766531) box19941_7_gram104 box19941_7_gram109
private theorem box19941_7_gram103_checked : box19941_7_gram103.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram102_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram103_run box19941_7_gram103_left_eq box19941_7_gram103_right_eq box19941_7_gram104_checked box19941_7_gram109_checked

private def box19941_7_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram102_right.bind (run row19941Orientation.signs 3 0x84b9b9a4b1a4))).map Grid.toRows)
private def box19941_7_gram110_run0 : Option (Grid 12) := box19941_7_gram110_run0Rows.map Grid.ofRows
private theorem box19941_7_gram110_run0_eq : (box19941_7_gram102_right.bind (run row19941Orientation.signs 3 0x84b9b9a4b1a4)) = box19941_7_gram110_run0 := by decide +kernel

private theorem box19941_7_gram110_run : box19941_7_gram102_right.bind (run row19941Orientation.signs 3 0x84b9b9a4b1a4) = box19941_7_gram110_run0 :=
  box19941_7_gram110_run0_eq

private def box19941_7_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram110_run0 0 0 3 11 (-158290810099674) false).map Grid.toRows)
private def box19941_7_gram110_left : Option (Grid 12) := box19941_7_gram110_leftRows.map Grid.ofRows
private theorem box19941_7_gram110_left_eq : splitChild? row19941Orientation.signs box19941_7_gram110_run0 0 0 3 11 (-158290810099674) false = box19941_7_gram110_left := by decide +kernel

private def box19941_7_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram110_run0 0 0 3 11 (-158290810099674) true).map Grid.toRows)
private def box19941_7_gram110_right : Option (Grid 12) := box19941_7_gram110_rightRows.map Grid.ofRows
private theorem box19941_7_gram110_right_eq : splitChild? row19941Orientation.signs box19941_7_gram110_run0 0 0 3 11 (-158290810099674) true = box19941_7_gram110_right := by decide +kernel

private def box19941_7_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram110_left.bind (run row19941Orientation.signs 6 0xb4a7b7a4b783874074bab731))).map Grid.toRows)
private def box19941_7_gram111_run0 : Option (Grid 12) := box19941_7_gram111_run0Rows.map Grid.ofRows
private theorem box19941_7_gram111_run0_eq : (box19941_7_gram110_left.bind (run row19941Orientation.signs 6 0xb4a7b7a4b783874074bab731)) = box19941_7_gram111_run0 := by decide +kernel

private theorem box19941_7_gram111_run : box19941_7_gram110_left.bind (run row19941Orientation.signs 6 0xb4a7b7a4b783874074bab731) = box19941_7_gram111_run0 :=
  box19941_7_gram111_run0_eq

def box19941_7_gram111 : Tree 12 := .close 6 0xb4a7b7a4b783874074bab731
private theorem box19941_7_gram111_checked : box19941_7_gram111.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram110_left = true :=
  Tree.checkToFrom_close_eq box19941_7_gram111_run (by decide +kernel)

private theorem box19941_7_gram112_run : box19941_7_gram110_right.bind (run row19941Orientation.signs 0 0x0) = box19941_7_gram110_right :=
  run_from_zero row19941Orientation.signs 0 box19941_7_gram110_right

private def box19941_7_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram110_right 0 0 1 11 (68171102893328) false).map Grid.toRows)
private def box19941_7_gram112_left : Option (Grid 12) := box19941_7_gram112_leftRows.map Grid.ofRows
private theorem box19941_7_gram112_left_eq : splitChild? row19941Orientation.signs box19941_7_gram110_right 0 0 1 11 (68171102893328) false = box19941_7_gram112_left := by decide +kernel

private def box19941_7_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram110_right 0 0 1 11 (68171102893328) true).map Grid.toRows)
private def box19941_7_gram112_right : Option (Grid 12) := box19941_7_gram112_rightRows.map Grid.ofRows
private theorem box19941_7_gram112_right_eq : splitChild? row19941Orientation.signs box19941_7_gram110_right 0 0 1 11 (68171102893328) true = box19941_7_gram112_right := by decide +kernel

private def box19941_7_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram112_left.bind (run row19941Orientation.signs 2 0x54b1b731))).map Grid.toRows)
private def box19941_7_gram113_run0 : Option (Grid 12) := box19941_7_gram113_run0Rows.map Grid.ofRows
private theorem box19941_7_gram113_run0_eq : (box19941_7_gram112_left.bind (run row19941Orientation.signs 2 0x54b1b731)) = box19941_7_gram113_run0 := by decide +kernel

private theorem box19941_7_gram113_run : box19941_7_gram112_left.bind (run row19941Orientation.signs 2 0x54b1b731) = box19941_7_gram113_run0 :=
  box19941_7_gram113_run0_eq

private def box19941_7_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram113_run0 0 0 4 11 (181778218432959) false).map Grid.toRows)
private def box19941_7_gram113_left : Option (Grid 12) := box19941_7_gram113_leftRows.map Grid.ofRows
private theorem box19941_7_gram113_left_eq : splitChild? row19941Orientation.signs box19941_7_gram113_run0 0 0 4 11 (181778218432959) false = box19941_7_gram113_left := by decide +kernel

private def box19941_7_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram113_run0 0 0 4 11 (181778218432959) true).map Grid.toRows)
private def box19941_7_gram113_right : Option (Grid 12) := box19941_7_gram113_rightRows.map Grid.ofRows
private theorem box19941_7_gram113_right_eq : splitChild? row19941Orientation.signs box19941_7_gram113_run0 0 0 4 11 (181778218432959) true = box19941_7_gram113_right := by decide +kernel

private def box19941_7_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram113_left.bind (run row19941Orientation.signs 8 0x75b4753274b172b1b7a1754174baa1b4))).map Grid.toRows)
private def box19941_7_gram114_run0 : Option (Grid 12) := box19941_7_gram114_run0Rows.map Grid.ofRows
private theorem box19941_7_gram114_run0_eq : (box19941_7_gram113_left.bind (run row19941Orientation.signs 8 0x75b4753274b172b1b7a1754174baa1b4)) = box19941_7_gram114_run0 := by decide +kernel

private theorem box19941_7_gram114_run : box19941_7_gram113_left.bind (run row19941Orientation.signs 8 0x75b4753274b172b1b7a1754174baa1b4) = box19941_7_gram114_run0 :=
  box19941_7_gram114_run0_eq

def box19941_7_gram114 : Tree 12 := .close 8 0x75b4753274b172b1b7a1754174baa1b4
private theorem box19941_7_gram114_checked : box19941_7_gram114.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram113_left = true :=
  Tree.checkToFrom_close_eq box19941_7_gram114_run (by decide +kernel)

private def box19941_7_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram113_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_7_gram115_run0 : Option (Grid 12) := box19941_7_gram115_run0Rows.map Grid.ofRows
private theorem box19941_7_gram115_run0_eq : (box19941_7_gram113_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_7_gram115_run0 := by decide +kernel

private theorem box19941_7_gram115_run : box19941_7_gram113_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_7_gram115_run0 :=
  box19941_7_gram115_run0_eq

def box19941_7_gram115 : Tree 12 := .close 1 0xb084
private theorem box19941_7_gram115_checked : box19941_7_gram115.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram113_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram115_run (by decide +kernel)

def box19941_7_gram113 : Tree 12 := .split 2 0x54b1b731 4 11 (181778218432959) box19941_7_gram114 box19941_7_gram115
private theorem box19941_7_gram113_checked : box19941_7_gram113.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram112_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram113_run box19941_7_gram113_left_eq box19941_7_gram113_right_eq box19941_7_gram114_checked box19941_7_gram115_checked

private def box19941_7_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram112_right.bind (run row19941Orientation.signs 11 0xa1b7b1a7a1b4b7a4b7a1b74174ba71bab1a7a1b4b731))).map Grid.toRows)
private def box19941_7_gram116_run0 : Option (Grid 12) := box19941_7_gram116_run0Rows.map Grid.ofRows
private theorem box19941_7_gram116_run0_eq : (box19941_7_gram112_right.bind (run row19941Orientation.signs 11 0xa1b7b1a7a1b4b7a4b7a1b74174ba71bab1a7a1b4b731)) = box19941_7_gram116_run0 := by decide +kernel

private theorem box19941_7_gram116_run : box19941_7_gram112_right.bind (run row19941Orientation.signs 11 0xa1b7b1a7a1b4b7a4b7a1b74174ba71bab1a7a1b4b731) = box19941_7_gram116_run0 :=
  box19941_7_gram116_run0_eq

def box19941_7_gram116 : Tree 12 := .close 11 0xa1b7b1a7a1b4b7a4b7a1b74174ba71bab1a7a1b4b731
private theorem box19941_7_gram116_checked : box19941_7_gram116.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram112_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram116_run (by decide +kernel)

def box19941_7_gram112 : Tree 12 := .split 0 0x0 1 11 (68171102893328) box19941_7_gram113 box19941_7_gram116
private theorem box19941_7_gram112_checked : box19941_7_gram112.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram110_right = true :=
  Tree.checkToFrom_split_eq box19941_7_gram112_run box19941_7_gram112_left_eq box19941_7_gram112_right_eq box19941_7_gram113_checked box19941_7_gram116_checked

def box19941_7_gram110 : Tree 12 := .split 3 0x84b9b9a4b1a4 3 11 (-158290810099674) box19941_7_gram111 box19941_7_gram112
private theorem box19941_7_gram110_checked : box19941_7_gram110.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram102_right = true :=
  Tree.checkToFrom_split_eq box19941_7_gram110_run box19941_7_gram110_left_eq box19941_7_gram110_right_eq box19941_7_gram111_checked box19941_7_gram112_checked

def box19941_7_gram102 : Tree 12 := .split 0 0x0 4 11 (158290810099673) box19941_7_gram103 box19941_7_gram110
theorem box19941_7_gram102_checked : box19941_7_gram102.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box19941_7_gram102_run box19941_7_gram102_left_eq box19941_7_gram102_right_eq box19941_7_gram103_checked box19941_7_gram110_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
