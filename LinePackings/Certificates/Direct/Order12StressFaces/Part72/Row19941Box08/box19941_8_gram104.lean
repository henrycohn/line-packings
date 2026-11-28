module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box08.Bounds

/-! # Gram checks for row 19941 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_8_gram104_run : box19941_8_gram2_right.bind (run row19941Orientation.signs 0 0x0) = box19941_8_gram2_right :=
  run_from_zero row19941Orientation.signs 0 box19941_8_gram2_right

private def box19941_8_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram2_right 0 0 4 11 (158563993521760) false).map Grid.toRows)
private def box19941_8_gram104_left : Option (Grid 12) := box19941_8_gram104_leftRows.map Grid.ofRows
private theorem box19941_8_gram104_left_eq : splitChild? row19941Orientation.signs box19941_8_gram2_right 0 0 4 11 (158563993521760) false = box19941_8_gram104_left := by decide +kernel

private def box19941_8_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram2_right 0 0 4 11 (158563993521760) true).map Grid.toRows)
private def box19941_8_gram104_right : Option (Grid 12) := box19941_8_gram104_rightRows.map Grid.ofRows
private theorem box19941_8_gram104_right_eq : splitChild? row19941Orientation.signs box19941_8_gram2_right 0 0 4 11 (158563993521760) true = box19941_8_gram104_right := by decide +kernel

private theorem box19941_8_gram105_run : box19941_8_gram104_left.bind (run row19941Orientation.signs 0 0x0) = box19941_8_gram104_left :=
  run_from_zero row19941Orientation.signs 0 box19941_8_gram104_left

private def box19941_8_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram104_left 0 0 1 11 (64791291125860) false).map Grid.toRows)
private def box19941_8_gram105_left : Option (Grid 12) := box19941_8_gram105_leftRows.map Grid.ofRows
private theorem box19941_8_gram105_left_eq : splitChild? row19941Orientation.signs box19941_8_gram104_left 0 0 1 11 (64791291125860) false = box19941_8_gram105_left := by decide +kernel

private def box19941_8_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram104_left 0 0 1 11 (64791291125860) true).map Grid.toRows)
private def box19941_8_gram105_right : Option (Grid 12) := box19941_8_gram105_rightRows.map Grid.ofRows
private theorem box19941_8_gram105_right_eq : splitChild? row19941Orientation.signs box19941_8_gram104_left 0 0 1 11 (64791291125860) true = box19941_8_gram105_right := by decide +kernel

private def box19941_8_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram105_left.bind (run row19941Orientation.signs 3 0x74baa1b4b731))).map Grid.toRows)
private def box19941_8_gram106_run0 : Option (Grid 12) := box19941_8_gram106_run0Rows.map Grid.ofRows
private theorem box19941_8_gram106_run0_eq : (box19941_8_gram105_left.bind (run row19941Orientation.signs 3 0x74baa1b4b731)) = box19941_8_gram106_run0 := by decide +kernel

private theorem box19941_8_gram106_run : box19941_8_gram105_left.bind (run row19941Orientation.signs 3 0x74baa1b4b731) = box19941_8_gram106_run0 :=
  box19941_8_gram106_run0_eq

private def box19941_8_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram106_run0 0 0 3 11 (-158563993521761) false).map Grid.toRows)
private def box19941_8_gram106_left : Option (Grid 12) := box19941_8_gram106_leftRows.map Grid.ofRows
private theorem box19941_8_gram106_left_eq : splitChild? row19941Orientation.signs box19941_8_gram106_run0 0 0 3 11 (-158563993521761) false = box19941_8_gram106_left := by decide +kernel

private def box19941_8_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram106_run0 0 0 3 11 (-158563993521761) true).map Grid.toRows)
private def box19941_8_gram106_right : Option (Grid 12) := box19941_8_gram106_rightRows.map Grid.ofRows
private theorem box19941_8_gram106_right_eq : splitChild? row19941Orientation.signs box19941_8_gram106_run0 0 0 3 11 (-158563993521761) true = box19941_8_gram106_right := by decide +kernel

private def box19941_8_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram106_left.bind (run row19941Orientation.signs 2 0xb1a7b731))).map Grid.toRows)
private def box19941_8_gram107_run0 : Option (Grid 12) := box19941_8_gram107_run0Rows.map Grid.ofRows
private theorem box19941_8_gram107_run0_eq : (box19941_8_gram106_left.bind (run row19941Orientation.signs 2 0xb1a7b731)) = box19941_8_gram107_run0 := by decide +kernel

private theorem box19941_8_gram107_run : box19941_8_gram106_left.bind (run row19941Orientation.signs 2 0xb1a7b731) = box19941_8_gram107_run0 :=
  box19941_8_gram107_run0_eq

def box19941_8_gram107 : Tree 12 := .close 2 0xb1a7b731
private theorem box19941_8_gram107_checked : box19941_8_gram107.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram106_left = true :=
  Tree.checkToFrom_close_eq box19941_8_gram107_run (by decide +kernel)

private theorem box19941_8_gram108_run : box19941_8_gram106_right.bind (run row19941Orientation.signs 0 0x0) = box19941_8_gram106_right :=
  run_from_zero row19941Orientation.signs 0 box19941_8_gram106_right

private def box19941_8_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram106_right 0 0 1 11 (41348115526885) false).map Grid.toRows)
private def box19941_8_gram108_left : Option (Grid 12) := box19941_8_gram108_leftRows.map Grid.ofRows
private theorem box19941_8_gram108_left_eq : splitChild? row19941Orientation.signs box19941_8_gram106_right 0 0 1 11 (41348115526885) false = box19941_8_gram108_left := by decide +kernel

private def box19941_8_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram106_right 0 0 1 11 (41348115526885) true).map Grid.toRows)
private def box19941_8_gram108_right : Option (Grid 12) := box19941_8_gram108_rightRows.map Grid.ofRows
private theorem box19941_8_gram108_right_eq : splitChild? row19941Orientation.signs box19941_8_gram106_right 0 0 1 11 (41348115526885) true = box19941_8_gram108_right := by decide +kernel

private def box19941_8_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram108_left.bind (run row19941Orientation.signs 24 0xb4a774b5b7a4b74343b774b5b7a474b5b475b7a474b5b47575b4b7a175ba74ba74b5a1b4a5b175b174b154b1b7a1b731))).map Grid.toRows)
private def box19941_8_gram109_run0 : Option (Grid 12) := box19941_8_gram109_run0Rows.map Grid.ofRows
private theorem box19941_8_gram109_run0_eq : (box19941_8_gram108_left.bind (run row19941Orientation.signs 24 0xb4a774b5b7a4b74343b774b5b7a474b5b475b7a474b5b47575b4b7a175ba74ba74b5a1b4a5b175b174b154b1b7a1b731)) = box19941_8_gram109_run0 := by decide +kernel

private theorem box19941_8_gram109_run : box19941_8_gram108_left.bind (run row19941Orientation.signs 24 0xb4a774b5b7a4b74343b774b5b7a474b5b475b7a474b5b47575b4b7a175ba74ba74b5a1b4a5b175b174b154b1b7a1b731) = box19941_8_gram109_run0 :=
  box19941_8_gram109_run0_eq

def box19941_8_gram109 : Tree 12 := .close 24 0xb4a774b5b7a4b74343b774b5b7a474b5b475b7a474b5b47575b4b7a175ba74ba74b5a1b4a5b175b174b154b1b7a1b731
private theorem box19941_8_gram109_checked : box19941_8_gram109.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram108_left = true :=
  Tree.checkToFrom_close_eq box19941_8_gram109_run (by decide +kernel)

private def box19941_8_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram108_right.bind (run row19941Orientation.signs 8 0xb471b74174ba71baa1b4b7a474b1b731))).map Grid.toRows)
private def box19941_8_gram110_run0 : Option (Grid 12) := box19941_8_gram110_run0Rows.map Grid.ofRows
private theorem box19941_8_gram110_run0_eq : (box19941_8_gram108_right.bind (run row19941Orientation.signs 8 0xb471b74174ba71baa1b4b7a474b1b731)) = box19941_8_gram110_run0 := by decide +kernel

private theorem box19941_8_gram110_run : box19941_8_gram108_right.bind (run row19941Orientation.signs 8 0xb471b74174ba71baa1b4b7a474b1b731) = box19941_8_gram110_run0 :=
  box19941_8_gram110_run0_eq

def box19941_8_gram110 : Tree 12 := .close 8 0xb471b74174ba71baa1b4b7a474b1b731
private theorem box19941_8_gram110_checked : box19941_8_gram110.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram108_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram110_run (by decide +kernel)

def box19941_8_gram108 : Tree 12 := .split 0 0x0 1 11 (41348115526885) box19941_8_gram109 box19941_8_gram110
private theorem box19941_8_gram108_checked : box19941_8_gram108.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram106_right = true :=
  Tree.checkToFrom_split_eq box19941_8_gram108_run box19941_8_gram108_left_eq box19941_8_gram108_right_eq box19941_8_gram109_checked box19941_8_gram110_checked

def box19941_8_gram106 : Tree 12 := .split 3 0x74baa1b4b731 3 11 (-158563993521761) box19941_8_gram107 box19941_8_gram108
private theorem box19941_8_gram106_checked : box19941_8_gram106.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram105_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram106_run box19941_8_gram106_left_eq box19941_8_gram106_right_eq box19941_8_gram107_checked box19941_8_gram108_checked

private def box19941_8_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram105_right.bind (run row19941Orientation.signs 11 0xb17474b1b471b74174ba71bab174b74174baa1b4b731))).map Grid.toRows)
private def box19941_8_gram111_run0 : Option (Grid 12) := box19941_8_gram111_run0Rows.map Grid.ofRows
private theorem box19941_8_gram111_run0_eq : (box19941_8_gram105_right.bind (run row19941Orientation.signs 11 0xb17474b1b471b74174ba71bab174b74174baa1b4b731)) = box19941_8_gram111_run0 := by decide +kernel

private theorem box19941_8_gram111_run : box19941_8_gram105_right.bind (run row19941Orientation.signs 11 0xb17474b1b471b74174ba71bab174b74174baa1b4b731) = box19941_8_gram111_run0 :=
  box19941_8_gram111_run0_eq

def box19941_8_gram111 : Tree 12 := .close 11 0xb17474b1b471b74174ba71bab174b74174baa1b4b731
private theorem box19941_8_gram111_checked : box19941_8_gram111.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram105_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram111_run (by decide +kernel)

def box19941_8_gram105 : Tree 12 := .split 0 0x0 1 11 (64791291125860) box19941_8_gram106 box19941_8_gram111
private theorem box19941_8_gram105_checked : box19941_8_gram105.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram104_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram105_run box19941_8_gram105_left_eq box19941_8_gram105_right_eq box19941_8_gram106_checked box19941_8_gram111_checked

private def box19941_8_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram104_right.bind (run row19941Orientation.signs 2 0x84bab1a4))).map Grid.toRows)
private def box19941_8_gram112_run0 : Option (Grid 12) := box19941_8_gram112_run0Rows.map Grid.ofRows
private theorem box19941_8_gram112_run0_eq : (box19941_8_gram104_right.bind (run row19941Orientation.signs 2 0x84bab1a4)) = box19941_8_gram112_run0 := by decide +kernel

private theorem box19941_8_gram112_run : box19941_8_gram104_right.bind (run row19941Orientation.signs 2 0x84bab1a4) = box19941_8_gram112_run0 :=
  box19941_8_gram112_run0_eq

private def box19941_8_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram112_run0 0 0 3 11 (-158563993521761) false).map Grid.toRows)
private def box19941_8_gram112_left : Option (Grid 12) := box19941_8_gram112_leftRows.map Grid.ofRows
private theorem box19941_8_gram112_left_eq : splitChild? row19941Orientation.signs box19941_8_gram112_run0 0 0 3 11 (-158563993521761) false = box19941_8_gram112_left := by decide +kernel

private def box19941_8_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram112_run0 0 0 3 11 (-158563993521761) true).map Grid.toRows)
private def box19941_8_gram112_right : Option (Grid 12) := box19941_8_gram112_rightRows.map Grid.ofRows
private theorem box19941_8_gram112_right_eq : splitChild? row19941Orientation.signs box19941_8_gram112_run0 0 0 3 11 (-158563993521761) true = box19941_8_gram112_right := by decide +kernel

private def box19941_8_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram112_left.bind (run row19941Orientation.signs 6 0xb4a7b7a4b783874074bab731))).map Grid.toRows)
private def box19941_8_gram113_run0 : Option (Grid 12) := box19941_8_gram113_run0Rows.map Grid.ofRows
private theorem box19941_8_gram113_run0_eq : (box19941_8_gram112_left.bind (run row19941Orientation.signs 6 0xb4a7b7a4b783874074bab731)) = box19941_8_gram113_run0 := by decide +kernel

private theorem box19941_8_gram113_run : box19941_8_gram112_left.bind (run row19941Orientation.signs 6 0xb4a7b7a4b783874074bab731) = box19941_8_gram113_run0 :=
  box19941_8_gram113_run0_eq

def box19941_8_gram113 : Tree 12 := .close 6 0xb4a7b7a4b783874074bab731
private theorem box19941_8_gram113_checked : box19941_8_gram113.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram112_left = true :=
  Tree.checkToFrom_close_eq box19941_8_gram113_run (by decide +kernel)

private theorem box19941_8_gram114_run : box19941_8_gram112_right.bind (run row19941Orientation.signs 0 0x0) = box19941_8_gram112_right :=
  run_from_zero row19941Orientation.signs 0 box19941_8_gram112_right

private def box19941_8_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram112_right 0 0 1 11 (68562365899452) false).map Grid.toRows)
private def box19941_8_gram114_left : Option (Grid 12) := box19941_8_gram114_leftRows.map Grid.ofRows
private theorem box19941_8_gram114_left_eq : splitChild? row19941Orientation.signs box19941_8_gram112_right 0 0 1 11 (68562365899452) false = box19941_8_gram114_left := by decide +kernel

private def box19941_8_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram112_right 0 0 1 11 (68562365899452) true).map Grid.toRows)
private def box19941_8_gram114_right : Option (Grid 12) := box19941_8_gram114_rightRows.map Grid.ofRows
private theorem box19941_8_gram114_right_eq : splitChild? row19941Orientation.signs box19941_8_gram112_right 0 0 1 11 (68562365899452) true = box19941_8_gram114_right := by decide +kernel

private def box19941_8_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram114_left.bind (run row19941Orientation.signs 2 0x54b1b731))).map Grid.toRows)
private def box19941_8_gram115_run0 : Option (Grid 12) := box19941_8_gram115_run0Rows.map Grid.ofRows
private theorem box19941_8_gram115_run0_eq : (box19941_8_gram114_left.bind (run row19941Orientation.signs 2 0x54b1b731)) = box19941_8_gram115_run0 := by decide +kernel

private theorem box19941_8_gram115_run : box19941_8_gram114_left.bind (run row19941Orientation.signs 2 0x54b1b731) = box19941_8_gram115_run0 :=
  box19941_8_gram115_run0_eq

private def box19941_8_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram115_run0 0 0 4 11 (182007169120735) false).map Grid.toRows)
private def box19941_8_gram115_left : Option (Grid 12) := box19941_8_gram115_leftRows.map Grid.ofRows
private theorem box19941_8_gram115_left_eq : splitChild? row19941Orientation.signs box19941_8_gram115_run0 0 0 4 11 (182007169120735) false = box19941_8_gram115_left := by decide +kernel

private def box19941_8_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram115_run0 0 0 4 11 (182007169120735) true).map Grid.toRows)
private def box19941_8_gram115_right : Option (Grid 12) := box19941_8_gram115_rightRows.map Grid.ofRows
private theorem box19941_8_gram115_right_eq : splitChild? row19941Orientation.signs box19941_8_gram115_run0 0 0 4 11 (182007169120735) true = box19941_8_gram115_right := by decide +kernel

private def box19941_8_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram115_left.bind (run row19941Orientation.signs 8 0x75b4753274b172b1b7a1754174baa1b4))).map Grid.toRows)
private def box19941_8_gram116_run0 : Option (Grid 12) := box19941_8_gram116_run0Rows.map Grid.ofRows
private theorem box19941_8_gram116_run0_eq : (box19941_8_gram115_left.bind (run row19941Orientation.signs 8 0x75b4753274b172b1b7a1754174baa1b4)) = box19941_8_gram116_run0 := by decide +kernel

private theorem box19941_8_gram116_run : box19941_8_gram115_left.bind (run row19941Orientation.signs 8 0x75b4753274b172b1b7a1754174baa1b4) = box19941_8_gram116_run0 :=
  box19941_8_gram116_run0_eq

def box19941_8_gram116 : Tree 12 := .close 8 0x75b4753274b172b1b7a1754174baa1b4
private theorem box19941_8_gram116_checked : box19941_8_gram116.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram115_left = true :=
  Tree.checkToFrom_close_eq box19941_8_gram116_run (by decide +kernel)

private def box19941_8_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram115_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_8_gram117_run0 : Option (Grid 12) := box19941_8_gram117_run0Rows.map Grid.ofRows
private theorem box19941_8_gram117_run0_eq : (box19941_8_gram115_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_8_gram117_run0 := by decide +kernel

private theorem box19941_8_gram117_run : box19941_8_gram115_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_8_gram117_run0 :=
  box19941_8_gram117_run0_eq

def box19941_8_gram117 : Tree 12 := .close 1 0xb084
private theorem box19941_8_gram117_checked : box19941_8_gram117.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram115_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram117_run (by decide +kernel)

def box19941_8_gram115 : Tree 12 := .split 2 0x54b1b731 4 11 (182007169120735) box19941_8_gram116 box19941_8_gram117
private theorem box19941_8_gram115_checked : box19941_8_gram115.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram114_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram115_run box19941_8_gram115_left_eq box19941_8_gram115_right_eq box19941_8_gram116_checked box19941_8_gram117_checked

private def box19941_8_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram114_right.bind (run row19941Orientation.signs 8 0x41baa1b7b7a4b7a1b74174baa1b4b731))).map Grid.toRows)
private def box19941_8_gram118_run0 : Option (Grid 12) := box19941_8_gram118_run0Rows.map Grid.ofRows
private theorem box19941_8_gram118_run0_eq : (box19941_8_gram114_right.bind (run row19941Orientation.signs 8 0x41baa1b7b7a4b7a1b74174baa1b4b731)) = box19941_8_gram118_run0 := by decide +kernel

private theorem box19941_8_gram118_run : box19941_8_gram114_right.bind (run row19941Orientation.signs 8 0x41baa1b7b7a4b7a1b74174baa1b4b731) = box19941_8_gram118_run0 :=
  box19941_8_gram118_run0_eq

def box19941_8_gram118 : Tree 12 := .close 8 0x41baa1b7b7a4b7a1b74174baa1b4b731
private theorem box19941_8_gram118_checked : box19941_8_gram118.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram114_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram118_run (by decide +kernel)

def box19941_8_gram114 : Tree 12 := .split 0 0x0 1 11 (68562365899452) box19941_8_gram115 box19941_8_gram118
private theorem box19941_8_gram114_checked : box19941_8_gram114.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram112_right = true :=
  Tree.checkToFrom_split_eq box19941_8_gram114_run box19941_8_gram114_left_eq box19941_8_gram114_right_eq box19941_8_gram115_checked box19941_8_gram118_checked

def box19941_8_gram112 : Tree 12 := .split 2 0x84bab1a4 3 11 (-158563993521761) box19941_8_gram113 box19941_8_gram114
private theorem box19941_8_gram112_checked : box19941_8_gram112.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram104_right = true :=
  Tree.checkToFrom_split_eq box19941_8_gram112_run box19941_8_gram112_left_eq box19941_8_gram112_right_eq box19941_8_gram113_checked box19941_8_gram114_checked

def box19941_8_gram104 : Tree 12 := .split 0 0x0 4 11 (158563993521760) box19941_8_gram105 box19941_8_gram112
theorem box19941_8_gram104_checked : box19941_8_gram104.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box19941_8_gram104_run box19941_8_gram104_left_eq box19941_8_gram104_right_eq box19941_8_gram105_checked box19941_8_gram112_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
