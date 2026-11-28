module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box04.Bounds

/-! # Gram checks for row 19941 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_4_gram94_run : box19941_4_gram2_right.bind (run row19941Orientation.signs 0 0x0) = box19941_4_gram2_right :=
  run_from_zero row19941Orientation.signs 0 box19941_4_gram2_right

private def box19941_4_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram2_right 0 0 4 11 (157471987160355) false).map Grid.toRows)
private def box19941_4_gram94_left : Option (Grid 12) := box19941_4_gram94_leftRows.map Grid.ofRows
private theorem box19941_4_gram94_left_eq : splitChild? row19941Orientation.signs box19941_4_gram2_right 0 0 4 11 (157471987160355) false = box19941_4_gram94_left := by decide +kernel

private def box19941_4_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram2_right 0 0 4 11 (157471987160355) true).map Grid.toRows)
private def box19941_4_gram94_right : Option (Grid 12) := box19941_4_gram94_rightRows.map Grid.ofRows
private theorem box19941_4_gram94_right_eq : splitChild? row19941Orientation.signs box19941_4_gram2_right 0 0 4 11 (157471987160355) true = box19941_4_gram94_right := by decide +kernel

private theorem box19941_4_gram95_run : box19941_4_gram94_left.bind (run row19941Orientation.signs 0 0x0) = box19941_4_gram94_left :=
  run_from_zero row19941Orientation.signs 0 box19941_4_gram94_left

private def box19941_4_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram94_left 0 0 1 11 (62993015669375) false).map Grid.toRows)
private def box19941_4_gram95_left : Option (Grid 12) := box19941_4_gram95_leftRows.map Grid.ofRows
private theorem box19941_4_gram95_left_eq : splitChild? row19941Orientation.signs box19941_4_gram94_left 0 0 1 11 (62993015669375) false = box19941_4_gram95_left := by decide +kernel

private def box19941_4_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram94_left 0 0 1 11 (62993015669375) true).map Grid.toRows)
private def box19941_4_gram95_right : Option (Grid 12) := box19941_4_gram95_rightRows.map Grid.ofRows
private theorem box19941_4_gram95_right_eq : splitChild? row19941Orientation.signs box19941_4_gram94_left 0 0 1 11 (62993015669375) true = box19941_4_gram95_right := by decide +kernel

private def box19941_4_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram95_left.bind (run row19941Orientation.signs 2 0xa1b454b1))).map Grid.toRows)
private def box19941_4_gram96_run0 : Option (Grid 12) := box19941_4_gram96_run0Rows.map Grid.ofRows
private theorem box19941_4_gram96_run0_eq : (box19941_4_gram95_left.bind (run row19941Orientation.signs 2 0xa1b454b1)) = box19941_4_gram96_run0 := by decide +kernel

private theorem box19941_4_gram96_run : box19941_4_gram95_left.bind (run row19941Orientation.signs 2 0xa1b454b1) = box19941_4_gram96_run0 :=
  box19941_4_gram96_run0_eq

private def box19941_4_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram96_run0 0 0 3 11 (-157471987160356) false).map Grid.toRows)
private def box19941_4_gram96_left : Option (Grid 12) := box19941_4_gram96_leftRows.map Grid.ofRows
private theorem box19941_4_gram96_left_eq : splitChild? row19941Orientation.signs box19941_4_gram96_run0 0 0 3 11 (-157471987160356) false = box19941_4_gram96_left := by decide +kernel

private def box19941_4_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram96_run0 0 0 3 11 (-157471987160356) true).map Grid.toRows)
private def box19941_4_gram96_right : Option (Grid 12) := box19941_4_gram96_rightRows.map Grid.ofRows
private theorem box19941_4_gram96_right_eq : splitChild? row19941Orientation.signs box19941_4_gram96_run0 0 0 3 11 (-157471987160356) true = box19941_4_gram96_right := by decide +kernel

private def box19941_4_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram96_left.bind (run row19941Orientation.signs 3 0xa7b1b7a1b731))).map Grid.toRows)
private def box19941_4_gram97_run0 : Option (Grid 12) := box19941_4_gram97_run0Rows.map Grid.ofRows
private theorem box19941_4_gram97_run0_eq : (box19941_4_gram96_left.bind (run row19941Orientation.signs 3 0xa7b1b7a1b731)) = box19941_4_gram97_run0 := by decide +kernel

private theorem box19941_4_gram97_run : box19941_4_gram96_left.bind (run row19941Orientation.signs 3 0xa7b1b7a1b731) = box19941_4_gram97_run0 :=
  box19941_4_gram97_run0_eq

def box19941_4_gram97 : Tree 12 := .close 3 0xa7b1b7a1b731
private theorem box19941_4_gram97_checked : box19941_4_gram97.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram96_left = true :=
  Tree.checkToFrom_close_eq box19941_4_gram97_run (by decide +kernel)

private theorem box19941_4_gram98_run : box19941_4_gram96_right.bind (run row19941Orientation.signs 0 0x0) = box19941_4_gram96_right :=
  run_from_zero row19941Orientation.signs 0 box19941_4_gram96_right

private def box19941_4_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram96_right 0 0 3 11 (-133852244287611) false).map Grid.toRows)
private def box19941_4_gram98_left : Option (Grid 12) := box19941_4_gram98_leftRows.map Grid.ofRows
private theorem box19941_4_gram98_left_eq : splitChild? row19941Orientation.signs box19941_4_gram96_right 0 0 3 11 (-133852244287611) false = box19941_4_gram98_left := by decide +kernel

private def box19941_4_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram96_right 0 0 3 11 (-133852244287611) true).map Grid.toRows)
private def box19941_4_gram98_right : Option (Grid 12) := box19941_4_gram98_rightRows.map Grid.ofRows
private theorem box19941_4_gram98_right_eq : splitChild? row19941Orientation.signs box19941_4_gram96_right 0 0 3 11 (-133852244287611) true = box19941_4_gram98_right := by decide +kernel

private def box19941_4_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram98_left.bind (run row19941Orientation.signs 6 0xb7a1b74174ba71bab1a7b731))).map Grid.toRows)
private def box19941_4_gram99_run0 : Option (Grid 12) := box19941_4_gram99_run0Rows.map Grid.ofRows
private theorem box19941_4_gram99_run0_eq : (box19941_4_gram98_left.bind (run row19941Orientation.signs 6 0xb7a1b74174ba71bab1a7b731)) = box19941_4_gram99_run0 := by decide +kernel

private theorem box19941_4_gram99_run : box19941_4_gram98_left.bind (run row19941Orientation.signs 6 0xb7a1b74174ba71bab1a7b731) = box19941_4_gram99_run0 :=
  box19941_4_gram99_run0_eq

def box19941_4_gram99 : Tree 12 := .close 6 0xb7a1b74174ba71bab1a7b731
private theorem box19941_4_gram99_checked : box19941_4_gram99.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram98_left = true :=
  Tree.checkToFrom_close_eq box19941_4_gram99_run (by decide +kernel)

private theorem box19941_4_gram100_run : box19941_4_gram98_right.bind (run row19941Orientation.signs 0 0x0) = box19941_4_gram98_right :=
  run_from_zero row19941Orientation.signs 0 box19941_4_gram98_right

private def box19941_4_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram98_right 0 0 4 11 (133852244287610) false).map Grid.toRows)
private def box19941_4_gram100_left : Option (Grid 12) := box19941_4_gram100_leftRows.map Grid.ofRows
private theorem box19941_4_gram100_left_eq : splitChild? row19941Orientation.signs box19941_4_gram98_right 0 0 4 11 (133852244287610) false = box19941_4_gram100_left := by decide +kernel

private def box19941_4_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram98_right 0 0 4 11 (133852244287610) true).map Grid.toRows)
private def box19941_4_gram100_right : Option (Grid 12) := box19941_4_gram100_rightRows.map Grid.ofRows
private theorem box19941_4_gram100_right_eq : splitChild? row19941Orientation.signs box19941_4_gram98_right 0 0 4 11 (133852244287610) true = box19941_4_gram100_right := by decide +kernel

private def box19941_4_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram100_left.bind (run row19941Orientation.signs 16 0xb4a7b74343b774b575b474b3b7a154b774b5a1b474b3b173753272b1b7a1a1b4))).map Grid.toRows)
private def box19941_4_gram101_run0 : Option (Grid 12) := box19941_4_gram101_run0Rows.map Grid.ofRows
private theorem box19941_4_gram101_run0_eq : (box19941_4_gram100_left.bind (run row19941Orientation.signs 16 0xb4a7b74343b774b575b474b3b7a154b774b5a1b474b3b173753272b1b7a1a1b4)) = box19941_4_gram101_run0 := by decide +kernel

private theorem box19941_4_gram101_run : box19941_4_gram100_left.bind (run row19941Orientation.signs 16 0xb4a7b74343b774b575b474b3b7a154b774b5a1b474b3b173753272b1b7a1a1b4) = box19941_4_gram101_run0 :=
  box19941_4_gram101_run0_eq

def box19941_4_gram101 : Tree 12 := .close 16 0xb4a7b74343b774b575b474b3b7a154b774b5a1b474b3b173753272b1b7a1a1b4
private theorem box19941_4_gram101_checked : box19941_4_gram101.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram100_left = true :=
  Tree.checkToFrom_close_eq box19941_4_gram101_run (by decide +kernel)

private def box19941_4_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram100_right.bind (run row19941Orientation.signs 11 0xb47575b474b3b7a174b5b173753272b1b7a1a1b454b1))).map Grid.toRows)
private def box19941_4_gram102_run0 : Option (Grid 12) := box19941_4_gram102_run0Rows.map Grid.ofRows
private theorem box19941_4_gram102_run0_eq : (box19941_4_gram100_right.bind (run row19941Orientation.signs 11 0xb47575b474b3b7a174b5b173753272b1b7a1a1b454b1)) = box19941_4_gram102_run0 := by decide +kernel

private theorem box19941_4_gram102_run : box19941_4_gram100_right.bind (run row19941Orientation.signs 11 0xb47575b474b3b7a174b5b173753272b1b7a1a1b454b1) = box19941_4_gram102_run0 :=
  box19941_4_gram102_run0_eq

def box19941_4_gram102 : Tree 12 := .close 11 0xb47575b474b3b7a174b5b173753272b1b7a1a1b454b1
private theorem box19941_4_gram102_checked : box19941_4_gram102.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram100_right = true :=
  Tree.checkToFrom_close_eq box19941_4_gram102_run (by decide +kernel)

def box19941_4_gram100 : Tree 12 := .split 0 0x0 4 11 (133852244287610) box19941_4_gram101 box19941_4_gram102
private theorem box19941_4_gram100_checked : box19941_4_gram100.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram98_right = true :=
  Tree.checkToFrom_split_eq box19941_4_gram100_run box19941_4_gram100_left_eq box19941_4_gram100_right_eq box19941_4_gram101_checked box19941_4_gram102_checked

def box19941_4_gram98 : Tree 12 := .split 0 0x0 3 11 (-133852244287611) box19941_4_gram99 box19941_4_gram100
private theorem box19941_4_gram98_checked : box19941_4_gram98.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram96_right = true :=
  Tree.checkToFrom_split_eq box19941_4_gram98_run box19941_4_gram98_left_eq box19941_4_gram98_right_eq box19941_4_gram99_checked box19941_4_gram100_checked

def box19941_4_gram96 : Tree 12 := .split 2 0xa1b454b1 3 11 (-157471987160356) box19941_4_gram97 box19941_4_gram98
private theorem box19941_4_gram96_checked : box19941_4_gram96.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram95_left = true :=
  Tree.checkToFrom_split_eq box19941_4_gram96_run box19941_4_gram96_left_eq box19941_4_gram96_right_eq box19941_4_gram97_checked box19941_4_gram98_checked

private def box19941_4_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram95_right.bind (run row19941Orientation.signs 13 0xba71b74174ba71baa1b7b1a7a1b4b174b74174ba71baa1b4b731))).map Grid.toRows)
private def box19941_4_gram103_run0 : Option (Grid 12) := box19941_4_gram103_run0Rows.map Grid.ofRows
private theorem box19941_4_gram103_run0_eq : (box19941_4_gram95_right.bind (run row19941Orientation.signs 13 0xba71b74174ba71baa1b7b1a7a1b4b174b74174ba71baa1b4b731)) = box19941_4_gram103_run0 := by decide +kernel

private theorem box19941_4_gram103_run : box19941_4_gram95_right.bind (run row19941Orientation.signs 13 0xba71b74174ba71baa1b7b1a7a1b4b174b74174ba71baa1b4b731) = box19941_4_gram103_run0 :=
  box19941_4_gram103_run0_eq

def box19941_4_gram103 : Tree 12 := .close 13 0xba71b74174ba71baa1b7b1a7a1b4b174b74174ba71baa1b4b731
private theorem box19941_4_gram103_checked : box19941_4_gram103.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram95_right = true :=
  Tree.checkToFrom_close_eq box19941_4_gram103_run (by decide +kernel)

def box19941_4_gram95 : Tree 12 := .split 0 0x0 1 11 (62993015669375) box19941_4_gram96 box19941_4_gram103
private theorem box19941_4_gram95_checked : box19941_4_gram95.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram94_left = true :=
  Tree.checkToFrom_split_eq box19941_4_gram95_run box19941_4_gram95_left_eq box19941_4_gram95_right_eq box19941_4_gram96_checked box19941_4_gram103_checked

private def box19941_4_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram94_right.bind (run row19941Orientation.signs 2 0x84bab1a4))).map Grid.toRows)
private def box19941_4_gram104_run0 : Option (Grid 12) := box19941_4_gram104_run0Rows.map Grid.ofRows
private theorem box19941_4_gram104_run0_eq : (box19941_4_gram94_right.bind (run row19941Orientation.signs 2 0x84bab1a4)) = box19941_4_gram104_run0 := by decide +kernel

private theorem box19941_4_gram104_run : box19941_4_gram94_right.bind (run row19941Orientation.signs 2 0x84bab1a4) = box19941_4_gram104_run0 :=
  box19941_4_gram104_run0_eq

private def box19941_4_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram104_run0 0 0 3 11 (-157471987160356) false).map Grid.toRows)
private def box19941_4_gram104_left : Option (Grid 12) := box19941_4_gram104_leftRows.map Grid.ofRows
private theorem box19941_4_gram104_left_eq : splitChild? row19941Orientation.signs box19941_4_gram104_run0 0 0 3 11 (-157471987160356) false = box19941_4_gram104_left := by decide +kernel

private def box19941_4_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram104_run0 0 0 3 11 (-157471987160356) true).map Grid.toRows)
private def box19941_4_gram104_right : Option (Grid 12) := box19941_4_gram104_rightRows.map Grid.ofRows
private theorem box19941_4_gram104_right_eq : splitChild? row19941Orientation.signs box19941_4_gram104_run0 0 0 3 11 (-157471987160356) true = box19941_4_gram104_right := by decide +kernel

private def box19941_4_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram104_left.bind (run row19941Orientation.signs 5 0xb7a4b783874074bab731))).map Grid.toRows)
private def box19941_4_gram105_run0 : Option (Grid 12) := box19941_4_gram105_run0Rows.map Grid.ofRows
private theorem box19941_4_gram105_run0_eq : (box19941_4_gram104_left.bind (run row19941Orientation.signs 5 0xb7a4b783874074bab731)) = box19941_4_gram105_run0 := by decide +kernel

private theorem box19941_4_gram105_run : box19941_4_gram104_left.bind (run row19941Orientation.signs 5 0xb7a4b783874074bab731) = box19941_4_gram105_run0 :=
  box19941_4_gram105_run0_eq

def box19941_4_gram105 : Tree 12 := .close 5 0xb7a4b783874074bab731
private theorem box19941_4_gram105_checked : box19941_4_gram105.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram104_left = true :=
  Tree.checkToFrom_close_eq box19941_4_gram105_run (by decide +kernel)

private theorem box19941_4_gram106_run : box19941_4_gram104_right.bind (run row19941Orientation.signs 0 0x0) = box19941_4_gram104_right :=
  run_from_zero row19941Orientation.signs 0 box19941_4_gram104_right

private def box19941_4_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram104_right 0 0 1 11 (67000719720750) false).map Grid.toRows)
private def box19941_4_gram106_left : Option (Grid 12) := box19941_4_gram106_leftRows.map Grid.ofRows
private theorem box19941_4_gram106_left_eq : splitChild? row19941Orientation.signs box19941_4_gram104_right 0 0 1 11 (67000719720750) false = box19941_4_gram106_left := by decide +kernel

private def box19941_4_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram104_right 0 0 1 11 (67000719720750) true).map Grid.toRows)
private def box19941_4_gram106_right : Option (Grid 12) := box19941_4_gram106_rightRows.map Grid.ofRows
private theorem box19941_4_gram106_right_eq : splitChild? row19941Orientation.signs box19941_4_gram104_right 0 0 1 11 (67000719720750) true = box19941_4_gram106_right := by decide +kernel

private def box19941_4_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram106_left.bind (run row19941Orientation.signs 6 0x84b074ba91b454b1b051b731))).map Grid.toRows)
private def box19941_4_gram107_run0 : Option (Grid 12) := box19941_4_gram107_run0Rows.map Grid.ofRows
private theorem box19941_4_gram107_run0_eq : (box19941_4_gram106_left.bind (run row19941Orientation.signs 6 0x84b074ba91b454b1b051b731)) = box19941_4_gram107_run0 := by decide +kernel

private theorem box19941_4_gram107_run : box19941_4_gram106_left.bind (run row19941Orientation.signs 6 0x84b074ba91b454b1b051b731) = box19941_4_gram107_run0 :=
  box19941_4_gram107_run0_eq

private def box19941_4_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram107_run0 0 0 3 11 (-133852244287611) false).map Grid.toRows)
private def box19941_4_gram107_left : Option (Grid 12) := box19941_4_gram107_leftRows.map Grid.ofRows
private theorem box19941_4_gram107_left_eq : splitChild? row19941Orientation.signs box19941_4_gram107_run0 0 0 3 11 (-133852244287611) false = box19941_4_gram107_left := by decide +kernel

private def box19941_4_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram107_run0 0 0 3 11 (-133852244287611) true).map Grid.toRows)
private def box19941_4_gram107_right : Option (Grid 12) := box19941_4_gram107_rightRows.map Grid.ofRows
private theorem box19941_4_gram107_right_eq : splitChild? row19941Orientation.signs box19941_4_gram107_run0 0 0 3 11 (-133852244287611) true = box19941_4_gram107_right := by decide +kernel

private def box19941_4_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram107_left.bind (run row19941Orientation.signs 9 0xb974b78397417480874074ba708487b3b731))).map Grid.toRows)
private def box19941_4_gram108_run0 : Option (Grid 12) := box19941_4_gram108_run0Rows.map Grid.ofRows
private theorem box19941_4_gram108_run0_eq : (box19941_4_gram107_left.bind (run row19941Orientation.signs 9 0xb974b78397417480874074ba708487b3b731)) = box19941_4_gram108_run0 := by decide +kernel

private theorem box19941_4_gram108_run : box19941_4_gram107_left.bind (run row19941Orientation.signs 9 0xb974b78397417480874074ba708487b3b731) = box19941_4_gram108_run0 :=
  box19941_4_gram108_run0_eq

def box19941_4_gram108 : Tree 12 := .close 9 0xb974b78397417480874074ba708487b3b731
private theorem box19941_4_gram108_checked : box19941_4_gram108.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram107_left = true :=
  Tree.checkToFrom_close_eq box19941_4_gram108_run (by decide +kernel)

private def box19941_4_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram107_right.bind (run row19941Orientation.signs 2 0x87b3b073))).map Grid.toRows)
private def box19941_4_gram109_run0 : Option (Grid 12) := box19941_4_gram109_run0Rows.map Grid.ofRows
private theorem box19941_4_gram109_run0_eq : (box19941_4_gram107_right.bind (run row19941Orientation.signs 2 0x87b3b073)) = box19941_4_gram109_run0 := by decide +kernel

private theorem box19941_4_gram109_run : box19941_4_gram107_right.bind (run row19941Orientation.signs 2 0x87b3b073) = box19941_4_gram109_run0 :=
  box19941_4_gram109_run0_eq

private def box19941_4_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram109_run0 0 0 4 11 (181091730033100) false).map Grid.toRows)
private def box19941_4_gram109_left : Option (Grid 12) := box19941_4_gram109_leftRows.map Grid.ofRows
private theorem box19941_4_gram109_left_eq : splitChild? row19941Orientation.signs box19941_4_gram109_run0 0 0 4 11 (181091730033100) false = box19941_4_gram109_left := by decide +kernel

private def box19941_4_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram109_run0 0 0 4 11 (181091730033100) true).map Grid.toRows)
private def box19941_4_gram109_right : Option (Grid 12) := box19941_4_gram109_rightRows.map Grid.ofRows
private theorem box19941_4_gram109_right_eq : splitChild? row19941Orientation.signs box19941_4_gram109_run0 0 0 4 11 (181091730033100) true = box19941_4_gram109_right := by decide +kernel

private def box19941_4_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram109_left.bind (run row19941Orientation.signs 12 0xb754b783753274b172b1b7a17541874074baa1b4708484b0))).map Grid.toRows)
private def box19941_4_gram110_run0 : Option (Grid 12) := box19941_4_gram110_run0Rows.map Grid.ofRows
private theorem box19941_4_gram110_run0_eq : (box19941_4_gram109_left.bind (run row19941Orientation.signs 12 0xb754b783753274b172b1b7a17541874074baa1b4708484b0)) = box19941_4_gram110_run0 := by decide +kernel

private theorem box19941_4_gram110_run : box19941_4_gram109_left.bind (run row19941Orientation.signs 12 0xb754b783753274b172b1b7a17541874074baa1b4708484b0) = box19941_4_gram110_run0 :=
  box19941_4_gram110_run0_eq

def box19941_4_gram110 : Tree 12 := .close 12 0xb754b783753274b172b1b7a17541874074baa1b4708484b0
private theorem box19941_4_gram110_checked : box19941_4_gram110.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram109_left = true :=
  Tree.checkToFrom_close_eq box19941_4_gram110_run (by decide +kernel)

private def box19941_4_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram109_right.bind (run row19941Orientation.signs 4 0xb7a1b731a1b4b1a4))).map Grid.toRows)
private def box19941_4_gram111_run0 : Option (Grid 12) := box19941_4_gram111_run0Rows.map Grid.ofRows
private theorem box19941_4_gram111_run0_eq : (box19941_4_gram109_right.bind (run row19941Orientation.signs 4 0xb7a1b731a1b4b1a4)) = box19941_4_gram111_run0 := by decide +kernel

private theorem box19941_4_gram111_run : box19941_4_gram109_right.bind (run row19941Orientation.signs 4 0xb7a1b731a1b4b1a4) = box19941_4_gram111_run0 :=
  box19941_4_gram111_run0_eq

def box19941_4_gram111 : Tree 12 := .close 4 0xb7a1b731a1b4b1a4
private theorem box19941_4_gram111_checked : box19941_4_gram111.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram109_right = true :=
  Tree.checkToFrom_close_eq box19941_4_gram111_run (by decide +kernel)

def box19941_4_gram109 : Tree 12 := .split 2 0x87b3b073 4 11 (181091730033100) box19941_4_gram110 box19941_4_gram111
private theorem box19941_4_gram109_checked : box19941_4_gram109.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram107_right = true :=
  Tree.checkToFrom_split_eq box19941_4_gram109_run box19941_4_gram109_left_eq box19941_4_gram109_right_eq box19941_4_gram110_checked box19941_4_gram111_checked

def box19941_4_gram107 : Tree 12 := .split 6 0x84b074ba91b454b1b051b731 3 11 (-133852244287611) box19941_4_gram108 box19941_4_gram109
private theorem box19941_4_gram107_checked : box19941_4_gram107.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram106_left = true :=
  Tree.checkToFrom_split_eq box19941_4_gram107_run box19941_4_gram107_left_eq box19941_4_gram107_right_eq box19941_4_gram108_checked box19941_4_gram109_checked

private def box19941_4_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram106_right.bind (run row19941Orientation.signs 9 0xa1b7b1a7b7a4b7a1b74174ba71baa1b4b731))).map Grid.toRows)
private def box19941_4_gram112_run0 : Option (Grid 12) := box19941_4_gram112_run0Rows.map Grid.ofRows
private theorem box19941_4_gram112_run0_eq : (box19941_4_gram106_right.bind (run row19941Orientation.signs 9 0xa1b7b1a7b7a4b7a1b74174ba71baa1b4b731)) = box19941_4_gram112_run0 := by decide +kernel

private theorem box19941_4_gram112_run : box19941_4_gram106_right.bind (run row19941Orientation.signs 9 0xa1b7b1a7b7a4b7a1b74174ba71baa1b4b731) = box19941_4_gram112_run0 :=
  box19941_4_gram112_run0_eq

def box19941_4_gram112 : Tree 12 := .close 9 0xa1b7b1a7b7a4b7a1b74174ba71baa1b4b731
private theorem box19941_4_gram112_checked : box19941_4_gram112.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram106_right = true :=
  Tree.checkToFrom_close_eq box19941_4_gram112_run (by decide +kernel)

def box19941_4_gram106 : Tree 12 := .split 0 0x0 1 11 (67000719720750) box19941_4_gram107 box19941_4_gram112
private theorem box19941_4_gram106_checked : box19941_4_gram106.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram104_right = true :=
  Tree.checkToFrom_split_eq box19941_4_gram106_run box19941_4_gram106_left_eq box19941_4_gram106_right_eq box19941_4_gram107_checked box19941_4_gram112_checked

def box19941_4_gram104 : Tree 12 := .split 2 0x84bab1a4 3 11 (-157471987160356) box19941_4_gram105 box19941_4_gram106
private theorem box19941_4_gram104_checked : box19941_4_gram104.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram94_right = true :=
  Tree.checkToFrom_split_eq box19941_4_gram104_run box19941_4_gram104_left_eq box19941_4_gram104_right_eq box19941_4_gram105_checked box19941_4_gram106_checked

def box19941_4_gram94 : Tree 12 := .split 0 0x0 4 11 (157471987160355) box19941_4_gram95 box19941_4_gram104
theorem box19941_4_gram94_checked : box19941_4_gram94.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box19941_4_gram94_run box19941_4_gram94_left_eq box19941_4_gram94_right_eq box19941_4_gram95_checked box19941_4_gram104_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
