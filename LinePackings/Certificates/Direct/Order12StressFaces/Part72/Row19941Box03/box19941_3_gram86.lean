module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box03.Bounds

/-! # Gram checks for row 19941 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_3_gram86_run : box19941_3_gram2_right.bind (run row19941Orientation.signs 0 0x0) = box19941_3_gram2_right :=
  run_from_zero row19941Orientation.signs 0 box19941_3_gram2_right

private def box19941_3_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram2_right 0 0 4 11 (157199288622896) false).map Grid.toRows)
private def box19941_3_gram86_left : Option (Grid 12) := box19941_3_gram86_leftRows.map Grid.ofRows
private theorem box19941_3_gram86_left_eq : splitChild? row19941Orientation.signs box19941_3_gram2_right 0 0 4 11 (157199288622896) false = box19941_3_gram86_left := by decide +kernel

private def box19941_3_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram2_right 0 0 4 11 (157199288622896) true).map Grid.toRows)
private def box19941_3_gram86_right : Option (Grid 12) := box19941_3_gram86_rightRows.map Grid.ofRows
private theorem box19941_3_gram86_right_eq : splitChild? row19941Orientation.signs box19941_3_gram2_right 0 0 4 11 (157199288622896) true = box19941_3_gram86_right := by decide +kernel

private theorem box19941_3_gram87_run : box19941_3_gram86_left.bind (run row19941Orientation.signs 0 0x0) = box19941_3_gram86_left :=
  run_from_zero row19941Orientation.signs 0 box19941_3_gram86_left

private def box19941_3_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram86_left 0 0 1 11 (62544355963930) false).map Grid.toRows)
private def box19941_3_gram87_left : Option (Grid 12) := box19941_3_gram87_leftRows.map Grid.ofRows
private theorem box19941_3_gram87_left_eq : splitChild? row19941Orientation.signs box19941_3_gram86_left 0 0 1 11 (62544355963930) false = box19941_3_gram87_left := by decide +kernel

private def box19941_3_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram86_left 0 0 1 11 (62544355963930) true).map Grid.toRows)
private def box19941_3_gram87_right : Option (Grid 12) := box19941_3_gram87_rightRows.map Grid.ofRows
private theorem box19941_3_gram87_right_eq : splitChild? row19941Orientation.signs box19941_3_gram86_left 0 0 1 11 (62544355963930) true = box19941_3_gram87_right := by decide +kernel

private def box19941_3_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram87_left.bind (run row19941Orientation.signs 2 0xa1b454b1))).map Grid.toRows)
private def box19941_3_gram88_run0 : Option (Grid 12) := box19941_3_gram88_run0Rows.map Grid.ofRows
private theorem box19941_3_gram88_run0_eq : (box19941_3_gram87_left.bind (run row19941Orientation.signs 2 0xa1b454b1)) = box19941_3_gram88_run0 := by decide +kernel

private theorem box19941_3_gram88_run : box19941_3_gram87_left.bind (run row19941Orientation.signs 2 0xa1b454b1) = box19941_3_gram88_run0 :=
  box19941_3_gram88_run0_eq

private def box19941_3_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram88_run0 0 0 3 11 (-157199288622897) false).map Grid.toRows)
private def box19941_3_gram88_left : Option (Grid 12) := box19941_3_gram88_leftRows.map Grid.ofRows
private theorem box19941_3_gram88_left_eq : splitChild? row19941Orientation.signs box19941_3_gram88_run0 0 0 3 11 (-157199288622897) false = box19941_3_gram88_left := by decide +kernel

private def box19941_3_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram88_run0 0 0 3 11 (-157199288622897) true).map Grid.toRows)
private def box19941_3_gram88_right : Option (Grid 12) := box19941_3_gram88_rightRows.map Grid.ofRows
private theorem box19941_3_gram88_right_eq : splitChild? row19941Orientation.signs box19941_3_gram88_run0 0 0 3 11 (-157199288622897) true = box19941_3_gram88_right := by decide +kernel

private def box19941_3_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram88_left.bind (run row19941Orientation.signs 3 0xa7b1b7a1b731))).map Grid.toRows)
private def box19941_3_gram89_run0 : Option (Grid 12) := box19941_3_gram89_run0Rows.map Grid.ofRows
private theorem box19941_3_gram89_run0_eq : (box19941_3_gram88_left.bind (run row19941Orientation.signs 3 0xa7b1b7a1b731)) = box19941_3_gram89_run0 := by decide +kernel

private theorem box19941_3_gram89_run : box19941_3_gram88_left.bind (run row19941Orientation.signs 3 0xa7b1b7a1b731) = box19941_3_gram89_run0 :=
  box19941_3_gram89_run0_eq

def box19941_3_gram89 : Tree 12 := .close 3 0xa7b1b7a1b731
private theorem box19941_3_gram89_checked : box19941_3_gram89.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram88_left = true :=
  Tree.checkToFrom_close_eq box19941_3_gram89_run (by decide +kernel)

private theorem box19941_3_gram90_run : box19941_3_gram88_right.bind (run row19941Orientation.signs 0 0x0) = box19941_3_gram88_right :=
  run_from_zero row19941Orientation.signs 0 box19941_3_gram88_right

private def box19941_3_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram88_right 0 0 3 11 (-133535555458156) false).map Grid.toRows)
private def box19941_3_gram90_left : Option (Grid 12) := box19941_3_gram90_leftRows.map Grid.ofRows
private theorem box19941_3_gram90_left_eq : splitChild? row19941Orientation.signs box19941_3_gram88_right 0 0 3 11 (-133535555458156) false = box19941_3_gram90_left := by decide +kernel

private def box19941_3_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram88_right 0 0 3 11 (-133535555458156) true).map Grid.toRows)
private def box19941_3_gram90_right : Option (Grid 12) := box19941_3_gram90_rightRows.map Grid.ofRows
private theorem box19941_3_gram90_right_eq : splitChild? row19941Orientation.signs box19941_3_gram88_right 0 0 3 11 (-133535555458156) true = box19941_3_gram90_right := by decide +kernel

private def box19941_3_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram90_left.bind (run row19941Orientation.signs 5 0xb7a1b74174ba71bab731))).map Grid.toRows)
private def box19941_3_gram91_run0 : Option (Grid 12) := box19941_3_gram91_run0Rows.map Grid.ofRows
private theorem box19941_3_gram91_run0_eq : (box19941_3_gram90_left.bind (run row19941Orientation.signs 5 0xb7a1b74174ba71bab731)) = box19941_3_gram91_run0 := by decide +kernel

private theorem box19941_3_gram91_run : box19941_3_gram90_left.bind (run row19941Orientation.signs 5 0xb7a1b74174ba71bab731) = box19941_3_gram91_run0 :=
  box19941_3_gram91_run0_eq

def box19941_3_gram91 : Tree 12 := .close 5 0xb7a1b74174ba71bab731
private theorem box19941_3_gram91_checked : box19941_3_gram91.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram90_left = true :=
  Tree.checkToFrom_close_eq box19941_3_gram91_run (by decide +kernel)

private theorem box19941_3_gram92_run : box19941_3_gram90_right.bind (run row19941Orientation.signs 0 0x0) = box19941_3_gram90_right :=
  run_from_zero row19941Orientation.signs 0 box19941_3_gram90_right

private def box19941_3_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram90_right 0 0 4 11 (133535555458154) false).map Grid.toRows)
private def box19941_3_gram92_left : Option (Grid 12) := box19941_3_gram92_leftRows.map Grid.ofRows
private theorem box19941_3_gram92_left_eq : splitChild? row19941Orientation.signs box19941_3_gram90_right 0 0 4 11 (133535555458154) false = box19941_3_gram92_left := by decide +kernel

private def box19941_3_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram90_right 0 0 4 11 (133535555458154) true).map Grid.toRows)
private def box19941_3_gram92_right : Option (Grid 12) := box19941_3_gram92_rightRows.map Grid.ofRows
private theorem box19941_3_gram92_right_eq : splitChild? row19941Orientation.signs box19941_3_gram90_right 0 0 4 11 (133535555458154) true = box19941_3_gram92_right := by decide +kernel

private def box19941_3_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram92_left.bind (run row19941Orientation.signs 17 0xb4a7b74343b774b575b4753272b1b7a154b7a1b474b3b173753274b172b1b7a1a1b4))).map Grid.toRows)
private def box19941_3_gram93_run0 : Option (Grid 12) := box19941_3_gram93_run0Rows.map Grid.ofRows
private theorem box19941_3_gram93_run0_eq : (box19941_3_gram92_left.bind (run row19941Orientation.signs 17 0xb4a7b74343b774b575b4753272b1b7a154b7a1b474b3b173753274b172b1b7a1a1b4)) = box19941_3_gram93_run0 := by decide +kernel

private theorem box19941_3_gram93_run : box19941_3_gram92_left.bind (run row19941Orientation.signs 17 0xb4a7b74343b774b575b4753272b1b7a154b7a1b474b3b173753274b172b1b7a1a1b4) = box19941_3_gram93_run0 :=
  box19941_3_gram93_run0_eq

def box19941_3_gram93 : Tree 12 := .close 17 0xb4a7b74343b774b575b4753272b1b7a154b7a1b474b3b173753274b172b1b7a1a1b4
private theorem box19941_3_gram93_checked : box19941_3_gram93.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram92_left = true :=
  Tree.checkToFrom_close_eq box19941_3_gram93_run (by decide +kernel)

private def box19941_3_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram92_right.bind (run row19941Orientation.signs 13 0xb47575b474b3b7a1b73175ba71b3b17374b1b7a1a5b4a1b454b1))).map Grid.toRows)
private def box19941_3_gram94_run0 : Option (Grid 12) := box19941_3_gram94_run0Rows.map Grid.ofRows
private theorem box19941_3_gram94_run0_eq : (box19941_3_gram92_right.bind (run row19941Orientation.signs 13 0xb47575b474b3b7a1b73175ba71b3b17374b1b7a1a5b4a1b454b1)) = box19941_3_gram94_run0 := by decide +kernel

private theorem box19941_3_gram94_run : box19941_3_gram92_right.bind (run row19941Orientation.signs 13 0xb47575b474b3b7a1b73175ba71b3b17374b1b7a1a5b4a1b454b1) = box19941_3_gram94_run0 :=
  box19941_3_gram94_run0_eq

def box19941_3_gram94 : Tree 12 := .close 13 0xb47575b474b3b7a1b73175ba71b3b17374b1b7a1a5b4a1b454b1
private theorem box19941_3_gram94_checked : box19941_3_gram94.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram92_right = true :=
  Tree.checkToFrom_close_eq box19941_3_gram94_run (by decide +kernel)

def box19941_3_gram92 : Tree 12 := .split 0 0x0 4 11 (133535555458154) box19941_3_gram93 box19941_3_gram94
private theorem box19941_3_gram92_checked : box19941_3_gram92.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram90_right = true :=
  Tree.checkToFrom_split_eq box19941_3_gram92_run box19941_3_gram92_left_eq box19941_3_gram92_right_eq box19941_3_gram93_checked box19941_3_gram94_checked

def box19941_3_gram90 : Tree 12 := .split 0 0x0 3 11 (-133535555458156) box19941_3_gram91 box19941_3_gram92
private theorem box19941_3_gram90_checked : box19941_3_gram90.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram88_right = true :=
  Tree.checkToFrom_split_eq box19941_3_gram90_run box19941_3_gram90_left_eq box19941_3_gram90_right_eq box19941_3_gram91_checked box19941_3_gram92_checked

def box19941_3_gram88 : Tree 12 := .split 2 0xa1b454b1 3 11 (-157199288622897) box19941_3_gram89 box19941_3_gram90
private theorem box19941_3_gram88_checked : box19941_3_gram88.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram87_left = true :=
  Tree.checkToFrom_split_eq box19941_3_gram88_run box19941_3_gram88_left_eq box19941_3_gram88_right_eq box19941_3_gram89_checked box19941_3_gram90_checked

private def box19941_3_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram87_right.bind (run row19941Orientation.signs 12 0x41baa1b7b1a7a1b4b7a4b471b74174ba71bab1a7a1b4b731))).map Grid.toRows)
private def box19941_3_gram95_run0 : Option (Grid 12) := box19941_3_gram95_run0Rows.map Grid.ofRows
private theorem box19941_3_gram95_run0_eq : (box19941_3_gram87_right.bind (run row19941Orientation.signs 12 0x41baa1b7b1a7a1b4b7a4b471b74174ba71bab1a7a1b4b731)) = box19941_3_gram95_run0 := by decide +kernel

private theorem box19941_3_gram95_run : box19941_3_gram87_right.bind (run row19941Orientation.signs 12 0x41baa1b7b1a7a1b4b7a4b471b74174ba71bab1a7a1b4b731) = box19941_3_gram95_run0 :=
  box19941_3_gram95_run0_eq

def box19941_3_gram95 : Tree 12 := .close 12 0x41baa1b7b1a7a1b4b7a4b471b74174ba71bab1a7a1b4b731
private theorem box19941_3_gram95_checked : box19941_3_gram95.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram87_right = true :=
  Tree.checkToFrom_close_eq box19941_3_gram95_run (by decide +kernel)

def box19941_3_gram87 : Tree 12 := .split 0 0x0 1 11 (62544355963930) box19941_3_gram88 box19941_3_gram95
private theorem box19941_3_gram87_checked : box19941_3_gram87.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram86_left = true :=
  Tree.checkToFrom_split_eq box19941_3_gram87_run box19941_3_gram87_left_eq box19941_3_gram87_right_eq box19941_3_gram88_checked box19941_3_gram95_checked

private def box19941_3_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram86_right.bind (run row19941Orientation.signs 2 0x84bab1a4))).map Grid.toRows)
private def box19941_3_gram96_run0 : Option (Grid 12) := box19941_3_gram96_run0Rows.map Grid.ofRows
private theorem box19941_3_gram96_run0_eq : (box19941_3_gram86_right.bind (run row19941Orientation.signs 2 0x84bab1a4)) = box19941_3_gram96_run0 := by decide +kernel

private theorem box19941_3_gram96_run : box19941_3_gram86_right.bind (run row19941Orientation.signs 2 0x84bab1a4) = box19941_3_gram96_run0 :=
  box19941_3_gram96_run0_eq

private def box19941_3_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram96_run0 0 0 3 11 (-157199288622897) false).map Grid.toRows)
private def box19941_3_gram96_left : Option (Grid 12) := box19941_3_gram96_leftRows.map Grid.ofRows
private theorem box19941_3_gram96_left_eq : splitChild? row19941Orientation.signs box19941_3_gram96_run0 0 0 3 11 (-157199288622897) false = box19941_3_gram96_left := by decide +kernel

private def box19941_3_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram96_run0 0 0 3 11 (-157199288622897) true).map Grid.toRows)
private def box19941_3_gram96_right : Option (Grid 12) := box19941_3_gram96_rightRows.map Grid.ofRows
private theorem box19941_3_gram96_right_eq : splitChild? row19941Orientation.signs box19941_3_gram96_run0 0 0 3 11 (-157199288622897) true = box19941_3_gram96_right := by decide +kernel

private def box19941_3_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram96_left.bind (run row19941Orientation.signs 5 0xb7a4b783874074bab731))).map Grid.toRows)
private def box19941_3_gram97_run0 : Option (Grid 12) := box19941_3_gram97_run0Rows.map Grid.ofRows
private theorem box19941_3_gram97_run0_eq : (box19941_3_gram96_left.bind (run row19941Orientation.signs 5 0xb7a4b783874074bab731)) = box19941_3_gram97_run0 := by decide +kernel

private theorem box19941_3_gram97_run : box19941_3_gram96_left.bind (run row19941Orientation.signs 5 0xb7a4b783874074bab731) = box19941_3_gram97_run0 :=
  box19941_3_gram97_run0_eq

def box19941_3_gram97 : Tree 12 := .close 5 0xb7a4b783874074bab731
private theorem box19941_3_gram97_checked : box19941_3_gram97.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram96_left = true :=
  Tree.checkToFrom_close_eq box19941_3_gram97_run (by decide +kernel)

private theorem box19941_3_gram98_run : box19941_3_gram96_right.bind (run row19941Orientation.signs 0 0x0) = box19941_3_gram96_right :=
  run_from_zero row19941Orientation.signs 0 box19941_3_gram96_right

private def box19941_3_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram96_right 0 0 1 11 (66611726483044) false).map Grid.toRows)
private def box19941_3_gram98_left : Option (Grid 12) := box19941_3_gram98_leftRows.map Grid.ofRows
private theorem box19941_3_gram98_left_eq : splitChild? row19941Orientation.signs box19941_3_gram96_right 0 0 1 11 (66611726483044) false = box19941_3_gram98_left := by decide +kernel

private def box19941_3_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram96_right 0 0 1 11 (66611726483044) true).map Grid.toRows)
private def box19941_3_gram98_right : Option (Grid 12) := box19941_3_gram98_rightRows.map Grid.ofRows
private theorem box19941_3_gram98_right_eq : splitChild? row19941Orientation.signs box19941_3_gram96_right 0 0 1 11 (66611726483044) true = box19941_3_gram98_right := by decide +kernel

private def box19941_3_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram98_left.bind (run row19941Orientation.signs 6 0x84b074ba91b454b1b051b731))).map Grid.toRows)
private def box19941_3_gram99_run0 : Option (Grid 12) := box19941_3_gram99_run0Rows.map Grid.ofRows
private theorem box19941_3_gram99_run0_eq : (box19941_3_gram98_left.bind (run row19941Orientation.signs 6 0x84b074ba91b454b1b051b731)) = box19941_3_gram99_run0 := by decide +kernel

private theorem box19941_3_gram99_run : box19941_3_gram98_left.bind (run row19941Orientation.signs 6 0x84b074ba91b454b1b051b731) = box19941_3_gram99_run0 :=
  box19941_3_gram99_run0_eq

private def box19941_3_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram99_run0 0 0 3 11 (-133535555458156) false).map Grid.toRows)
private def box19941_3_gram99_left : Option (Grid 12) := box19941_3_gram99_leftRows.map Grid.ofRows
private theorem box19941_3_gram99_left_eq : splitChild? row19941Orientation.signs box19941_3_gram99_run0 0 0 3 11 (-133535555458156) false = box19941_3_gram99_left := by decide +kernel

private def box19941_3_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram99_run0 0 0 3 11 (-133535555458156) true).map Grid.toRows)
private def box19941_3_gram99_right : Option (Grid 12) := box19941_3_gram99_rightRows.map Grid.ofRows
private theorem box19941_3_gram99_right_eq : splitChild? row19941Orientation.signs box19941_3_gram99_run0 0 0 3 11 (-133535555458156) true = box19941_3_gram99_right := by decide +kernel

private def box19941_3_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram99_left.bind (run row19941Orientation.signs 9 0xb974b78397417480874074ba708487b3b731))).map Grid.toRows)
private def box19941_3_gram100_run0 : Option (Grid 12) := box19941_3_gram100_run0Rows.map Grid.ofRows
private theorem box19941_3_gram100_run0_eq : (box19941_3_gram99_left.bind (run row19941Orientation.signs 9 0xb974b78397417480874074ba708487b3b731)) = box19941_3_gram100_run0 := by decide +kernel

private theorem box19941_3_gram100_run : box19941_3_gram99_left.bind (run row19941Orientation.signs 9 0xb974b78397417480874074ba708487b3b731) = box19941_3_gram100_run0 :=
  box19941_3_gram100_run0_eq

def box19941_3_gram100 : Tree 12 := .close 9 0xb974b78397417480874074ba708487b3b731
private theorem box19941_3_gram100_checked : box19941_3_gram100.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram99_left = true :=
  Tree.checkToFrom_close_eq box19941_3_gram100_run (by decide +kernel)

private def box19941_3_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram99_right.bind (run row19941Orientation.signs 4 0x84b0b073708487b3))).map Grid.toRows)
private def box19941_3_gram101_run0 : Option (Grid 12) := box19941_3_gram101_run0Rows.map Grid.ofRows
private theorem box19941_3_gram101_run0_eq : (box19941_3_gram99_right.bind (run row19941Orientation.signs 4 0x84b0b073708487b3)) = box19941_3_gram101_run0 := by decide +kernel

private theorem box19941_3_gram101_run : box19941_3_gram99_right.bind (run row19941Orientation.signs 4 0x84b0b073708487b3) = box19941_3_gram101_run0 :=
  box19941_3_gram101_run0_eq

private def box19941_3_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram101_run0 0 0 4 11 (180863021787637) false).map Grid.toRows)
private def box19941_3_gram101_left : Option (Grid 12) := box19941_3_gram101_leftRows.map Grid.ofRows
private theorem box19941_3_gram101_left_eq : splitChild? row19941Orientation.signs box19941_3_gram101_run0 0 0 4 11 (180863021787637) false = box19941_3_gram101_left := by decide +kernel

private def box19941_3_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram101_run0 0 0 4 11 (180863021787637) true).map Grid.toRows)
private def box19941_3_gram101_right : Option (Grid 12) := box19941_3_gram101_rightRows.map Grid.ofRows
private theorem box19941_3_gram101_right_eq : splitChild? row19941Orientation.signs box19941_3_gram101_run0 0 0 4 11 (180863021787637) true = box19941_3_gram101_right := by decide +kernel

private def box19941_3_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram101_left.bind (run row19941Orientation.signs 10 0xb754b783753274b172b1b7a17541874074baa1b4))).map Grid.toRows)
private def box19941_3_gram102_run0 : Option (Grid 12) := box19941_3_gram102_run0Rows.map Grid.ofRows
private theorem box19941_3_gram102_run0_eq : (box19941_3_gram101_left.bind (run row19941Orientation.signs 10 0xb754b783753274b172b1b7a17541874074baa1b4)) = box19941_3_gram102_run0 := by decide +kernel

private theorem box19941_3_gram102_run : box19941_3_gram101_left.bind (run row19941Orientation.signs 10 0xb754b783753274b172b1b7a17541874074baa1b4) = box19941_3_gram102_run0 :=
  box19941_3_gram102_run0_eq

def box19941_3_gram102 : Tree 12 := .close 10 0xb754b783753274b172b1b7a17541874074baa1b4
private theorem box19941_3_gram102_checked : box19941_3_gram102.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram101_left = true :=
  Tree.checkToFrom_close_eq box19941_3_gram102_run (by decide +kernel)

private def box19941_3_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram101_right.bind (run row19941Orientation.signs 4 0xb7a1b731a1b4b1a4))).map Grid.toRows)
private def box19941_3_gram103_run0 : Option (Grid 12) := box19941_3_gram103_run0Rows.map Grid.ofRows
private theorem box19941_3_gram103_run0_eq : (box19941_3_gram101_right.bind (run row19941Orientation.signs 4 0xb7a1b731a1b4b1a4)) = box19941_3_gram103_run0 := by decide +kernel

private theorem box19941_3_gram103_run : box19941_3_gram101_right.bind (run row19941Orientation.signs 4 0xb7a1b731a1b4b1a4) = box19941_3_gram103_run0 :=
  box19941_3_gram103_run0_eq

def box19941_3_gram103 : Tree 12 := .close 4 0xb7a1b731a1b4b1a4
private theorem box19941_3_gram103_checked : box19941_3_gram103.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram101_right = true :=
  Tree.checkToFrom_close_eq box19941_3_gram103_run (by decide +kernel)

def box19941_3_gram101 : Tree 12 := .split 4 0x84b0b073708487b3 4 11 (180863021787637) box19941_3_gram102 box19941_3_gram103
private theorem box19941_3_gram101_checked : box19941_3_gram101.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram99_right = true :=
  Tree.checkToFrom_split_eq box19941_3_gram101_run box19941_3_gram101_left_eq box19941_3_gram101_right_eq box19941_3_gram102_checked box19941_3_gram103_checked

def box19941_3_gram99 : Tree 12 := .split 6 0x84b074ba91b454b1b051b731 3 11 (-133535555458156) box19941_3_gram100 box19941_3_gram101
private theorem box19941_3_gram99_checked : box19941_3_gram99.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram98_left = true :=
  Tree.checkToFrom_split_eq box19941_3_gram99_run box19941_3_gram99_left_eq box19941_3_gram99_right_eq box19941_3_gram100_checked box19941_3_gram101_checked

private def box19941_3_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram98_right.bind (run row19941Orientation.signs 8 0xa1b7b1a7b7a4b7a1b74174baa1b4b731))).map Grid.toRows)
private def box19941_3_gram104_run0 : Option (Grid 12) := box19941_3_gram104_run0Rows.map Grid.ofRows
private theorem box19941_3_gram104_run0_eq : (box19941_3_gram98_right.bind (run row19941Orientation.signs 8 0xa1b7b1a7b7a4b7a1b74174baa1b4b731)) = box19941_3_gram104_run0 := by decide +kernel

private theorem box19941_3_gram104_run : box19941_3_gram98_right.bind (run row19941Orientation.signs 8 0xa1b7b1a7b7a4b7a1b74174baa1b4b731) = box19941_3_gram104_run0 :=
  box19941_3_gram104_run0_eq

def box19941_3_gram104 : Tree 12 := .close 8 0xa1b7b1a7b7a4b7a1b74174baa1b4b731
private theorem box19941_3_gram104_checked : box19941_3_gram104.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram98_right = true :=
  Tree.checkToFrom_close_eq box19941_3_gram104_run (by decide +kernel)

def box19941_3_gram98 : Tree 12 := .split 0 0x0 1 11 (66611726483044) box19941_3_gram99 box19941_3_gram104
private theorem box19941_3_gram98_checked : box19941_3_gram98.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram96_right = true :=
  Tree.checkToFrom_split_eq box19941_3_gram98_run box19941_3_gram98_left_eq box19941_3_gram98_right_eq box19941_3_gram99_checked box19941_3_gram104_checked

def box19941_3_gram96 : Tree 12 := .split 2 0x84bab1a4 3 11 (-157199288622897) box19941_3_gram97 box19941_3_gram98
private theorem box19941_3_gram96_checked : box19941_3_gram96.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram86_right = true :=
  Tree.checkToFrom_split_eq box19941_3_gram96_run box19941_3_gram96_left_eq box19941_3_gram96_right_eq box19941_3_gram97_checked box19941_3_gram98_checked

def box19941_3_gram86 : Tree 12 := .split 0 0x0 4 11 (157199288622896) box19941_3_gram87 box19941_3_gram96
theorem box19941_3_gram86_checked : box19941_3_gram86.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box19941_3_gram86_run box19941_3_gram86_left_eq box19941_3_gram86_right_eq box19941_3_gram87_checked box19941_3_gram96_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
