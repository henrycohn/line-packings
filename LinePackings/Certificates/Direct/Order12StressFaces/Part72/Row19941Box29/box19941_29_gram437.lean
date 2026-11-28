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
private theorem box19941_29_gram437_run : box19941_29_gram207_right.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram207_right :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram207_right

private def box19941_29_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram207_right 0 0 1 11 (74327698933506) false).map Grid.toRows)
private def box19941_29_gram437_left : Option (Grid 12) := box19941_29_gram437_leftRows.map Grid.ofRows
private theorem box19941_29_gram437_left_eq : splitChild? row19941Orientation.signs box19941_29_gram207_right 0 0 1 11 (74327698933506) false = box19941_29_gram437_left := by decide +kernel

private def box19941_29_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram207_right 0 0 1 11 (74327698933506) true).map Grid.toRows)
private def box19941_29_gram437_right : Option (Grid 12) := box19941_29_gram437_rightRows.map Grid.ofRows
private theorem box19941_29_gram437_right_eq : splitChild? row19941Orientation.signs box19941_29_gram207_right 0 0 1 11 (74327698933506) true = box19941_29_gram437_right := by decide +kernel

private theorem box19941_29_gram438_run : box19941_29_gram437_left.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram437_left :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram437_left

private def box19941_29_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram437_left 0 0 3 11 (-74327698933507) false).map Grid.toRows)
private def box19941_29_gram438_left : Option (Grid 12) := box19941_29_gram438_leftRows.map Grid.ofRows
private theorem box19941_29_gram438_left_eq : splitChild? row19941Orientation.signs box19941_29_gram437_left 0 0 3 11 (-74327698933507) false = box19941_29_gram438_left := by decide +kernel

private def box19941_29_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram437_left 0 0 3 11 (-74327698933507) true).map Grid.toRows)
private def box19941_29_gram438_right : Option (Grid 12) := box19941_29_gram438_rightRows.map Grid.ofRows
private theorem box19941_29_gram438_right_eq : splitChild? row19941Orientation.signs box19941_29_gram437_left 0 0 3 11 (-74327698933507) true = box19941_29_gram438_right := by decide +kernel

private theorem box19941_29_gram439_run : box19941_29_gram438_left.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram438_left :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram438_left

private def box19941_29_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram438_left 0 0 4 11 (164328847472839) false).map Grid.toRows)
private def box19941_29_gram439_left : Option (Grid 12) := box19941_29_gram439_leftRows.map Grid.ofRows
private theorem box19941_29_gram439_left_eq : splitChild? row19941Orientation.signs box19941_29_gram438_left 0 0 4 11 (164328847472839) false = box19941_29_gram439_left := by decide +kernel

private def box19941_29_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram438_left 0 0 4 11 (164328847472839) true).map Grid.toRows)
private def box19941_29_gram439_right : Option (Grid 12) := box19941_29_gram439_rightRows.map Grid.ofRows
private theorem box19941_29_gram439_right_eq : splitChild? row19941Orientation.signs box19941_29_gram438_left 0 0 4 11 (164328847472839) true = box19941_29_gram439_right := by decide +kernel

private theorem box19941_29_gram440_run : box19941_29_gram439_left.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram439_left :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram439_left

private def box19941_29_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram439_left 0 0 1 11 (51827411798673) false).map Grid.toRows)
private def box19941_29_gram440_left : Option (Grid 12) := box19941_29_gram440_leftRows.map Grid.ofRows
private theorem box19941_29_gram440_left_eq : splitChild? row19941Orientation.signs box19941_29_gram439_left 0 0 1 11 (51827411798673) false = box19941_29_gram440_left := by decide +kernel

private def box19941_29_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram439_left 0 0 1 11 (51827411798673) true).map Grid.toRows)
private def box19941_29_gram440_right : Option (Grid 12) := box19941_29_gram440_rightRows.map Grid.ofRows
private theorem box19941_29_gram440_right_eq : splitChild? row19941Orientation.signs box19941_29_gram439_left 0 0 1 11 (51827411798673) true = box19941_29_gram440_right := by decide +kernel

private def box19941_29_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram440_left.bind (run row19941Orientation.signs 9 0x652063206052504140b1b031b05254b1b251))).map Grid.toRows)
private def box19941_29_gram441_run0 : Option (Grid 12) := box19941_29_gram441_run0Rows.map Grid.ofRows
private theorem box19941_29_gram441_run0_eq : (box19941_29_gram440_left.bind (run row19941Orientation.signs 9 0x652063206052504140b1b031b05254b1b251)) = box19941_29_gram441_run0 := by decide +kernel

private theorem box19941_29_gram441_run : box19941_29_gram440_left.bind (run row19941Orientation.signs 9 0x652063206052504140b1b031b05254b1b251) = box19941_29_gram441_run0 :=
  box19941_29_gram441_run0_eq

private def box19941_29_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram441_run0 0 0 3 11 (-96827986068340) false).map Grid.toRows)
private def box19941_29_gram441_left : Option (Grid 12) := box19941_29_gram441_leftRows.map Grid.ofRows
private theorem box19941_29_gram441_left_eq : splitChild? row19941Orientation.signs box19941_29_gram441_run0 0 0 3 11 (-96827986068340) false = box19941_29_gram441_left := by decide +kernel

private def box19941_29_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram441_run0 0 0 3 11 (-96827986068340) true).map Grid.toRows)
private def box19941_29_gram441_right : Option (Grid 12) := box19941_29_gram441_rightRows.map Grid.ofRows
private theorem box19941_29_gram441_right_eq : splitChild? row19941Orientation.signs box19941_29_gram441_run0 0 0 3 11 (-96827986068340) true = box19941_29_gram441_right := by decide +kernel

private theorem box19941_29_gram442_run : box19941_29_gram441_left.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram441_left :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram441_left

private def box19941_29_gram442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram441_left 0 0 4 11 (141828560338006) false).map Grid.toRows)
private def box19941_29_gram442_left : Option (Grid 12) := box19941_29_gram442_leftRows.map Grid.ofRows
private theorem box19941_29_gram442_left_eq : splitChild? row19941Orientation.signs box19941_29_gram441_left 0 0 4 11 (141828560338006) false = box19941_29_gram442_left := by decide +kernel

private def box19941_29_gram442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram441_left 0 0 4 11 (141828560338006) true).map Grid.toRows)
private def box19941_29_gram442_right : Option (Grid 12) := box19941_29_gram442_rightRows.map Grid.ofRows
private theorem box19941_29_gram442_right_eq : splitChild? row19941Orientation.signs box19941_29_gram441_left 0 0 4 11 (141828560338006) true = box19941_29_gram442_right := by decide +kernel

private def box19941_29_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram442_left.bind (run row19941Orientation.signs 10 0x504140b1b07370b143b774b571b37532b7a1a1b4))).map Grid.toRows)
private def box19941_29_gram443_run0 : Option (Grid 12) := box19941_29_gram443_run0Rows.map Grid.ofRows
private theorem box19941_29_gram443_run0_eq : (box19941_29_gram442_left.bind (run row19941Orientation.signs 10 0x504140b1b07370b143b774b571b37532b7a1a1b4)) = box19941_29_gram443_run0 := by decide +kernel

private theorem box19941_29_gram443_run : box19941_29_gram442_left.bind (run row19941Orientation.signs 10 0x504140b1b07370b143b774b571b37532b7a1a1b4) = box19941_29_gram443_run0 :=
  box19941_29_gram443_run0_eq

private def box19941_29_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram443_run0 0 0 1 11 (40577268231256) false).map Grid.toRows)
private def box19941_29_gram443_left : Option (Grid 12) := box19941_29_gram443_leftRows.map Grid.ofRows
private theorem box19941_29_gram443_left_eq : splitChild? row19941Orientation.signs box19941_29_gram443_run0 0 0 1 11 (40577268231256) false = box19941_29_gram443_left := by decide +kernel

private def box19941_29_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram443_run0 0 0 1 11 (40577268231256) true).map Grid.toRows)
private def box19941_29_gram443_right : Option (Grid 12) := box19941_29_gram443_rightRows.map Grid.ofRows
private theorem box19941_29_gram443_right_eq : splitChild? row19941Orientation.signs box19941_29_gram443_run0 0 0 1 11 (40577268231256) true = box19941_29_gram443_right := by decide +kernel

private def box19941_29_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram443_left.bind (run row19941Orientation.signs 7 0xb45353626532324042b554b143b1))).map Grid.toRows)
private def box19941_29_gram444_run0 : Option (Grid 12) := box19941_29_gram444_run0Rows.map Grid.ofRows
private theorem box19941_29_gram444_run0_eq : (box19941_29_gram443_left.bind (run row19941Orientation.signs 7 0xb45353626532324042b554b143b1)) = box19941_29_gram444_run0 := by decide +kernel

private theorem box19941_29_gram444_run : box19941_29_gram443_left.bind (run row19941Orientation.signs 7 0xb45353626532324042b554b143b1) = box19941_29_gram444_run0 :=
  box19941_29_gram444_run0_eq

def box19941_29_gram444 : Tree 12 := .close 7 0xb45353626532324042b554b143b1
private theorem box19941_29_gram444_checked : box19941_29_gram444.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram443_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram444_run (by decide +kernel)

private def box19941_29_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram443_right.bind (run row19941Orientation.signs 11 0x10b5b07350b1b7a1b7307130b31070b1b7a1b051b031))).map Grid.toRows)
private def box19941_29_gram445_run0 : Option (Grid 12) := box19941_29_gram445_run0Rows.map Grid.ofRows
private theorem box19941_29_gram445_run0_eq : (box19941_29_gram443_right.bind (run row19941Orientation.signs 11 0x10b5b07350b1b7a1b7307130b31070b1b7a1b051b031)) = box19941_29_gram445_run0 := by decide +kernel

private theorem box19941_29_gram445_run : box19941_29_gram443_right.bind (run row19941Orientation.signs 11 0x10b5b07350b1b7a1b7307130b31070b1b7a1b051b031) = box19941_29_gram445_run0 :=
  box19941_29_gram445_run0_eq

def box19941_29_gram445 : Tree 12 := .close 11 0x10b5b07350b1b7a1b7307130b31070b1b7a1b051b031
private theorem box19941_29_gram445_checked : box19941_29_gram445.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram443_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram445_run (by decide +kernel)

def box19941_29_gram443 : Tree 12 := .split 10 0x504140b1b07370b143b774b571b37532b7a1a1b4 1 11 (40577268231256) box19941_29_gram444 box19941_29_gram445
private theorem box19941_29_gram443_checked : box19941_29_gram443.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram442_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram443_run box19941_29_gram443_left_eq box19941_29_gram443_right_eq box19941_29_gram444_checked box19941_29_gram445_checked

private def box19941_29_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram442_right.bind (run row19941Orientation.signs 11 0x43b554b3b453536265323240431042b554b140b143b0))).map Grid.toRows)
private def box19941_29_gram446_run0 : Option (Grid 12) := box19941_29_gram446_run0Rows.map Grid.ofRows
private theorem box19941_29_gram446_run0_eq : (box19941_29_gram442_right.bind (run row19941Orientation.signs 11 0x43b554b3b453536265323240431042b554b140b143b0)) = box19941_29_gram446_run0 := by decide +kernel

private theorem box19941_29_gram446_run : box19941_29_gram442_right.bind (run row19941Orientation.signs 11 0x43b554b3b453536265323240431042b554b140b143b0) = box19941_29_gram446_run0 :=
  box19941_29_gram446_run0_eq

def box19941_29_gram446 : Tree 12 := .close 11 0x43b554b3b453536265323240431042b554b140b143b0
private theorem box19941_29_gram446_checked : box19941_29_gram446.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram442_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram446_run (by decide +kernel)

def box19941_29_gram442 : Tree 12 := .split 0 0x0 4 11 (141828560338006) box19941_29_gram443 box19941_29_gram446
private theorem box19941_29_gram442_checked : box19941_29_gram442.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram441_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram442_run box19941_29_gram442_left_eq box19941_29_gram442_right_eq box19941_29_gram443_checked box19941_29_gram446_checked

private def box19941_29_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram441_right.bind (run row19941Orientation.signs 4 0x5021213032b5b231))).map Grid.toRows)
private def box19941_29_gram447_run0 : Option (Grid 12) := box19941_29_gram447_run0Rows.map Grid.ofRows
private theorem box19941_29_gram447_run0_eq : (box19941_29_gram441_right.bind (run row19941Orientation.signs 4 0x5021213032b5b231)) = box19941_29_gram447_run0 := by decide +kernel

private theorem box19941_29_gram447_run : box19941_29_gram441_right.bind (run row19941Orientation.signs 4 0x5021213032b5b231) = box19941_29_gram447_run0 :=
  box19941_29_gram447_run0_eq

def box19941_29_gram447 : Tree 12 := .close 4 0x5021213032b5b231
private theorem box19941_29_gram447_checked : box19941_29_gram447.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram441_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram447_run (by decide +kernel)

def box19941_29_gram441 : Tree 12 := .split 9 0x652063206052504140b1b031b05254b1b251 3 11 (-96827986068340) box19941_29_gram442 box19941_29_gram447
private theorem box19941_29_gram441_checked : box19941_29_gram441.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram440_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram441_run box19941_29_gram441_left_eq box19941_29_gram441_right_eq box19941_29_gram442_checked box19941_29_gram447_checked

private theorem box19941_29_gram448_run : box19941_29_gram440_right.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram440_right :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram440_right

private def box19941_29_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram440_right 0 0 3 11 (-96827986068340) false).map Grid.toRows)
private def box19941_29_gram448_left : Option (Grid 12) := box19941_29_gram448_leftRows.map Grid.ofRows
private theorem box19941_29_gram448_left_eq : splitChild? row19941Orientation.signs box19941_29_gram440_right 0 0 3 11 (-96827986068340) false = box19941_29_gram448_left := by decide +kernel

private def box19941_29_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram440_right 0 0 3 11 (-96827986068340) true).map Grid.toRows)
private def box19941_29_gram448_right : Option (Grid 12) := box19941_29_gram448_rightRows.map Grid.ofRows
private theorem box19941_29_gram448_right_eq : splitChild? row19941Orientation.signs box19941_29_gram440_right 0 0 3 11 (-96827986068340) true = box19941_29_gram448_right := by decide +kernel

private def box19941_29_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram448_left.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_29_gram449_run0 : Option (Grid 12) := box19941_29_gram449_run0Rows.map Grid.ofRows
private theorem box19941_29_gram449_run0_eq : (box19941_29_gram448_left.bind (run row19941Orientation.signs 1 0xb731)) = box19941_29_gram449_run0 := by decide +kernel

private theorem box19941_29_gram449_run : box19941_29_gram448_left.bind (run row19941Orientation.signs 1 0xb731) = box19941_29_gram449_run0 :=
  box19941_29_gram449_run0_eq

private def box19941_29_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram449_run0 0 0 4 11 (141828560338006) false).map Grid.toRows)
private def box19941_29_gram449_left : Option (Grid 12) := box19941_29_gram449_leftRows.map Grid.ofRows
private theorem box19941_29_gram449_left_eq : splitChild? row19941Orientation.signs box19941_29_gram449_run0 0 0 4 11 (141828560338006) false = box19941_29_gram449_left := by decide +kernel

private def box19941_29_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram449_run0 0 0 4 11 (141828560338006) true).map Grid.toRows)
private def box19941_29_gram449_right : Option (Grid 12) := box19941_29_gram449_rightRows.map Grid.ofRows
private theorem box19941_29_gram449_right_eq : splitChild? row19941Orientation.signs box19941_29_gram449_run0 0 0 4 11 (141828560338006) true = box19941_29_gram449_right := by decide +kernel

private theorem box19941_29_gram450_run : box19941_29_gram449_left.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram449_left :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram449_left

private def box19941_29_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram449_left 0 0 1 11 (63077555366089) false).map Grid.toRows)
private def box19941_29_gram450_left : Option (Grid 12) := box19941_29_gram450_leftRows.map Grid.ofRows
private theorem box19941_29_gram450_left_eq : splitChild? row19941Orientation.signs box19941_29_gram449_left 0 0 1 11 (63077555366089) false = box19941_29_gram450_left := by decide +kernel

private def box19941_29_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram449_left 0 0 1 11 (63077555366089) true).map Grid.toRows)
private def box19941_29_gram450_right : Option (Grid 12) := box19941_29_gram450_rightRows.map Grid.ofRows
private theorem box19941_29_gram450_right_eq : splitChild? row19941Orientation.signs box19941_29_gram449_left 0 0 1 11 (63077555366089) true = box19941_29_gram450_right := by decide +kernel

private def box19941_29_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram450_left.bind (run row19941Orientation.signs 8 0xb47575b475a474b1b7a174baa1b454b1))).map Grid.toRows)
private def box19941_29_gram451_run0 : Option (Grid 12) := box19941_29_gram451_run0Rows.map Grid.ofRows
private theorem box19941_29_gram451_run0_eq : (box19941_29_gram450_left.bind (run row19941Orientation.signs 8 0xb47575b475a474b1b7a174baa1b454b1)) = box19941_29_gram451_run0 := by decide +kernel

private theorem box19941_29_gram451_run : box19941_29_gram450_left.bind (run row19941Orientation.signs 8 0xb47575b475a474b1b7a174baa1b454b1) = box19941_29_gram451_run0 :=
  box19941_29_gram451_run0_eq

def box19941_29_gram451 : Tree 12 := .close 8 0xb47575b475a474b1b7a174baa1b454b1
private theorem box19941_29_gram451_checked : box19941_29_gram451.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram450_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram451_run (by decide +kernel)

private def box19941_29_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram450_right.bind (run row19941Orientation.signs 6 0xa7b1b7a1b74174baa1b4b731))).map Grid.toRows)
private def box19941_29_gram452_run0 : Option (Grid 12) := box19941_29_gram452_run0Rows.map Grid.ofRows
private theorem box19941_29_gram452_run0_eq : (box19941_29_gram450_right.bind (run row19941Orientation.signs 6 0xa7b1b7a1b74174baa1b4b731)) = box19941_29_gram452_run0 := by decide +kernel

private theorem box19941_29_gram452_run : box19941_29_gram450_right.bind (run row19941Orientation.signs 6 0xa7b1b7a1b74174baa1b4b731) = box19941_29_gram452_run0 :=
  box19941_29_gram452_run0_eq

def box19941_29_gram452 : Tree 12 := .close 6 0xa7b1b7a1b74174baa1b4b731
private theorem box19941_29_gram452_checked : box19941_29_gram452.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram450_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram452_run (by decide +kernel)

def box19941_29_gram450 : Tree 12 := .split 0 0x0 1 11 (63077555366089) box19941_29_gram451 box19941_29_gram452
private theorem box19941_29_gram450_checked : box19941_29_gram450.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram449_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram450_run box19941_29_gram450_left_eq box19941_29_gram450_right_eq box19941_29_gram451_checked box19941_29_gram452_checked

private def box19941_29_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram449_right.bind (run row19941Orientation.signs 2 0x74baa1b4))).map Grid.toRows)
private def box19941_29_gram453_run0 : Option (Grid 12) := box19941_29_gram453_run0Rows.map Grid.ofRows
private theorem box19941_29_gram453_run0_eq : (box19941_29_gram449_right.bind (run row19941Orientation.signs 2 0x74baa1b4)) = box19941_29_gram453_run0 := by decide +kernel

private theorem box19941_29_gram453_run : box19941_29_gram449_right.bind (run row19941Orientation.signs 2 0x74baa1b4) = box19941_29_gram453_run0 :=
  box19941_29_gram453_run0_eq

private def box19941_29_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram453_run0 0 0 1 11 (63077555366089) false).map Grid.toRows)
private def box19941_29_gram453_left : Option (Grid 12) := box19941_29_gram453_leftRows.map Grid.ofRows
private theorem box19941_29_gram453_left_eq : splitChild? row19941Orientation.signs box19941_29_gram453_run0 0 0 1 11 (63077555366089) false = box19941_29_gram453_left := by decide +kernel

private def box19941_29_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram453_run0 0 0 1 11 (63077555366089) true).map Grid.toRows)
private def box19941_29_gram453_right : Option (Grid 12) := box19941_29_gram453_rightRows.map Grid.ofRows
private theorem box19941_29_gram453_right_eq : splitChild? row19941Orientation.signs box19941_29_gram453_run0 0 0 1 11 (63077555366089) true = box19941_29_gram453_right := by decide +kernel

private def box19941_29_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram453_left.bind (run row19941Orientation.signs 5 0xb47575b475b354b1b7a1))).map Grid.toRows)
private def box19941_29_gram454_run0 : Option (Grid 12) := box19941_29_gram454_run0Rows.map Grid.ofRows
private theorem box19941_29_gram454_run0_eq : (box19941_29_gram453_left.bind (run row19941Orientation.signs 5 0xb47575b475b354b1b7a1)) = box19941_29_gram454_run0 := by decide +kernel

private theorem box19941_29_gram454_run : box19941_29_gram453_left.bind (run row19941Orientation.signs 5 0xb47575b475b354b1b7a1) = box19941_29_gram454_run0 :=
  box19941_29_gram454_run0_eq

def box19941_29_gram454 : Tree 12 := .close 5 0xb47575b475b354b1b7a1
private theorem box19941_29_gram454_checked : box19941_29_gram454.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram453_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram454_run (by decide +kernel)

private def box19941_29_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram453_right.bind (run row19941Orientation.signs 4 0xa7b1b7a1b741b731))).map Grid.toRows)
private def box19941_29_gram455_run0 : Option (Grid 12) := box19941_29_gram455_run0Rows.map Grid.ofRows
private theorem box19941_29_gram455_run0_eq : (box19941_29_gram453_right.bind (run row19941Orientation.signs 4 0xa7b1b7a1b741b731)) = box19941_29_gram455_run0 := by decide +kernel

private theorem box19941_29_gram455_run : box19941_29_gram453_right.bind (run row19941Orientation.signs 4 0xa7b1b7a1b741b731) = box19941_29_gram455_run0 :=
  box19941_29_gram455_run0_eq

def box19941_29_gram455 : Tree 12 := .close 4 0xa7b1b7a1b741b731
private theorem box19941_29_gram455_checked : box19941_29_gram455.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram453_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram455_run (by decide +kernel)

def box19941_29_gram453 : Tree 12 := .split 2 0x74baa1b4 1 11 (63077555366089) box19941_29_gram454 box19941_29_gram455
private theorem box19941_29_gram453_checked : box19941_29_gram453.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram449_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram453_run box19941_29_gram453_left_eq box19941_29_gram453_right_eq box19941_29_gram454_checked box19941_29_gram455_checked

def box19941_29_gram449 : Tree 12 := .split 1 0xb731 4 11 (141828560338006) box19941_29_gram450 box19941_29_gram453
private theorem box19941_29_gram449_checked : box19941_29_gram449.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram448_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram449_run box19941_29_gram449_left_eq box19941_29_gram449_right_eq box19941_29_gram450_checked box19941_29_gram453_checked

private def box19941_29_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram448_right.bind (run row19941Orientation.signs 5 0xb051b0315031b08353b1))).map Grid.toRows)
private def box19941_29_gram456_run0 : Option (Grid 12) := box19941_29_gram456_run0Rows.map Grid.ofRows
private theorem box19941_29_gram456_run0_eq : (box19941_29_gram448_right.bind (run row19941Orientation.signs 5 0xb051b0315031b08353b1)) = box19941_29_gram456_run0 := by decide +kernel

private theorem box19941_29_gram456_run : box19941_29_gram448_right.bind (run row19941Orientation.signs 5 0xb051b0315031b08353b1) = box19941_29_gram456_run0 :=
  box19941_29_gram456_run0_eq

def box19941_29_gram456 : Tree 12 := .close 5 0xb051b0315031b08353b1
private theorem box19941_29_gram456_checked : box19941_29_gram456.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram448_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram456_run (by decide +kernel)

def box19941_29_gram448 : Tree 12 := .split 0 0x0 3 11 (-96827986068340) box19941_29_gram449 box19941_29_gram456
private theorem box19941_29_gram448_checked : box19941_29_gram448.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram440_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram448_run box19941_29_gram448_left_eq box19941_29_gram448_right_eq box19941_29_gram449_checked box19941_29_gram456_checked

def box19941_29_gram440 : Tree 12 := .split 0 0x0 1 11 (51827411798673) box19941_29_gram441 box19941_29_gram448
private theorem box19941_29_gram440_checked : box19941_29_gram440.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram439_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram440_run box19941_29_gram440_left_eq box19941_29_gram440_right_eq box19941_29_gram441_checked box19941_29_gram448_checked

private def box19941_29_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram439_right.bind (run row19941Orientation.signs 32 0x9073974174bab498b7a4b984b784745174ba84b975a9a597b795a9b4a5b4b7a4b9849753745184b975a9b498a597a9b4a5b4b9849753756184b9b498b98461536152653284b96395b984653284b96395b9846532954184b96398b98454b1934174ba84b943b891b4b9a4b1a4))).map Grid.toRows)
private def box19941_29_gram457_run0 : Option (Grid 12) := box19941_29_gram457_run0Rows.map Grid.ofRows
private theorem box19941_29_gram457_run0_eq : (box19941_29_gram439_right.bind (run row19941Orientation.signs 32 0x9073974174bab498b7a4b984b784745174ba84b975a9a597b795a9b4a5b4b7a4b9849753745184b975a9b498a597a9b4a5b4b9849753756184b9b498b98461536152653284b96395b984653284b96395b9846532954184b96398b98454b1934174ba84b943b891b4b9a4b1a4)) = box19941_29_gram457_run0 := by decide +kernel

private def box19941_29_gram457_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram457_run0.bind (run row19941Orientation.signs 22 0x9073974174bab498b7a4b984b784745174ba84b975a9a597b795a9b4a5b4b7a4b9849753745184b975a9b498))).map Grid.toRows)
private def box19941_29_gram457_run32 : Option (Grid 12) := box19941_29_gram457_run32Rows.map Grid.ofRows
private theorem box19941_29_gram457_run32_eq : (box19941_29_gram457_run0.bind (run row19941Orientation.signs 22 0x9073974174bab498b7a4b984b784745174ba84b975a9a597b795a9b4a5b4b7a4b9849753745184b975a9b498)) = box19941_29_gram457_run32 := by decide +kernel

private theorem box19941_29_gram457_run : box19941_29_gram439_right.bind (run row19941Orientation.signs 54 0x9073974174bab498b7a4b984b784745174ba84b975a9a597b795a9b4a5b4b7a4b9849753745184b975a9b498a597a9b4a5b4b9849753756184b9b498b98461536152653284b96395b984653284b96395b9846532954184b96398b98454b1934174ba84b943b891b4b9a4b1a4) = box19941_29_gram457_run32 :=
  run_from_eq row19941Orientation.signs 32 22 0x9073974174bab498b7a4b984b784745174ba84b975a9a597b795a9b4a5b4b7a4b9849753745184b975a9b498a597a9b4a5b4b9849753756184b9b498b98461536152653284b96395b984653284b96395b9846532954184b96398b98454b1934174ba84b943b891b4b9a4b1a4 box19941_29_gram457_run0_eq (box19941_29_gram457_run32_eq)

def box19941_29_gram457 : Tree 12 := .close 54 0x9073974174bab498b7a4b984b784745174ba84b975a9a597b795a9b4a5b4b7a4b9849753745184b975a9b498a597a9b4a5b4b9849753756184b9b498b98461536152653284b96395b984653284b96395b9846532954184b96398b98454b1934174ba84b943b891b4b9a4b1a4
private theorem box19941_29_gram457_checked : box19941_29_gram457.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram439_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram457_run (by decide +kernel)

def box19941_29_gram439 : Tree 12 := .split 0 0x0 4 11 (164328847472839) box19941_29_gram440 box19941_29_gram457
private theorem box19941_29_gram439_checked : box19941_29_gram439.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram438_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram439_run box19941_29_gram439_left_eq box19941_29_gram439_right_eq box19941_29_gram440_checked box19941_29_gram457_checked

private def box19941_29_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram438_right.bind (run row19941Orientation.signs 3 0x52b3b253b231))).map Grid.toRows)
private def box19941_29_gram458_run0 : Option (Grid 12) := box19941_29_gram458_run0Rows.map Grid.ofRows
private theorem box19941_29_gram458_run0_eq : (box19941_29_gram438_right.bind (run row19941Orientation.signs 3 0x52b3b253b231)) = box19941_29_gram458_run0 := by decide +kernel

private theorem box19941_29_gram458_run : box19941_29_gram438_right.bind (run row19941Orientation.signs 3 0x52b3b253b231) = box19941_29_gram458_run0 :=
  box19941_29_gram458_run0_eq

def box19941_29_gram458 : Tree 12 := .close 3 0x52b3b253b231
private theorem box19941_29_gram458_checked : box19941_29_gram458.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram438_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram458_run (by decide +kernel)

def box19941_29_gram438 : Tree 12 := .split 0 0x0 3 11 (-74327698933507) box19941_29_gram439 box19941_29_gram458
private theorem box19941_29_gram438_checked : box19941_29_gram438.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram437_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram438_run box19941_29_gram438_left_eq box19941_29_gram438_right_eq box19941_29_gram439_checked box19941_29_gram458_checked

private def box19941_29_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram437_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_29_gram459_run0 : Option (Grid 12) := box19941_29_gram459_run0Rows.map Grid.ofRows
private theorem box19941_29_gram459_run0_eq : (box19941_29_gram437_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_29_gram459_run0 := by decide +kernel

private theorem box19941_29_gram459_run : box19941_29_gram437_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_29_gram459_run0 :=
  box19941_29_gram459_run0_eq

private def box19941_29_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram459_run0 0 0 3 11 (-74327698933507) false).map Grid.toRows)
private def box19941_29_gram459_left : Option (Grid 12) := box19941_29_gram459_leftRows.map Grid.ofRows
private theorem box19941_29_gram459_left_eq : splitChild? row19941Orientation.signs box19941_29_gram459_run0 0 0 3 11 (-74327698933507) false = box19941_29_gram459_left := by decide +kernel

private def box19941_29_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram459_run0 0 0 3 11 (-74327698933507) true).map Grid.toRows)
private def box19941_29_gram459_right : Option (Grid 12) := box19941_29_gram459_rightRows.map Grid.ofRows
private theorem box19941_29_gram459_right_eq : splitChild? row19941Orientation.signs box19941_29_gram459_run0 0 0 3 11 (-74327698933507) true = box19941_29_gram459_right := by decide +kernel

private theorem box19941_29_gram460_run : box19941_29_gram459_left.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram459_left :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram459_left

private def box19941_29_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram459_left 0 0 4 11 (164328847472839) false).map Grid.toRows)
private def box19941_29_gram460_left : Option (Grid 12) := box19941_29_gram460_leftRows.map Grid.ofRows
private theorem box19941_29_gram460_left_eq : splitChild? row19941Orientation.signs box19941_29_gram459_left 0 0 4 11 (164328847472839) false = box19941_29_gram460_left := by decide +kernel

private def box19941_29_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram459_left 0 0 4 11 (164328847472839) true).map Grid.toRows)
private def box19941_29_gram460_right : Option (Grid 12) := box19941_29_gram460_rightRows.map Grid.ofRows
private theorem box19941_29_gram460_right_eq : splitChild? row19941Orientation.signs box19941_29_gram459_left 0 0 4 11 (164328847472839) true = box19941_29_gram460_right := by decide +kernel

private theorem box19941_29_gram461_run : box19941_29_gram460_left.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram460_left :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram460_left

private def box19941_29_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram460_left 0 0 1 11 (96827986068339) false).map Grid.toRows)
private def box19941_29_gram461_left : Option (Grid 12) := box19941_29_gram461_leftRows.map Grid.ofRows
private theorem box19941_29_gram461_left_eq : splitChild? row19941Orientation.signs box19941_29_gram460_left 0 0 1 11 (96827986068339) false = box19941_29_gram461_left := by decide +kernel

private def box19941_29_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram460_left 0 0 1 11 (96827986068339) true).map Grid.toRows)
private def box19941_29_gram461_right : Option (Grid 12) := box19941_29_gram461_rightRows.map Grid.ofRows
private theorem box19941_29_gram461_right_eq : splitChild? row19941Orientation.signs box19941_29_gram460_left 0 0 1 11 (96827986068339) true = box19941_29_gram461_right := by decide +kernel

private def box19941_29_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram461_left.bind (run row19941Orientation.signs 2 0xa1b4b051))).map Grid.toRows)
private def box19941_29_gram462_run0 : Option (Grid 12) := box19941_29_gram462_run0Rows.map Grid.ofRows
private theorem box19941_29_gram462_run0_eq : (box19941_29_gram461_left.bind (run row19941Orientation.signs 2 0xa1b4b051)) = box19941_29_gram462_run0 := by decide +kernel

private theorem box19941_29_gram462_run : box19941_29_gram461_left.bind (run row19941Orientation.signs 2 0xa1b4b051) = box19941_29_gram462_run0 :=
  box19941_29_gram462_run0_eq

private def box19941_29_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram462_run0 0 0 3 11 (-96827986068340) false).map Grid.toRows)
private def box19941_29_gram462_left : Option (Grid 12) := box19941_29_gram462_leftRows.map Grid.ofRows
private theorem box19941_29_gram462_left_eq : splitChild? row19941Orientation.signs box19941_29_gram462_run0 0 0 3 11 (-96827986068340) false = box19941_29_gram462_left := by decide +kernel

private def box19941_29_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram462_run0 0 0 3 11 (-96827986068340) true).map Grid.toRows)
private def box19941_29_gram462_right : Option (Grid 12) := box19941_29_gram462_rightRows.map Grid.ofRows
private theorem box19941_29_gram462_right_eq : splitChild? row19941Orientation.signs box19941_29_gram462_run0 0 0 3 11 (-96827986068340) true = box19941_29_gram462_right := by decide +kernel

private def box19941_29_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram462_left.bind (run row19941Orientation.signs 9 0xb17474b1b47174ba71bab7a1b74174bab731))).map Grid.toRows)
private def box19941_29_gram463_run0 : Option (Grid 12) := box19941_29_gram463_run0Rows.map Grid.ofRows
private theorem box19941_29_gram463_run0_eq : (box19941_29_gram462_left.bind (run row19941Orientation.signs 9 0xb17474b1b47174ba71bab7a1b74174bab731)) = box19941_29_gram463_run0 := by decide +kernel

private theorem box19941_29_gram463_run : box19941_29_gram462_left.bind (run row19941Orientation.signs 9 0xb17474b1b47174ba71bab7a1b74174bab731) = box19941_29_gram463_run0 :=
  box19941_29_gram463_run0_eq

def box19941_29_gram463 : Tree 12 := .close 9 0xb17474b1b47174ba71bab7a1b74174bab731
private theorem box19941_29_gram463_checked : box19941_29_gram463.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram462_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram463_run (by decide +kernel)

private def box19941_29_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram462_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
private def box19941_29_gram464_run0 : Option (Grid 12) := box19941_29_gram464_run0Rows.map Grid.ofRows
private theorem box19941_29_gram464_run0_eq : (box19941_29_gram462_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_29_gram464_run0 := by decide +kernel

private theorem box19941_29_gram464_run : box19941_29_gram462_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_29_gram464_run0 :=
  box19941_29_gram464_run0_eq

private def box19941_29_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram464_run0 0 0 4 11 (141828560338006) false).map Grid.toRows)
private def box19941_29_gram464_left : Option (Grid 12) := box19941_29_gram464_leftRows.map Grid.ofRows
private theorem box19941_29_gram464_left_eq : splitChild? row19941Orientation.signs box19941_29_gram464_run0 0 0 4 11 (141828560338006) false = box19941_29_gram464_left := by decide +kernel

private def box19941_29_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram464_run0 0 0 4 11 (141828560338006) true).map Grid.toRows)
private def box19941_29_gram464_right : Option (Grid 12) := box19941_29_gram464_rightRows.map Grid.ofRows
private theorem box19941_29_gram464_right_eq : splitChild? row19941Orientation.signs box19941_29_gram464_run0 0 0 4 11 (141828560338006) true = box19941_29_gram464_right := by decide +kernel

private theorem box19941_29_gram465_run : box19941_29_gram464_left.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram464_left :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram464_left

private def box19941_29_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram464_left 0 0 1 11 (85577842500922) false).map Grid.toRows)
private def box19941_29_gram465_left : Option (Grid 12) := box19941_29_gram465_leftRows.map Grid.ofRows
private theorem box19941_29_gram465_left_eq : splitChild? row19941Orientation.signs box19941_29_gram464_left 0 0 1 11 (85577842500922) false = box19941_29_gram465_left := by decide +kernel

private def box19941_29_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram464_left 0 0 1 11 (85577842500922) true).map Grid.toRows)
private def box19941_29_gram465_right : Option (Grid 12) := box19941_29_gram465_rightRows.map Grid.ofRows
private theorem box19941_29_gram465_right_eq : splitChild? row19941Orientation.signs box19941_29_gram464_left 0 0 1 11 (85577842500922) true = box19941_29_gram465_right := by decide +kernel

private def box19941_29_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram465_left.bind (run row19941Orientation.signs 2 0x30b1b031))).map Grid.toRows)
private def box19941_29_gram466_run0 : Option (Grid 12) := box19941_29_gram466_run0Rows.map Grid.ofRows
private theorem box19941_29_gram466_run0_eq : (box19941_29_gram465_left.bind (run row19941Orientation.signs 2 0x30b1b031)) = box19941_29_gram466_run0 := by decide +kernel

private theorem box19941_29_gram466_run : box19941_29_gram465_left.bind (run row19941Orientation.signs 2 0x30b1b031) = box19941_29_gram466_run0 :=
  box19941_29_gram466_run0_eq

def box19941_29_gram466 : Tree 12 := .close 2 0x30b1b031
private theorem box19941_29_gram466_checked : box19941_29_gram466.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram465_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram466_run (by decide +kernel)

private def box19941_29_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram465_right.bind (run row19941Orientation.signs 8 0xb251b2312130321021b5b25353b1b251))).map Grid.toRows)
private def box19941_29_gram467_run0 : Option (Grid 12) := box19941_29_gram467_run0Rows.map Grid.ofRows
private theorem box19941_29_gram467_run0_eq : (box19941_29_gram465_right.bind (run row19941Orientation.signs 8 0xb251b2312130321021b5b25353b1b251)) = box19941_29_gram467_run0 := by decide +kernel

private theorem box19941_29_gram467_run : box19941_29_gram465_right.bind (run row19941Orientation.signs 8 0xb251b2312130321021b5b25353b1b251) = box19941_29_gram467_run0 :=
  box19941_29_gram467_run0_eq

def box19941_29_gram467 : Tree 12 := .close 8 0xb251b2312130321021b5b25353b1b251
private theorem box19941_29_gram467_checked : box19941_29_gram467.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram465_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram467_run (by decide +kernel)

def box19941_29_gram465 : Tree 12 := .split 0 0x0 1 11 (85577842500922) box19941_29_gram466 box19941_29_gram467
private theorem box19941_29_gram465_checked : box19941_29_gram465.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram464_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram465_run box19941_29_gram465_left_eq box19941_29_gram465_right_eq box19941_29_gram466_checked box19941_29_gram467_checked

private theorem box19941_29_gram468_run : box19941_29_gram464_right.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram464_right :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram464_right

private def box19941_29_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram464_right 0 0 1 11 (85577842500922) false).map Grid.toRows)
private def box19941_29_gram468_left : Option (Grid 12) := box19941_29_gram468_leftRows.map Grid.ofRows
private theorem box19941_29_gram468_left_eq : splitChild? row19941Orientation.signs box19941_29_gram464_right 0 0 1 11 (85577842500922) false = box19941_29_gram468_left := by decide +kernel

private def box19941_29_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram464_right 0 0 1 11 (85577842500922) true).map Grid.toRows)
private def box19941_29_gram468_right : Option (Grid 12) := box19941_29_gram468_rightRows.map Grid.ofRows
private theorem box19941_29_gram468_right_eq : splitChild? row19941Orientation.signs box19941_29_gram464_right 0 0 1 11 (85577842500922) true = box19941_29_gram468_right := by decide +kernel

private def box19941_29_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram468_left.bind (run row19941Orientation.signs 2 0x30b1b031))).map Grid.toRows)
private def box19941_29_gram469_run0 : Option (Grid 12) := box19941_29_gram469_run0Rows.map Grid.ofRows
private theorem box19941_29_gram469_run0_eq : (box19941_29_gram468_left.bind (run row19941Orientation.signs 2 0x30b1b031)) = box19941_29_gram469_run0 := by decide +kernel

private theorem box19941_29_gram469_run : box19941_29_gram468_left.bind (run row19941Orientation.signs 2 0x30b1b031) = box19941_29_gram469_run0 :=
  box19941_29_gram469_run0_eq

def box19941_29_gram469 : Tree 12 := .close 2 0x30b1b031
private theorem box19941_29_gram469_checked : box19941_29_gram469.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram468_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram469_run (by decide +kernel)

private def box19941_29_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram468_right.bind (run row19941Orientation.signs 8 0xb251b2312130321021b5b25353b1b251))).map Grid.toRows)
private def box19941_29_gram470_run0 : Option (Grid 12) := box19941_29_gram470_run0Rows.map Grid.ofRows
private theorem box19941_29_gram470_run0_eq : (box19941_29_gram468_right.bind (run row19941Orientation.signs 8 0xb251b2312130321021b5b25353b1b251)) = box19941_29_gram470_run0 := by decide +kernel

private theorem box19941_29_gram470_run : box19941_29_gram468_right.bind (run row19941Orientation.signs 8 0xb251b2312130321021b5b25353b1b251) = box19941_29_gram470_run0 :=
  box19941_29_gram470_run0_eq

def box19941_29_gram470 : Tree 12 := .close 8 0xb251b2312130321021b5b25353b1b251
private theorem box19941_29_gram470_checked : box19941_29_gram470.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram468_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram470_run (by decide +kernel)

def box19941_29_gram468 : Tree 12 := .split 0 0x0 1 11 (85577842500922) box19941_29_gram469 box19941_29_gram470
private theorem box19941_29_gram468_checked : box19941_29_gram468.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram464_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram468_run box19941_29_gram468_left_eq box19941_29_gram468_right_eq box19941_29_gram469_checked box19941_29_gram470_checked

def box19941_29_gram464 : Tree 12 := .split 1 0xb083 4 11 (141828560338006) box19941_29_gram465 box19941_29_gram468
private theorem box19941_29_gram464_checked : box19941_29_gram464.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram462_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram464_run box19941_29_gram464_left_eq box19941_29_gram464_right_eq box19941_29_gram465_checked box19941_29_gram468_checked

def box19941_29_gram462 : Tree 12 := .split 2 0xa1b4b051 3 11 (-96827986068340) box19941_29_gram463 box19941_29_gram464
private theorem box19941_29_gram462_checked : box19941_29_gram462.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram461_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram462_run box19941_29_gram462_left_eq box19941_29_gram462_right_eq box19941_29_gram463_checked box19941_29_gram464_checked

private def box19941_29_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram461_right.bind (run row19941Orientation.signs 32 0xb162b2919261b2512130321021969174615265326391973161b9b6a7a67491746152653264b192b1b69163919731b97491746153615265326571b741754174ba93b863b8b6a764a797b4b974a674b671b74174bab74174bab74174ba54b1b251b731))).map Grid.toRows)
private def box19941_29_gram471_run0 : Option (Grid 12) := box19941_29_gram471_run0Rows.map Grid.ofRows
private theorem box19941_29_gram471_run0_eq : (box19941_29_gram461_right.bind (run row19941Orientation.signs 32 0xb162b2919261b2512130321021969174615265326391973161b9b6a7a67491746152653264b192b1b69163919731b97491746153615265326571b741754174ba93b863b8b6a764a797b4b974a674b671b74174bab74174bab74174ba54b1b251b731)) = box19941_29_gram471_run0 := by decide +kernel

private def box19941_29_gram471_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram471_run0.bind (run row19941Orientation.signs 17 0xb162b2919261b2512130321021969174615265326391973161b9b6a7a67491746152))).map Grid.toRows)
private def box19941_29_gram471_run32 : Option (Grid 12) := box19941_29_gram471_run32Rows.map Grid.ofRows
private theorem box19941_29_gram471_run32_eq : (box19941_29_gram471_run0.bind (run row19941Orientation.signs 17 0xb162b2919261b2512130321021969174615265326391973161b9b6a7a67491746152)) = box19941_29_gram471_run32 := by decide +kernel

private theorem box19941_29_gram471_run : box19941_29_gram461_right.bind (run row19941Orientation.signs 49 0xb162b2919261b2512130321021969174615265326391973161b9b6a7a67491746152653264b192b1b69163919731b97491746153615265326571b741754174ba93b863b8b6a764a797b4b974a674b671b74174bab74174bab74174ba54b1b251b731) = box19941_29_gram471_run32 :=
  run_from_eq row19941Orientation.signs 32 17 0xb162b2919261b2512130321021969174615265326391973161b9b6a7a67491746152653264b192b1b69163919731b97491746153615265326571b741754174ba93b863b8b6a764a797b4b974a674b671b74174bab74174bab74174ba54b1b251b731 box19941_29_gram471_run0_eq (box19941_29_gram471_run32_eq)

def box19941_29_gram471 : Tree 12 := .close 49 0xb162b2919261b2512130321021969174615265326391973161b9b6a7a67491746152653264b192b1b69163919731b97491746153615265326571b741754174ba93b863b8b6a764a797b4b974a674b671b74174bab74174bab74174ba54b1b251b731
private theorem box19941_29_gram471_checked : box19941_29_gram471.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram461_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram471_run (by decide +kernel)

def box19941_29_gram461 : Tree 12 := .split 0 0x0 1 11 (96827986068339) box19941_29_gram462 box19941_29_gram471
private theorem box19941_29_gram461_checked : box19941_29_gram461.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram460_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram461_run box19941_29_gram461_left_eq box19941_29_gram461_right_eq box19941_29_gram462_checked box19941_29_gram471_checked

private def box19941_29_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram460_right.bind (run row19941Orientation.signs 23 0x84b9b498b98484b9b498b98484b9b498b98484b9b498b98484b9b98484b9b98484b9b98484b9b98484b9b98484b0))).map Grid.toRows)
private def box19941_29_gram472_run0 : Option (Grid 12) := box19941_29_gram472_run0Rows.map Grid.ofRows
private theorem box19941_29_gram472_run0_eq : (box19941_29_gram460_right.bind (run row19941Orientation.signs 23 0x84b9b498b98484b9b498b98484b9b498b98484b9b498b98484b9b98484b9b98484b9b98484b9b98484b9b98484b0)) = box19941_29_gram472_run0 := by decide +kernel

private theorem box19941_29_gram472_run : box19941_29_gram460_right.bind (run row19941Orientation.signs 23 0x84b9b498b98484b9b498b98484b9b498b98484b9b498b98484b9b98484b9b98484b9b98484b9b98484b9b98484b0) = box19941_29_gram472_run0 :=
  box19941_29_gram472_run0_eq

private def box19941_29_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram472_run0 0 0 1 11 (96827986068339) false).map Grid.toRows)
private def box19941_29_gram472_left : Option (Grid 12) := box19941_29_gram472_leftRows.map Grid.ofRows
private theorem box19941_29_gram472_left_eq : splitChild? row19941Orientation.signs box19941_29_gram472_run0 0 0 1 11 (96827986068339) false = box19941_29_gram472_left := by decide +kernel

private def box19941_29_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram472_run0 0 0 1 11 (96827986068339) true).map Grid.toRows)
private def box19941_29_gram472_right : Option (Grid 12) := box19941_29_gram472_rightRows.map Grid.ofRows
private theorem box19941_29_gram472_right_eq : splitChild? row19941Orientation.signs box19941_29_gram472_run0 0 0 1 11 (96827986068339) true = box19941_29_gram472_right := by decide +kernel

private def box19941_29_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram472_left.bind (run row19941Orientation.signs 15 0xb498b98484b9b498b98484b9b498b98484b9b498b98484b9b49891b4b984))).map Grid.toRows)
private def box19941_29_gram473_run0 : Option (Grid 12) := box19941_29_gram473_run0Rows.map Grid.ofRows
private theorem box19941_29_gram473_run0_eq : (box19941_29_gram472_left.bind (run row19941Orientation.signs 15 0xb498b98484b9b498b98484b9b498b98484b9b498b98484b9b49891b4b984)) = box19941_29_gram473_run0 := by decide +kernel

private theorem box19941_29_gram473_run : box19941_29_gram472_left.bind (run row19941Orientation.signs 15 0xb498b98484b9b498b98484b9b498b98484b9b498b98484b9b49891b4b984) = box19941_29_gram473_run0 :=
  box19941_29_gram473_run0_eq

private def box19941_29_gram473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram473_run0 0 0 3 11 (-96827986068340) false).map Grid.toRows)
private def box19941_29_gram473_left : Option (Grid 12) := box19941_29_gram473_leftRows.map Grid.ofRows
private theorem box19941_29_gram473_left_eq : splitChild? row19941Orientation.signs box19941_29_gram473_run0 0 0 3 11 (-96827986068340) false = box19941_29_gram473_left := by decide +kernel

private def box19941_29_gram473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram473_run0 0 0 3 11 (-96827986068340) true).map Grid.toRows)
private def box19941_29_gram473_right : Option (Grid 12) := box19941_29_gram473_rightRows.map Grid.ofRows
private theorem box19941_29_gram473_right_eq : splitChild? row19941Orientation.signs box19941_29_gram473_run0 0 0 3 11 (-96827986068340) true = box19941_29_gram473_right := by decide +kernel

private def box19941_29_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram473_left.bind (run row19941Orientation.signs 9 0x97b1b7a1b741974174ba71ba74b9a1b4b731))).map Grid.toRows)
private def box19941_29_gram474_run0 : Option (Grid 12) := box19941_29_gram474_run0Rows.map Grid.ofRows
private theorem box19941_29_gram474_run0_eq : (box19941_29_gram473_left.bind (run row19941Orientation.signs 9 0x97b1b7a1b741974174ba71ba74b9a1b4b731)) = box19941_29_gram474_run0 := by decide +kernel

private theorem box19941_29_gram474_run : box19941_29_gram473_left.bind (run row19941Orientation.signs 9 0x97b1b7a1b741974174ba71ba74b9a1b4b731) = box19941_29_gram474_run0 :=
  box19941_29_gram474_run0_eq

def box19941_29_gram474 : Tree 12 := .close 9 0x97b1b7a1b741974174ba71ba74b9a1b4b731
private theorem box19941_29_gram474_checked : box19941_29_gram474.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram473_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram474_run (by decide +kernel)

private def box19941_29_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram473_right.bind (run row19941Orientation.signs 3 0x9063934143b8))).map Grid.toRows)
private def box19941_29_gram475_run0 : Option (Grid 12) := box19941_29_gram475_run0Rows.map Grid.ofRows
private theorem box19941_29_gram475_run0_eq : (box19941_29_gram473_right.bind (run row19941Orientation.signs 3 0x9063934143b8)) = box19941_29_gram475_run0 := by decide +kernel

private theorem box19941_29_gram475_run : box19941_29_gram473_right.bind (run row19941Orientation.signs 3 0x9063934143b8) = box19941_29_gram475_run0 :=
  box19941_29_gram475_run0_eq

def box19941_29_gram475 : Tree 12 := .close 3 0x9063934143b8
private theorem box19941_29_gram475_checked : box19941_29_gram475.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram473_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram475_run (by decide +kernel)

def box19941_29_gram473 : Tree 12 := .split 15 0xb498b98484b9b498b98484b9b498b98484b9b498b98484b9b49891b4b984 3 11 (-96827986068340) box19941_29_gram474 box19941_29_gram475
private theorem box19941_29_gram473_checked : box19941_29_gram473.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram472_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram473_run box19941_29_gram473_left_eq box19941_29_gram473_right_eq box19941_29_gram474_checked box19941_29_gram475_checked

private def box19941_29_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram472_right.bind (run row19941Orientation.signs 11 0xb974b7a1b741974174ba74b9b498a1b491b4b984b731))).map Grid.toRows)
private def box19941_29_gram476_run0 : Option (Grid 12) := box19941_29_gram476_run0Rows.map Grid.ofRows
private theorem box19941_29_gram476_run0_eq : (box19941_29_gram472_right.bind (run row19941Orientation.signs 11 0xb974b7a1b741974174ba74b9b498a1b491b4b984b731)) = box19941_29_gram476_run0 := by decide +kernel

private theorem box19941_29_gram476_run : box19941_29_gram472_right.bind (run row19941Orientation.signs 11 0xb974b7a1b741974174ba74b9b498a1b491b4b984b731) = box19941_29_gram476_run0 :=
  box19941_29_gram476_run0_eq

def box19941_29_gram476 : Tree 12 := .close 11 0xb974b7a1b741974174ba74b9b498a1b491b4b984b731
private theorem box19941_29_gram476_checked : box19941_29_gram476.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram472_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram476_run (by decide +kernel)

def box19941_29_gram472 : Tree 12 := .split 23 0x84b9b498b98484b9b498b98484b9b498b98484b9b498b98484b9b98484b9b98484b9b98484b9b98484b9b98484b0 1 11 (96827986068339) box19941_29_gram473 box19941_29_gram476
private theorem box19941_29_gram472_checked : box19941_29_gram472.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram460_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram472_run box19941_29_gram472_left_eq box19941_29_gram472_right_eq box19941_29_gram473_checked box19941_29_gram476_checked

def box19941_29_gram460 : Tree 12 := .split 0 0x0 4 11 (164328847472839) box19941_29_gram461 box19941_29_gram472
private theorem box19941_29_gram460_checked : box19941_29_gram460.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram459_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram460_run box19941_29_gram460_left_eq box19941_29_gram460_right_eq box19941_29_gram461_checked box19941_29_gram472_checked

private def box19941_29_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram459_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
private def box19941_29_gram477_run0 : Option (Grid 12) := box19941_29_gram477_run0Rows.map Grid.ofRows
private theorem box19941_29_gram477_run0_eq : (box19941_29_gram459_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_29_gram477_run0 := by decide +kernel

private theorem box19941_29_gram477_run : box19941_29_gram459_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_29_gram477_run0 :=
  box19941_29_gram477_run0_eq

private def box19941_29_gram477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram477_run0 0 0 4 11 (164328847472839) false).map Grid.toRows)
private def box19941_29_gram477_left : Option (Grid 12) := box19941_29_gram477_leftRows.map Grid.ofRows
private theorem box19941_29_gram477_left_eq : splitChild? row19941Orientation.signs box19941_29_gram477_run0 0 0 4 11 (164328847472839) false = box19941_29_gram477_left := by decide +kernel

private def box19941_29_gram477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram477_run0 0 0 4 11 (164328847472839) true).map Grid.toRows)
private def box19941_29_gram477_right : Option (Grid 12) := box19941_29_gram477_rightRows.map Grid.ofRows
private theorem box19941_29_gram477_right_eq : splitChild? row19941Orientation.signs box19941_29_gram477_run0 0 0 4 11 (164328847472839) true = box19941_29_gram477_right := by decide +kernel

private theorem box19941_29_gram478_run : box19941_29_gram477_left.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram477_left :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram477_left

private def box19941_29_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram477_left 0 0 1 11 (96827986068339) false).map Grid.toRows)
private def box19941_29_gram478_left : Option (Grid 12) := box19941_29_gram478_leftRows.map Grid.ofRows
private theorem box19941_29_gram478_left_eq : splitChild? row19941Orientation.signs box19941_29_gram477_left 0 0 1 11 (96827986068339) false = box19941_29_gram478_left := by decide +kernel

private def box19941_29_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram477_left 0 0 1 11 (96827986068339) true).map Grid.toRows)
private def box19941_29_gram478_right : Option (Grid 12) := box19941_29_gram478_rightRows.map Grid.ofRows
private theorem box19941_29_gram478_right_eq : splitChild? row19941Orientation.signs box19941_29_gram477_left 0 0 1 11 (96827986068339) true = box19941_29_gram478_right := by decide +kernel

private def box19941_29_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram478_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_29_gram479_run0 : Option (Grid 12) := box19941_29_gram479_run0Rows.map Grid.ofRows
private theorem box19941_29_gram479_run0_eq : (box19941_29_gram478_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_29_gram479_run0 := by decide +kernel

private theorem box19941_29_gram479_run : box19941_29_gram478_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_29_gram479_run0 :=
  box19941_29_gram479_run0_eq

def box19941_29_gram479 : Tree 12 := .close 1 0xb031
private theorem box19941_29_gram479_checked : box19941_29_gram479.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram478_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram479_run (by decide +kernel)

private def box19941_29_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram478_right.bind (run row19941Orientation.signs 15 0xb152b251b2312130321021b5b2535362653221306320321021b5b253b251))).map Grid.toRows)
private def box19941_29_gram480_run0 : Option (Grid 12) := box19941_29_gram480_run0Rows.map Grid.ofRows
private theorem box19941_29_gram480_run0_eq : (box19941_29_gram478_right.bind (run row19941Orientation.signs 15 0xb152b251b2312130321021b5b2535362653221306320321021b5b253b251)) = box19941_29_gram480_run0 := by decide +kernel

private theorem box19941_29_gram480_run : box19941_29_gram478_right.bind (run row19941Orientation.signs 15 0xb152b251b2312130321021b5b2535362653221306320321021b5b253b251) = box19941_29_gram480_run0 :=
  box19941_29_gram480_run0_eq

def box19941_29_gram480 : Tree 12 := .close 15 0xb152b251b2312130321021b5b2535362653221306320321021b5b253b251
private theorem box19941_29_gram480_checked : box19941_29_gram480.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram478_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram480_run (by decide +kernel)

def box19941_29_gram478 : Tree 12 := .split 0 0x0 1 11 (96827986068339) box19941_29_gram479 box19941_29_gram480
private theorem box19941_29_gram478_checked : box19941_29_gram478.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram477_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram478_run box19941_29_gram478_left_eq box19941_29_gram478_right_eq box19941_29_gram479_checked box19941_29_gram480_checked

private def box19941_29_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram477_right.bind (run row19941Orientation.signs 4 0x9063934143b891b4))).map Grid.toRows)
private def box19941_29_gram481_run0 : Option (Grid 12) := box19941_29_gram481_run0Rows.map Grid.ofRows
private theorem box19941_29_gram481_run0_eq : (box19941_29_gram477_right.bind (run row19941Orientation.signs 4 0x9063934143b891b4)) = box19941_29_gram481_run0 := by decide +kernel

private theorem box19941_29_gram481_run : box19941_29_gram477_right.bind (run row19941Orientation.signs 4 0x9063934143b891b4) = box19941_29_gram481_run0 :=
  box19941_29_gram481_run0_eq

def box19941_29_gram481 : Tree 12 := .close 4 0x9063934143b891b4
private theorem box19941_29_gram481_checked : box19941_29_gram481.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram477_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram481_run (by decide +kernel)

def box19941_29_gram477 : Tree 12 := .split 1 0xb083 4 11 (164328847472839) box19941_29_gram478 box19941_29_gram481
private theorem box19941_29_gram477_checked : box19941_29_gram477.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram459_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram477_run box19941_29_gram477_left_eq box19941_29_gram477_right_eq box19941_29_gram478_checked box19941_29_gram481_checked

def box19941_29_gram459 : Tree 12 := .split 1 0xb051 3 11 (-74327698933507) box19941_29_gram460 box19941_29_gram477
private theorem box19941_29_gram459_checked : box19941_29_gram459.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram437_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram459_run box19941_29_gram459_left_eq box19941_29_gram459_right_eq box19941_29_gram460_checked box19941_29_gram477_checked

def box19941_29_gram437 : Tree 12 := .split 0 0x0 1 11 (74327698933506) box19941_29_gram438 box19941_29_gram459
theorem box19941_29_gram437_checked : box19941_29_gram437.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram207_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram437_run box19941_29_gram437_left_eq box19941_29_gram437_right_eq box19941_29_gram438_checked box19941_29_gram459_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
