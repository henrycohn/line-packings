module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.Bounds

/-! # Gram checks for row 36653 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_14_gram562_run : box36653_14_gram561_left.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram561_left :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram561_left

private def box36653_14_gram562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram561_left 0 0 5 8 (-52726045636846) false).map Grid.toRows)
private def box36653_14_gram562_left : Option (Grid 11) := box36653_14_gram562_leftRows.map Grid.ofRows
private theorem box36653_14_gram562_left_eq : splitChild? row36653Orientation.signs box36653_14_gram561_left 0 0 5 8 (-52726045636846) false = box36653_14_gram562_left := by decide +kernel

private def box36653_14_gram562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram561_left 0 0 5 8 (-52726045636846) true).map Grid.toRows)
private def box36653_14_gram562_right : Option (Grid 11) := box36653_14_gram562_rightRows.map Grid.ofRows
private theorem box36653_14_gram562_right_eq : splitChild? row36653Orientation.signs box36653_14_gram561_left 0 0 5 8 (-52726045636846) true = box36653_14_gram562_right := by decide +kernel

private def box36653_14_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram562_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_14_gram563_run0 : Option (Grid 11) := box36653_14_gram563_run0Rows.map Grid.ofRows
private theorem box36653_14_gram563_run0_eq : (box36653_14_gram562_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_14_gram563_run0 := by decide +kernel

private theorem box36653_14_gram563_run : box36653_14_gram562_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_14_gram563_run0 :=
  box36653_14_gram563_run0_eq

private def box36653_14_gram563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram563_run0 0 0 0 5 (126695877778564) false).map Grid.toRows)
private def box36653_14_gram563_left : Option (Grid 11) := box36653_14_gram563_leftRows.map Grid.ofRows
private theorem box36653_14_gram563_left_eq : splitChild? row36653Orientation.signs box36653_14_gram563_run0 0 0 0 5 (126695877778564) false = box36653_14_gram563_left := by decide +kernel

private def box36653_14_gram563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram563_run0 0 0 0 5 (126695877778564) true).map Grid.toRows)
private def box36653_14_gram563_right : Option (Grid 11) := box36653_14_gram563_rightRows.map Grid.ofRows
private theorem box36653_14_gram563_right_eq : splitChild? row36653Orientation.signs box36653_14_gram563_run0 0 0 0 5 (126695877778564) true = box36653_14_gram563_right := by decide +kernel

private def box36653_14_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram563_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_14_gram564_run0 : Option (Grid 11) := box36653_14_gram564_run0Rows.map Grid.ofRows
private theorem box36653_14_gram564_run0_eq : (box36653_14_gram563_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_14_gram564_run0 := by decide +kernel

private theorem box36653_14_gram564_run : box36653_14_gram563_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_14_gram564_run0 :=
  box36653_14_gram564_run0_eq

private def box36653_14_gram564_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram564_run0 0 0 0 8 (126695877778564) false).map Grid.toRows)
private def box36653_14_gram564_left : Option (Grid 11) := box36653_14_gram564_leftRows.map Grid.ofRows
private theorem box36653_14_gram564_left_eq : splitChild? row36653Orientation.signs box36653_14_gram564_run0 0 0 0 8 (126695877778564) false = box36653_14_gram564_left := by decide +kernel

private def box36653_14_gram564_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram564_run0 0 0 0 8 (126695877778564) true).map Grid.toRows)
private def box36653_14_gram564_right : Option (Grid 11) := box36653_14_gram564_rightRows.map Grid.ofRows
private theorem box36653_14_gram564_right_eq : splitChild? row36653Orientation.signs box36653_14_gram564_run0 0 0 0 8 (126695877778564) true = box36653_14_gram564_right := by decide +kernel

private def box36653_14_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram564_left.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_14_gram565_run0 : Option (Grid 11) := box36653_14_gram565_run0Rows.map Grid.ofRows
private theorem box36653_14_gram565_run0_eq : (box36653_14_gram564_left.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_14_gram565_run0 := by decide +kernel

private theorem box36653_14_gram565_run : box36653_14_gram564_left.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_14_gram565_run0 :=
  box36653_14_gram565_run0_eq

private def box36653_14_gram565_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram565_run0 0 0 5 8 (-77382656350752) false).map Grid.toRows)
private def box36653_14_gram565_left : Option (Grid 11) := box36653_14_gram565_leftRows.map Grid.ofRows
private theorem box36653_14_gram565_left_eq : splitChild? row36653Orientation.signs box36653_14_gram565_run0 0 0 5 8 (-77382656350752) false = box36653_14_gram565_left := by decide +kernel

private def box36653_14_gram565_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram565_run0 0 0 5 8 (-77382656350752) true).map Grid.toRows)
private def box36653_14_gram565_right : Option (Grid 11) := box36653_14_gram565_rightRows.map Grid.ofRows
private theorem box36653_14_gram565_right_eq : splitChild? row36653Orientation.signs box36653_14_gram565_run0 0 0 5 8 (-77382656350752) true = box36653_14_gram565_right := by decide +kernel

private def box36653_14_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram565_left.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a052a28553808250))).map Grid.toRows)
private def box36653_14_gram566_run0 : Option (Grid 11) := box36653_14_gram566_run0Rows.map Grid.ofRows
private theorem box36653_14_gram566_run0_eq : (box36653_14_gram565_left.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a052a28553808250)) = box36653_14_gram566_run0 := by decide +kernel

private theorem box36653_14_gram566_run : box36653_14_gram565_left.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a052a28553808250) = box36653_14_gram566_run0 :=
  box36653_14_gram566_run0_eq

def box36653_14_gram566 : Tree 11 := .close 8 0x80a5a083a350a085a052a28553808250
private theorem box36653_14_gram566_checked : box36653_14_gram566.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram565_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram566_run (by decide +kernel)

private def box36653_14_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram565_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_14_gram567_run0 : Option (Grid 11) := box36653_14_gram567_run0Rows.map Grid.ofRows
private theorem box36653_14_gram567_run0_eq : (box36653_14_gram565_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_14_gram567_run0 := by decide +kernel

private theorem box36653_14_gram567_run : box36653_14_gram565_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_14_gram567_run0 :=
  box36653_14_gram567_run0_eq

def box36653_14_gram567 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_14_gram567_checked : box36653_14_gram567.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram565_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram567_run (by decide +kernel)

def box36653_14_gram565 : Tree 11 := .split 3 0x531031808150 5 8 (-77382656350752) box36653_14_gram566 box36653_14_gram567
private theorem box36653_14_gram565_checked : box36653_14_gram565.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram564_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram565_run box36653_14_gram565_left_eq box36653_14_gram565_right_eq box36653_14_gram566_checked box36653_14_gram567_checked

private def box36653_14_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram564_right.bind (run row36653Orientation.signs 2 0x53103180))).map Grid.toRows)
private def box36653_14_gram568_run0 : Option (Grid 11) := box36653_14_gram568_run0Rows.map Grid.ofRows
private theorem box36653_14_gram568_run0_eq : (box36653_14_gram564_right.bind (run row36653Orientation.signs 2 0x53103180)) = box36653_14_gram568_run0 := by decide +kernel

private theorem box36653_14_gram568_run : box36653_14_gram564_right.bind (run row36653Orientation.signs 2 0x53103180) = box36653_14_gram568_run0 :=
  box36653_14_gram568_run0_eq

private def box36653_14_gram568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram568_run0 0 0 5 8 (-77382656350752) false).map Grid.toRows)
private def box36653_14_gram568_left : Option (Grid 11) := box36653_14_gram568_leftRows.map Grid.ofRows
private theorem box36653_14_gram568_left_eq : splitChild? row36653Orientation.signs box36653_14_gram568_run0 0 0 5 8 (-77382656350752) false = box36653_14_gram568_left := by decide +kernel

private def box36653_14_gram568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram568_run0 0 0 5 8 (-77382656350752) true).map Grid.toRows)
private def box36653_14_gram568_right : Option (Grid 11) := box36653_14_gram568_rightRows.map Grid.ofRows
private theorem box36653_14_gram568_right_eq : splitChild? row36653Orientation.signs box36653_14_gram568_run0 0 0 5 8 (-77382656350752) true = box36653_14_gram568_right := by decide +kernel

private def box36653_14_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram568_left.bind (run row36653Orientation.signs 4 0x5310821031808150))).map Grid.toRows)
private def box36653_14_gram569_run0 : Option (Grid 11) := box36653_14_gram569_run0Rows.map Grid.ofRows
private theorem box36653_14_gram569_run0_eq : (box36653_14_gram568_left.bind (run row36653Orientation.signs 4 0x5310821031808150)) = box36653_14_gram569_run0 := by decide +kernel

private theorem box36653_14_gram569_run : box36653_14_gram568_left.bind (run row36653Orientation.signs 4 0x5310821031808150) = box36653_14_gram569_run0 :=
  box36653_14_gram569_run0_eq

private def box36653_14_gram569_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram569_run0 0 0 0 5 (114367572421611) false).map Grid.toRows)
private def box36653_14_gram569_left : Option (Grid 11) := box36653_14_gram569_leftRows.map Grid.ofRows
private theorem box36653_14_gram569_left_eq : splitChild? row36653Orientation.signs box36653_14_gram569_run0 0 0 0 5 (114367572421611) false = box36653_14_gram569_left := by decide +kernel

private def box36653_14_gram569_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram569_run0 0 0 0 5 (114367572421611) true).map Grid.toRows)
private def box36653_14_gram569_right : Option (Grid 11) := box36653_14_gram569_rightRows.map Grid.ofRows
private theorem box36653_14_gram569_right_eq : splitChild? row36653Orientation.signs box36653_14_gram569_run0 0 0 0 5 (114367572421611) true = box36653_14_gram569_right := by decide +kernel

private def box36653_14_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram569_left.bind (run row36653Orientation.signs 8 0x853053a8a321a285a1855380318081502150))).map Grid.toRows)
private def box36653_14_gram570_run0 : Option (Grid 11) := box36653_14_gram570_run0Rows.map Grid.ofRows
private theorem box36653_14_gram570_run0_eq : (box36653_14_gram569_left.bind (run row36653Orientation.signs 8 0x853053a8a321a285a1855380318081502150)) = box36653_14_gram570_run0 := by decide +kernel

private def box36653_14_gram570_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram570_run0.bind (run row36653Orientation.signs 1 0x8530))).map Grid.toRows)
private def box36653_14_gram570_run8 : Option (Grid 11) := box36653_14_gram570_run8Rows.map Grid.ofRows
private theorem box36653_14_gram570_run8_eq : (box36653_14_gram570_run0.bind (run row36653Orientation.signs 1 0x8530)) = box36653_14_gram570_run8 := by decide +kernel

private theorem box36653_14_gram570_run : box36653_14_gram569_left.bind (run row36653Orientation.signs 9 0x853053a8a321a285a1855380318081502150) = box36653_14_gram570_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x853053a8a321a285a1855380318081502150 box36653_14_gram570_run0_eq (box36653_14_gram570_run8_eq)

def box36653_14_gram570 : Tree 11 := .close 9 0x853053a8a321a285a1855380318081502150
private theorem box36653_14_gram570_checked : box36653_14_gram570.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram569_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram570_run (by decide +kernel)

private def box36653_14_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram569_right.bind (run row36653Orientation.signs 8 0x8350853053a8a321a285a1855380318081502150))).map Grid.toRows)
private def box36653_14_gram571_run0 : Option (Grid 11) := box36653_14_gram571_run0Rows.map Grid.ofRows
private theorem box36653_14_gram571_run0_eq : (box36653_14_gram569_right.bind (run row36653Orientation.signs 8 0x8350853053a8a321a285a1855380318081502150)) = box36653_14_gram571_run0 := by decide +kernel

private def box36653_14_gram571_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram571_run0.bind (run row36653Orientation.signs 2 0x83508530))).map Grid.toRows)
private def box36653_14_gram571_run8 : Option (Grid 11) := box36653_14_gram571_run8Rows.map Grid.ofRows
private theorem box36653_14_gram571_run8_eq : (box36653_14_gram571_run0.bind (run row36653Orientation.signs 2 0x83508530)) = box36653_14_gram571_run8 := by decide +kernel

private theorem box36653_14_gram571_run : box36653_14_gram569_right.bind (run row36653Orientation.signs 10 0x8350853053a8a321a285a1855380318081502150) = box36653_14_gram571_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x8350853053a8a321a285a1855380318081502150 box36653_14_gram571_run0_eq (box36653_14_gram571_run8_eq)

def box36653_14_gram571 : Tree 11 := .close 10 0x8350853053a8a321a285a1855380318081502150
private theorem box36653_14_gram571_checked : box36653_14_gram571.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram569_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram571_run (by decide +kernel)

def box36653_14_gram569 : Tree 11 := .split 4 0x5310821031808150 0 5 (114367572421611) box36653_14_gram570 box36653_14_gram571
private theorem box36653_14_gram569_checked : box36653_14_gram569.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram568_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram569_run box36653_14_gram569_left_eq box36653_14_gram569_right_eq box36653_14_gram570_checked box36653_14_gram571_checked

private def box36653_14_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram568_right.bind (run row36653Orientation.signs 4 0x805353a8a3855380))).map Grid.toRows)
private def box36653_14_gram572_run0 : Option (Grid 11) := box36653_14_gram572_run0Rows.map Grid.ofRows
private theorem box36653_14_gram572_run0_eq : (box36653_14_gram568_right.bind (run row36653Orientation.signs 4 0x805353a8a3855380)) = box36653_14_gram572_run0 := by decide +kernel

private theorem box36653_14_gram572_run : box36653_14_gram568_right.bind (run row36653Orientation.signs 4 0x805353a8a3855380) = box36653_14_gram572_run0 :=
  box36653_14_gram572_run0_eq

def box36653_14_gram572 : Tree 11 := .close 4 0x805353a8a3855380
private theorem box36653_14_gram572_checked : box36653_14_gram572.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram568_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram572_run (by decide +kernel)

def box36653_14_gram568 : Tree 11 := .split 2 0x53103180 5 8 (-77382656350752) box36653_14_gram569 box36653_14_gram572
private theorem box36653_14_gram568_checked : box36653_14_gram568.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram564_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram568_run box36653_14_gram568_left_eq box36653_14_gram568_right_eq box36653_14_gram569_checked box36653_14_gram572_checked

def box36653_14_gram564 : Tree 11 := .split 1 0x2150 0 8 (126695877778564) box36653_14_gram565 box36653_14_gram568
private theorem box36653_14_gram564_checked : box36653_14_gram564.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram563_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram564_run box36653_14_gram564_left_eq box36653_14_gram564_right_eq box36653_14_gram565_checked box36653_14_gram568_checked

private def box36653_14_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram563_right.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_14_gram573_run0 : Option (Grid 11) := box36653_14_gram573_run0Rows.map Grid.ofRows
private theorem box36653_14_gram573_run0_eq : (box36653_14_gram563_right.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_14_gram573_run0 := by decide +kernel

private theorem box36653_14_gram573_run : box36653_14_gram563_right.bind (run row36653Orientation.signs 2 0x40512150) = box36653_14_gram573_run0 :=
  box36653_14_gram573_run0_eq

private def box36653_14_gram573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram573_run0 0 0 0 8 (126695877778564) false).map Grid.toRows)
private def box36653_14_gram573_left : Option (Grid 11) := box36653_14_gram573_leftRows.map Grid.ofRows
private theorem box36653_14_gram573_left_eq : splitChild? row36653Orientation.signs box36653_14_gram573_run0 0 0 0 8 (126695877778564) false = box36653_14_gram573_left := by decide +kernel

private def box36653_14_gram573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram573_run0 0 0 0 8 (126695877778564) true).map Grid.toRows)
private def box36653_14_gram573_right : Option (Grid 11) := box36653_14_gram573_rightRows.map Grid.ofRows
private theorem box36653_14_gram573_right_eq : splitChild? row36653Orientation.signs box36653_14_gram573_run0 0 0 0 8 (126695877778564) true = box36653_14_gram573_right := by decide +kernel

private def box36653_14_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram573_left.bind (run row36653Orientation.signs 1 0x4380))).map Grid.toRows)
private def box36653_14_gram574_run0 : Option (Grid 11) := box36653_14_gram574_run0Rows.map Grid.ofRows
private theorem box36653_14_gram574_run0_eq : (box36653_14_gram573_left.bind (run row36653Orientation.signs 1 0x4380)) = box36653_14_gram574_run0 := by decide +kernel

private theorem box36653_14_gram574_run : box36653_14_gram573_left.bind (run row36653Orientation.signs 1 0x4380) = box36653_14_gram574_run0 :=
  box36653_14_gram574_run0_eq

private def box36653_14_gram574_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram574_run0 0 0 5 8 (-77382656350752) false).map Grid.toRows)
private def box36653_14_gram574_left : Option (Grid 11) := box36653_14_gram574_leftRows.map Grid.ofRows
private theorem box36653_14_gram574_left_eq : splitChild? row36653Orientation.signs box36653_14_gram574_run0 0 0 5 8 (-77382656350752) false = box36653_14_gram574_left := by decide +kernel

private def box36653_14_gram574_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram574_run0 0 0 5 8 (-77382656350752) true).map Grid.toRows)
private def box36653_14_gram574_right : Option (Grid 11) := box36653_14_gram574_rightRows.map Grid.ofRows
private theorem box36653_14_gram574_right_eq : splitChild? row36653Orientation.signs box36653_14_gram574_run0 0 0 5 8 (-77382656350752) true = box36653_14_gram574_right := by decide +kernel

private def box36653_14_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram574_left.bind (run row36653Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36653_14_gram575_run0 : Option (Grid 11) := box36653_14_gram575_run0Rows.map Grid.ofRows
private theorem box36653_14_gram575_run0_eq : (box36653_14_gram574_left.bind (run row36653Orientation.signs 1 0x4251)) = box36653_14_gram575_run0 := by decide +kernel

private theorem box36653_14_gram575_run : box36653_14_gram574_left.bind (run row36653Orientation.signs 1 0x4251) = box36653_14_gram575_run0 :=
  box36653_14_gram575_run0_eq

private def box36653_14_gram575_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram575_run0 0 0 0 5 (139024183135517) false).map Grid.toRows)
private def box36653_14_gram575_left : Option (Grid 11) := box36653_14_gram575_leftRows.map Grid.ofRows
private theorem box36653_14_gram575_left_eq : splitChild? row36653Orientation.signs box36653_14_gram575_run0 0 0 0 5 (139024183135517) false = box36653_14_gram575_left := by decide +kernel

private def box36653_14_gram575_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram575_run0 0 0 0 5 (139024183135517) true).map Grid.toRows)
private def box36653_14_gram575_right : Option (Grid 11) := box36653_14_gram575_rightRows.map Grid.ofRows
private theorem box36653_14_gram575_right_eq : splitChild? row36653Orientation.signs box36653_14_gram575_run0 0 0 0 5 (139024183135517) true = box36653_14_gram575_right := by decide +kernel

private def box36653_14_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram575_left.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a05253805310a285318082508150))).map Grid.toRows)
private def box36653_14_gram576_run0 : Option (Grid 11) := box36653_14_gram576_run0Rows.map Grid.ofRows
private theorem box36653_14_gram576_run0_eq : (box36653_14_gram575_left.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a05253805310a285318082508150)) = box36653_14_gram576_run0 := by decide +kernel

private def box36653_14_gram576_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram576_run0.bind (run row36653Orientation.signs 3 0x80a5a083a350))).map Grid.toRows)
private def box36653_14_gram576_run8 : Option (Grid 11) := box36653_14_gram576_run8Rows.map Grid.ofRows
private theorem box36653_14_gram576_run8_eq : (box36653_14_gram576_run0.bind (run row36653Orientation.signs 3 0x80a5a083a350)) = box36653_14_gram576_run8 := by decide +kernel

private theorem box36653_14_gram576_run : box36653_14_gram575_left.bind (run row36653Orientation.signs 11 0x80a5a083a350a085a05253805310a285318082508150) = box36653_14_gram576_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x80a5a083a350a085a05253805310a285318082508150 box36653_14_gram576_run0_eq (box36653_14_gram576_run8_eq)

def box36653_14_gram576 : Tree 11 := .close 11 0x80a5a083a350a085a05253805310a285318082508150
private theorem box36653_14_gram576_checked : box36653_14_gram576.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram575_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram576_run (by decide +kernel)

private def box36653_14_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram575_right.bind (run row36653Orientation.signs 8 0x612061846483a0524380a285405182508150))).map Grid.toRows)
private def box36653_14_gram577_run0 : Option (Grid 11) := box36653_14_gram577_run0Rows.map Grid.ofRows
private theorem box36653_14_gram577_run0_eq : (box36653_14_gram575_right.bind (run row36653Orientation.signs 8 0x612061846483a0524380a285405182508150)) = box36653_14_gram577_run0 := by decide +kernel

private def box36653_14_gram577_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram577_run0.bind (run row36653Orientation.signs 1 0x6120))).map Grid.toRows)
private def box36653_14_gram577_run8 : Option (Grid 11) := box36653_14_gram577_run8Rows.map Grid.ofRows
private theorem box36653_14_gram577_run8_eq : (box36653_14_gram577_run0.bind (run row36653Orientation.signs 1 0x6120)) = box36653_14_gram577_run8 := by decide +kernel

private theorem box36653_14_gram577_run : box36653_14_gram575_right.bind (run row36653Orientation.signs 9 0x612061846483a0524380a285405182508150) = box36653_14_gram577_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x612061846483a0524380a285405182508150 box36653_14_gram577_run0_eq (box36653_14_gram577_run8_eq)

private def box36653_14_gram577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram577_run8 0 0 0 8 (114367572421611) false).map Grid.toRows)
private def box36653_14_gram577_left : Option (Grid 11) := box36653_14_gram577_leftRows.map Grid.ofRows
private theorem box36653_14_gram577_left_eq : splitChild? row36653Orientation.signs box36653_14_gram577_run8 0 0 0 8 (114367572421611) false = box36653_14_gram577_left := by decide +kernel

private def box36653_14_gram577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram577_run8 0 0 0 8 (114367572421611) true).map Grid.toRows)
private def box36653_14_gram577_right : Option (Grid 11) := box36653_14_gram577_rightRows.map Grid.ofRows
private theorem box36653_14_gram577_right_eq : splitChild? row36653Orientation.signs box36653_14_gram577_run8 0 0 0 8 (114367572421611) true = box36653_14_gram577_right := by decide +kernel

private def box36653_14_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram577_left.bind (run row36653Orientation.signs 5 0xa083a340a085a3844380))).map Grid.toRows)
private def box36653_14_gram578_run0 : Option (Grid 11) := box36653_14_gram578_run0Rows.map Grid.ofRows
private theorem box36653_14_gram578_run0_eq : (box36653_14_gram577_left.bind (run row36653Orientation.signs 5 0xa083a340a085a3844380)) = box36653_14_gram578_run0 := by decide +kernel

private theorem box36653_14_gram578_run : box36653_14_gram577_left.bind (run row36653Orientation.signs 5 0xa083a340a085a3844380) = box36653_14_gram578_run0 :=
  box36653_14_gram578_run0_eq

def box36653_14_gram578 : Tree 11 := .close 5 0xa083a340a085a3844380
private theorem box36653_14_gram578_checked : box36653_14_gram578.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram577_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram578_run (by decide +kernel)

private def box36653_14_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram577_right.bind (run row36653Orientation.signs 8 0xa085a083a052a34243804286a2854081643142314380318082508150))).map Grid.toRows)
private def box36653_14_gram579_run0 : Option (Grid 11) := box36653_14_gram579_run0Rows.map Grid.ofRows
private theorem box36653_14_gram579_run0_eq : (box36653_14_gram577_right.bind (run row36653Orientation.signs 8 0xa085a083a052a34243804286a2854081643142314380318082508150)) = box36653_14_gram579_run0 := by decide +kernel

private def box36653_14_gram579_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram579_run0.bind (run row36653Orientation.signs 6 0xa085a083a052a34243804286))).map Grid.toRows)
private def box36653_14_gram579_run8 : Option (Grid 11) := box36653_14_gram579_run8Rows.map Grid.ofRows
private theorem box36653_14_gram579_run8_eq : (box36653_14_gram579_run0.bind (run row36653Orientation.signs 6 0xa085a083a052a34243804286)) = box36653_14_gram579_run8 := by decide +kernel

private theorem box36653_14_gram579_run : box36653_14_gram577_right.bind (run row36653Orientation.signs 14 0xa085a083a052a34243804286a2854081643142314380318082508150) = box36653_14_gram579_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0xa085a083a052a34243804286a2854081643142314380318082508150 box36653_14_gram579_run0_eq (box36653_14_gram579_run8_eq)

def box36653_14_gram579 : Tree 11 := .close 14 0xa085a083a052a34243804286a2854081643142314380318082508150
private theorem box36653_14_gram579_checked : box36653_14_gram579.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram577_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram579_run (by decide +kernel)

def box36653_14_gram577 : Tree 11 := .split 9 0x612061846483a0524380a285405182508150 0 8 (114367572421611) box36653_14_gram578 box36653_14_gram579
private theorem box36653_14_gram577_checked : box36653_14_gram577.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram575_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram577_run box36653_14_gram577_left_eq box36653_14_gram577_right_eq box36653_14_gram578_checked box36653_14_gram579_checked

def box36653_14_gram575 : Tree 11 := .split 1 0x4251 0 5 (139024183135517) box36653_14_gram576 box36653_14_gram577
private theorem box36653_14_gram575_checked : box36653_14_gram575.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram574_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram575_run box36653_14_gram575_left_eq box36653_14_gram575_right_eq box36653_14_gram576_checked box36653_14_gram577_checked

private def box36653_14_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram574_right.bind (run row36653Orientation.signs 6 0x531053a8a285318082508150))).map Grid.toRows)
private def box36653_14_gram580_run0 : Option (Grid 11) := box36653_14_gram580_run0Rows.map Grid.ofRows
private theorem box36653_14_gram580_run0_eq : (box36653_14_gram574_right.bind (run row36653Orientation.signs 6 0x531053a8a285318082508150)) = box36653_14_gram580_run0 := by decide +kernel

private theorem box36653_14_gram580_run : box36653_14_gram574_right.bind (run row36653Orientation.signs 6 0x531053a8a285318082508150) = box36653_14_gram580_run0 :=
  box36653_14_gram580_run0_eq

private def box36653_14_gram580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram580_run0 0 0 0 5 (139024183135517) false).map Grid.toRows)
private def box36653_14_gram580_left : Option (Grid 11) := box36653_14_gram580_leftRows.map Grid.ofRows
private theorem box36653_14_gram580_left_eq : splitChild? row36653Orientation.signs box36653_14_gram580_run0 0 0 0 5 (139024183135517) false = box36653_14_gram580_left := by decide +kernel

private def box36653_14_gram580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram580_run0 0 0 0 5 (139024183135517) true).map Grid.toRows)
private def box36653_14_gram580_right : Option (Grid 11) := box36653_14_gram580_rightRows.map Grid.ofRows
private theorem box36653_14_gram580_right_eq : splitChild? row36653Orientation.signs box36653_14_gram580_run0 0 0 0 5 (139024183135517) true = box36653_14_gram580_right := by decide +kernel

private def box36653_14_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram580_left.bind (run row36653Orientation.signs 8 0xa083a340a385a085a083a052408153808150))).map Grid.toRows)
private def box36653_14_gram581_run0 : Option (Grid 11) := box36653_14_gram581_run0Rows.map Grid.ofRows
private theorem box36653_14_gram581_run0_eq : (box36653_14_gram580_left.bind (run row36653Orientation.signs 8 0xa083a340a385a085a083a052408153808150)) = box36653_14_gram581_run0 := by decide +kernel

private def box36653_14_gram581_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram581_run0.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_14_gram581_run8 : Option (Grid 11) := box36653_14_gram581_run8Rows.map Grid.ofRows
private theorem box36653_14_gram581_run8_eq : (box36653_14_gram581_run0.bind (run row36653Orientation.signs 1 0xa083)) = box36653_14_gram581_run8 := by decide +kernel

private theorem box36653_14_gram581_run : box36653_14_gram580_left.bind (run row36653Orientation.signs 9 0xa083a340a385a085a083a052408153808150) = box36653_14_gram581_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa083a340a385a085a083a052408153808150 box36653_14_gram581_run0_eq (box36653_14_gram581_run8_eq)

def box36653_14_gram581 : Tree 11 := .close 9 0xa083a340a385a085a083a052408153808150
private theorem box36653_14_gram581_checked : box36653_14_gram581.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram580_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram581_run (by decide +kernel)

private def box36653_14_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram580_right.bind (run row36653Orientation.signs 8 0x853053a880a5a083a350a085a0525380))).map Grid.toRows)
private def box36653_14_gram582_run0 : Option (Grid 11) := box36653_14_gram582_run0Rows.map Grid.ofRows
private theorem box36653_14_gram582_run0_eq : (box36653_14_gram580_right.bind (run row36653Orientation.signs 8 0x853053a880a5a083a350a085a0525380)) = box36653_14_gram582_run0 := by decide +kernel

private theorem box36653_14_gram582_run : box36653_14_gram580_right.bind (run row36653Orientation.signs 8 0x853053a880a5a083a350a085a0525380) = box36653_14_gram582_run0 :=
  box36653_14_gram582_run0_eq

def box36653_14_gram582 : Tree 11 := .close 8 0x853053a880a5a083a350a085a0525380
private theorem box36653_14_gram582_checked : box36653_14_gram582.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram580_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram582_run (by decide +kernel)

def box36653_14_gram580 : Tree 11 := .split 6 0x531053a8a285318082508150 0 5 (139024183135517) box36653_14_gram581 box36653_14_gram582
private theorem box36653_14_gram580_checked : box36653_14_gram580.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram574_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram580_run box36653_14_gram580_left_eq box36653_14_gram580_right_eq box36653_14_gram581_checked box36653_14_gram582_checked

def box36653_14_gram574 : Tree 11 := .split 1 0x4380 5 8 (-77382656350752) box36653_14_gram575 box36653_14_gram580
private theorem box36653_14_gram574_checked : box36653_14_gram574.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram573_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram574_run box36653_14_gram574_left_eq box36653_14_gram574_right_eq box36653_14_gram575_checked box36653_14_gram580_checked

private def box36653_14_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram573_right.bind (run row36653Orientation.signs 4 0x6483438040833180))).map Grid.toRows)
private def box36653_14_gram583_run0 : Option (Grid 11) := box36653_14_gram583_run0Rows.map Grid.ofRows
private theorem box36653_14_gram583_run0_eq : (box36653_14_gram573_right.bind (run row36653Orientation.signs 4 0x6483438040833180)) = box36653_14_gram583_run0 := by decide +kernel

private theorem box36653_14_gram583_run : box36653_14_gram573_right.bind (run row36653Orientation.signs 4 0x6483438040833180) = box36653_14_gram583_run0 :=
  box36653_14_gram583_run0_eq

private def box36653_14_gram583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram583_run0 0 0 5 8 (-77382656350752) false).map Grid.toRows)
private def box36653_14_gram583_left : Option (Grid 11) := box36653_14_gram583_leftRows.map Grid.ofRows
private theorem box36653_14_gram583_left_eq : splitChild? row36653Orientation.signs box36653_14_gram583_run0 0 0 5 8 (-77382656350752) false = box36653_14_gram583_left := by decide +kernel

private def box36653_14_gram583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram583_run0 0 0 5 8 (-77382656350752) true).map Grid.toRows)
private def box36653_14_gram583_right : Option (Grid 11) := box36653_14_gram583_rightRows.map Grid.ofRows
private theorem box36653_14_gram583_right_eq : splitChild? row36653Orientation.signs box36653_14_gram583_run0 0 0 5 8 (-77382656350752) true = box36653_14_gram583_right := by decide +kernel

private theorem box36653_14_gram584_run : box36653_14_gram583_left.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram583_left :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram583_left

private def box36653_14_gram584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram583_left 0 0 0 5 (139024183135517) false).map Grid.toRows)
private def box36653_14_gram584_left : Option (Grid 11) := box36653_14_gram584_leftRows.map Grid.ofRows
private theorem box36653_14_gram584_left_eq : splitChild? row36653Orientation.signs box36653_14_gram583_left 0 0 0 5 (139024183135517) false = box36653_14_gram584_left := by decide +kernel

private def box36653_14_gram584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram583_left 0 0 0 5 (139024183135517) true).map Grid.toRows)
private def box36653_14_gram584_right : Option (Grid 11) := box36653_14_gram584_rightRows.map Grid.ofRows
private theorem box36653_14_gram584_right_eq : splitChild? row36653Orientation.signs box36653_14_gram583_left 0 0 0 5 (139024183135517) true = box36653_14_gram584_right := by decide +kernel

private def box36653_14_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram584_left.bind (run row36653Orientation.signs 8 0x53a8a321328553a8a321a28553805320312082103210a1853180825081502150))).map Grid.toRows)
private def box36653_14_gram585_run0 : Option (Grid 11) := box36653_14_gram585_run0Rows.map Grid.ofRows
private theorem box36653_14_gram585_run0_eq : (box36653_14_gram584_left.bind (run row36653Orientation.signs 8 0x53a8a321328553a8a321a28553805320312082103210a1853180825081502150)) = box36653_14_gram585_run0 := by decide +kernel

private def box36653_14_gram585_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram585_run0.bind (run row36653Orientation.signs 8 0x53a8a321328553a8a321a28553805320))).map Grid.toRows)
private def box36653_14_gram585_run8 : Option (Grid 11) := box36653_14_gram585_run8Rows.map Grid.ofRows
private theorem box36653_14_gram585_run8_eq : (box36653_14_gram585_run0.bind (run row36653Orientation.signs 8 0x53a8a321328553a8a321a28553805320)) = box36653_14_gram585_run8 := by decide +kernel

private theorem box36653_14_gram585_run : box36653_14_gram584_left.bind (run row36653Orientation.signs 16 0x53a8a321328553a8a321a28553805320312082103210a1853180825081502150) = box36653_14_gram585_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x53a8a321328553a8a321a28553805320312082103210a1853180825081502150 box36653_14_gram585_run0_eq (box36653_14_gram585_run8_eq)

private def box36653_14_gram585_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram585_run8 0 0 0 8 (139024183135517) false).map Grid.toRows)
private def box36653_14_gram585_left : Option (Grid 11) := box36653_14_gram585_leftRows.map Grid.ofRows
private theorem box36653_14_gram585_left_eq : splitChild? row36653Orientation.signs box36653_14_gram585_run8 0 0 0 8 (139024183135517) false = box36653_14_gram585_left := by decide +kernel

private def box36653_14_gram585_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram585_run8 0 0 0 8 (139024183135517) true).map Grid.toRows)
private def box36653_14_gram585_right : Option (Grid 11) := box36653_14_gram585_rightRows.map Grid.ofRows
private theorem box36653_14_gram585_right_eq : splitChild? row36653Orientation.signs box36653_14_gram585_run8 0 0 0 8 (139024183135517) true = box36653_14_gram585_right := by decide +kernel

private def box36653_14_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram585_left.bind (run row36653Orientation.signs 8 0x80a5a085a054a083508340815431a3215380438031808150))).map Grid.toRows)
private def box36653_14_gram586_run0 : Option (Grid 11) := box36653_14_gram586_run0Rows.map Grid.ofRows
private theorem box36653_14_gram586_run0_eq : (box36653_14_gram585_left.bind (run row36653Orientation.signs 8 0x80a5a085a054a083508340815431a3215380438031808150)) = box36653_14_gram586_run0 := by decide +kernel

private def box36653_14_gram586_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram586_run0.bind (run row36653Orientation.signs 4 0x80a5a085a054a083))).map Grid.toRows)
private def box36653_14_gram586_run8 : Option (Grid 11) := box36653_14_gram586_run8Rows.map Grid.ofRows
private theorem box36653_14_gram586_run8_eq : (box36653_14_gram586_run0.bind (run row36653Orientation.signs 4 0x80a5a085a054a083)) = box36653_14_gram586_run8 := by decide +kernel

private theorem box36653_14_gram586_run : box36653_14_gram585_left.bind (run row36653Orientation.signs 12 0x80a5a085a054a083508340815431a3215380438031808150) = box36653_14_gram586_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x80a5a085a054a083508340815431a3215380438031808150 box36653_14_gram586_run0_eq (box36653_14_gram586_run8_eq)

def box36653_14_gram586 : Tree 11 := .close 12 0x80a5a085a054a083508340815431a3215380438031808150
private theorem box36653_14_gram586_checked : box36653_14_gram586.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram585_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram586_run (by decide +kernel)

private def box36653_14_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram585_right.bind (run row36653Orientation.signs 6 0x83a5a385a354543153804380))).map Grid.toRows)
private def box36653_14_gram587_run0 : Option (Grid 11) := box36653_14_gram587_run0Rows.map Grid.ofRows
private theorem box36653_14_gram587_run0_eq : (box36653_14_gram585_right.bind (run row36653Orientation.signs 6 0x83a5a385a354543153804380)) = box36653_14_gram587_run0 := by decide +kernel

private theorem box36653_14_gram587_run : box36653_14_gram585_right.bind (run row36653Orientation.signs 6 0x83a5a385a354543153804380) = box36653_14_gram587_run0 :=
  box36653_14_gram587_run0_eq

def box36653_14_gram587 : Tree 11 := .close 6 0x83a5a385a354543153804380
private theorem box36653_14_gram587_checked : box36653_14_gram587.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram585_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram587_run (by decide +kernel)

def box36653_14_gram585 : Tree 11 := .split 16 0x53a8a321328553a8a321a28553805320312082103210a1853180825081502150 0 8 (139024183135517) box36653_14_gram586 box36653_14_gram587
private theorem box36653_14_gram585_checked : box36653_14_gram585.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram584_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram585_run box36653_14_gram585_left_eq box36653_14_gram585_right_eq box36653_14_gram586_checked box36653_14_gram587_checked

private def box36653_14_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram584_right.bind (run row36653Orientation.signs 8 0x325053a8a3543261543131606120618460526531643153a8a38461846431538043805320612032106184605240516580318081502150))).map Grid.toRows)
private def box36653_14_gram588_run0 : Option (Grid 11) := box36653_14_gram588_run0Rows.map Grid.ofRows
private theorem box36653_14_gram588_run0_eq : (box36653_14_gram584_right.bind (run row36653Orientation.signs 8 0x325053a8a3543261543131606120618460526531643153a8a38461846431538043805320612032106184605240516580318081502150)) = box36653_14_gram588_run0 := by decide +kernel

private def box36653_14_gram588_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram588_run0.bind (run row36653Orientation.signs 8 0x325053a8a3543261543131606120618460526531643153a8a384618464315380438053206120))).map Grid.toRows)
private def box36653_14_gram588_run8 : Option (Grid 11) := box36653_14_gram588_run8Rows.map Grid.ofRows
private theorem box36653_14_gram588_run8_eq : (box36653_14_gram588_run0.bind (run row36653Orientation.signs 8 0x325053a8a3543261543131606120618460526531643153a8a384618464315380438053206120)) = box36653_14_gram588_run8 := by decide +kernel

private def box36653_14_gram588_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram588_run8.bind (run row36653Orientation.signs 8 0x325053a8a35432615431316061206184605265316431))).map Grid.toRows)
private def box36653_14_gram588_run16 : Option (Grid 11) := box36653_14_gram588_run16Rows.map Grid.ofRows
private theorem box36653_14_gram588_run16_eq : (box36653_14_gram588_run8.bind (run row36653Orientation.signs 8 0x325053a8a35432615431316061206184605265316431)) = box36653_14_gram588_run16 := by decide +kernel

private def box36653_14_gram588_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram588_run16.bind (run row36653Orientation.signs 3 0x325053a8a354))).map Grid.toRows)
private def box36653_14_gram588_run24 : Option (Grid 11) := box36653_14_gram588_run24Rows.map Grid.ofRows
private theorem box36653_14_gram588_run24_eq : (box36653_14_gram588_run16.bind (run row36653Orientation.signs 3 0x325053a8a354)) = box36653_14_gram588_run24 := by decide +kernel

private theorem box36653_14_gram588_run : box36653_14_gram584_right.bind (run row36653Orientation.signs 27 0x325053a8a3543261543131606120618460526531643153a8a38461846431538043805320612032106184605240516580318081502150) = box36653_14_gram588_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x325053a8a3543261543131606120618460526531643153a8a38461846431538043805320612032106184605240516580318081502150 box36653_14_gram588_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x325053a8a3543261543131606120618460526531643153a8a384618464315380438053206120 box36653_14_gram588_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x325053a8a35432615431316061206184605265316431 box36653_14_gram588_run16_eq (box36653_14_gram588_run24_eq)))

def box36653_14_gram588 : Tree 11 := .close 27 0x325053a8a3543261543131606120618460526531643153a8a38461846431538043805320612032106184605240516580318081502150
private theorem box36653_14_gram588_checked : box36653_14_gram588.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram584_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram588_run (by decide +kernel)

def box36653_14_gram584 : Tree 11 := .split 0 0x0 0 5 (139024183135517) box36653_14_gram585 box36653_14_gram588
private theorem box36653_14_gram584_checked : box36653_14_gram584.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram583_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram584_run box36653_14_gram584_left_eq box36653_14_gram584_right_eq box36653_14_gram585_checked box36653_14_gram588_checked

private def box36653_14_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram583_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_14_gram589_run0 : Option (Grid 11) := box36653_14_gram589_run0Rows.map Grid.ofRows
private theorem box36653_14_gram589_run0_eq : (box36653_14_gram583_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_14_gram589_run0 := by decide +kernel

private theorem box36653_14_gram589_run : box36653_14_gram583_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_14_gram589_run0 :=
  box36653_14_gram589_run0_eq

private def box36653_14_gram589_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram589_run0 0 0 0 5 (139024183135517) false).map Grid.toRows)
private def box36653_14_gram589_left : Option (Grid 11) := box36653_14_gram589_leftRows.map Grid.ofRows
private theorem box36653_14_gram589_left_eq : splitChild? row36653Orientation.signs box36653_14_gram589_run0 0 0 0 5 (139024183135517) false = box36653_14_gram589_left := by decide +kernel

private def box36653_14_gram589_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram589_run0 0 0 0 5 (139024183135517) true).map Grid.toRows)
private def box36653_14_gram589_right : Option (Grid 11) := box36653_14_gram589_rightRows.map Grid.ofRows
private theorem box36653_14_gram589_right_eq : splitChild? row36653Orientation.signs box36653_14_gram589_run0 0 0 0 5 (139024183135517) true = box36653_14_gram589_right := by decide +kernel

private def box36653_14_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram589_left.bind (run row36653Orientation.signs 8 0xa083a340a085a083a052a385a285538082505310))).map Grid.toRows)
private def box36653_14_gram590_run0 : Option (Grid 11) := box36653_14_gram590_run0Rows.map Grid.ofRows
private theorem box36653_14_gram590_run0_eq : (box36653_14_gram589_left.bind (run row36653Orientation.signs 8 0xa083a340a085a083a052a385a285538082505310)) = box36653_14_gram590_run0 := by decide +kernel

private def box36653_14_gram590_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram590_run0.bind (run row36653Orientation.signs 2 0xa083a340))).map Grid.toRows)
private def box36653_14_gram590_run8 : Option (Grid 11) := box36653_14_gram590_run8Rows.map Grid.ofRows
private theorem box36653_14_gram590_run8_eq : (box36653_14_gram590_run0.bind (run row36653Orientation.signs 2 0xa083a340)) = box36653_14_gram590_run8 := by decide +kernel

private theorem box36653_14_gram590_run : box36653_14_gram589_left.bind (run row36653Orientation.signs 10 0xa083a340a085a083a052a385a285538082505310) = box36653_14_gram590_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa083a340a085a083a052a385a285538082505310 box36653_14_gram590_run0_eq (box36653_14_gram590_run8_eq)

def box36653_14_gram590 : Tree 11 := .close 10 0xa083a340a085a083a052a385a285538082505310
private theorem box36653_14_gram590_checked : box36653_14_gram590.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram589_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram590_run (by decide +kernel)

private def box36653_14_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram589_right.bind (run row36653Orientation.signs 8 0x853053a8a3545431538053a8a340a083a384a05254a14380532031203210a285a18540513180825081502150))).map Grid.toRows)
private def box36653_14_gram591_run0 : Option (Grid 11) := box36653_14_gram591_run0Rows.map Grid.ofRows
private theorem box36653_14_gram591_run0_eq : (box36653_14_gram589_right.bind (run row36653Orientation.signs 8 0x853053a8a3545431538053a8a340a083a384a05254a14380532031203210a285a18540513180825081502150)) = box36653_14_gram591_run0 := by decide +kernel

private def box36653_14_gram591_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram591_run0.bind (run row36653Orientation.signs 8 0x853053a8a3545431538053a8a340a083a384a05254a1438053203120))).map Grid.toRows)
private def box36653_14_gram591_run8 : Option (Grid 11) := box36653_14_gram591_run8Rows.map Grid.ofRows
private theorem box36653_14_gram591_run8_eq : (box36653_14_gram591_run0.bind (run row36653Orientation.signs 8 0x853053a8a3545431538053a8a340a083a384a05254a1438053203120)) = box36653_14_gram591_run8 := by decide +kernel

private def box36653_14_gram591_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram591_run8.bind (run row36653Orientation.signs 6 0x853053a8a3545431538053a8))).map Grid.toRows)
private def box36653_14_gram591_run16 : Option (Grid 11) := box36653_14_gram591_run16Rows.map Grid.ofRows
private theorem box36653_14_gram591_run16_eq : (box36653_14_gram591_run8.bind (run row36653Orientation.signs 6 0x853053a8a3545431538053a8)) = box36653_14_gram591_run16 := by decide +kernel

private theorem box36653_14_gram591_run : box36653_14_gram589_right.bind (run row36653Orientation.signs 22 0x853053a8a3545431538053a8a340a083a384a05254a14380532031203210a285a18540513180825081502150) = box36653_14_gram591_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x853053a8a3545431538053a8a340a083a384a05254a14380532031203210a285a18540513180825081502150 box36653_14_gram591_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x853053a8a3545431538053a8a340a083a384a05254a1438053203120 box36653_14_gram591_run8_eq (box36653_14_gram591_run16_eq))

def box36653_14_gram591 : Tree 11 := .close 22 0x853053a8a3545431538053a8a340a083a384a05254a14380532031203210a285a18540513180825081502150
private theorem box36653_14_gram591_checked : box36653_14_gram591.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram589_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram591_run (by decide +kernel)

def box36653_14_gram589 : Tree 11 := .split 1 0x53a8 0 5 (139024183135517) box36653_14_gram590 box36653_14_gram591
private theorem box36653_14_gram589_checked : box36653_14_gram589.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram583_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram589_run box36653_14_gram589_left_eq box36653_14_gram589_right_eq box36653_14_gram590_checked box36653_14_gram591_checked

def box36653_14_gram583 : Tree 11 := .split 4 0x6483438040833180 5 8 (-77382656350752) box36653_14_gram584 box36653_14_gram589
private theorem box36653_14_gram583_checked : box36653_14_gram583.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram573_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram583_run box36653_14_gram583_left_eq box36653_14_gram583_right_eq box36653_14_gram584_checked box36653_14_gram589_checked

def box36653_14_gram573 : Tree 11 := .split 2 0x40512150 0 8 (126695877778564) box36653_14_gram574 box36653_14_gram583
private theorem box36653_14_gram573_checked : box36653_14_gram573.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram563_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram573_run box36653_14_gram573_left_eq box36653_14_gram573_right_eq box36653_14_gram574_checked box36653_14_gram583_checked

def box36653_14_gram563 : Tree 11 := .split 1 0x53a8 0 5 (126695877778564) box36653_14_gram564 box36653_14_gram573
private theorem box36653_14_gram563_checked : box36653_14_gram563.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram562_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram563_run box36653_14_gram563_left_eq box36653_14_gram563_right_eq box36653_14_gram564_checked box36653_14_gram573_checked

private def box36653_14_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram562_right.bind (run row36653Orientation.signs 2 0x53a8a285))).map Grid.toRows)
private def box36653_14_gram592_run0 : Option (Grid 11) := box36653_14_gram592_run0Rows.map Grid.ofRows
private theorem box36653_14_gram592_run0_eq : (box36653_14_gram562_right.bind (run row36653Orientation.signs 2 0x53a8a285)) = box36653_14_gram592_run0 := by decide +kernel

private theorem box36653_14_gram592_run : box36653_14_gram562_right.bind (run row36653Orientation.signs 2 0x53a8a285) = box36653_14_gram592_run0 :=
  box36653_14_gram592_run0_eq

private def box36653_14_gram592_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram592_run0 0 0 0 5 (126695877778564) false).map Grid.toRows)
private def box36653_14_gram592_left : Option (Grid 11) := box36653_14_gram592_leftRows.map Grid.ofRows
private theorem box36653_14_gram592_left_eq : splitChild? row36653Orientation.signs box36653_14_gram592_run0 0 0 0 5 (126695877778564) false = box36653_14_gram592_left := by decide +kernel

private def box36653_14_gram592_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram592_run0 0 0 0 5 (126695877778564) true).map Grid.toRows)
private def box36653_14_gram592_right : Option (Grid 11) := box36653_14_gram592_rightRows.map Grid.ofRows
private theorem box36653_14_gram592_right_eq : splitChild? row36653Orientation.signs box36653_14_gram592_run0 0 0 0 5 (126695877778564) true = box36653_14_gram592_right := by decide +kernel

private def box36653_14_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram592_left.bind (run row36653Orientation.signs 2 0xa0522150))).map Grid.toRows)
private def box36653_14_gram593_run0 : Option (Grid 11) := box36653_14_gram593_run0Rows.map Grid.ofRows
private theorem box36653_14_gram593_run0_eq : (box36653_14_gram592_left.bind (run row36653Orientation.signs 2 0xa0522150)) = box36653_14_gram593_run0 := by decide +kernel

private theorem box36653_14_gram593_run : box36653_14_gram592_left.bind (run row36653Orientation.signs 2 0xa0522150) = box36653_14_gram593_run0 :=
  box36653_14_gram593_run0_eq

private def box36653_14_gram593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram593_run0 0 0 0 8 (126695877778564) false).map Grid.toRows)
private def box36653_14_gram593_left : Option (Grid 11) := box36653_14_gram593_leftRows.map Grid.ofRows
private theorem box36653_14_gram593_left_eq : splitChild? row36653Orientation.signs box36653_14_gram593_run0 0 0 0 8 (126695877778564) false = box36653_14_gram593_left := by decide +kernel

private def box36653_14_gram593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram593_run0 0 0 0 8 (126695877778564) true).map Grid.toRows)
private def box36653_14_gram593_right : Option (Grid 11) := box36653_14_gram593_rightRows.map Grid.ofRows
private theorem box36653_14_gram593_right_eq : splitChild? row36653Orientation.signs box36653_14_gram593_run0 0 0 0 8 (126695877778564) true = box36653_14_gram593_right := by decide +kernel

private def box36653_14_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram593_left.bind (run row36653Orientation.signs 8 0x4251542121544263436254a1425154a0a4804380a150324021a54263a152a0526432405154a04380a250a240324042866483a0834251405154a04380a340a083a052405154804380a385a2854051548053808250))).map Grid.toRows)
private def box36653_14_gram594_run0 : Option (Grid 11) := box36653_14_gram594_run0Rows.map Grid.ofRows
private theorem box36653_14_gram594_run0_eq : (box36653_14_gram593_left.bind (run row36653Orientation.signs 8 0x4251542121544263436254a1425154a0a4804380a150324021a54263a152a0526432405154a04380a250a240324042866483a0834251405154a04380a340a083a052405154804380a385a2854051548053808250)) = box36653_14_gram594_run0 := by decide +kernel

private def box36653_14_gram594_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram594_run0.bind (run row36653Orientation.signs 8 0x4251542121544263436254a1425154a0a4804380a150324021a54263a152a0526432405154a04380a250a240324042866483a0834251405154a04380a340a083a0524051))).map Grid.toRows)
private def box36653_14_gram594_run8 : Option (Grid 11) := box36653_14_gram594_run8Rows.map Grid.ofRows
private theorem box36653_14_gram594_run8_eq : (box36653_14_gram594_run0.bind (run row36653Orientation.signs 8 0x4251542121544263436254a1425154a0a4804380a150324021a54263a152a0526432405154a04380a250a240324042866483a0834251405154a04380a340a083a0524051)) = box36653_14_gram594_run8 := by decide +kernel

private def box36653_14_gram594_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram594_run8.bind (run row36653Orientation.signs 8 0x4251542121544263436254a1425154a0a4804380a150324021a54263a152a0526432405154a04380a250a240324042866483a083))).map Grid.toRows)
private def box36653_14_gram594_run16 : Option (Grid 11) := box36653_14_gram594_run16Rows.map Grid.ofRows
private theorem box36653_14_gram594_run16_eq : (box36653_14_gram594_run8.bind (run row36653Orientation.signs 8 0x4251542121544263436254a1425154a0a4804380a150324021a54263a152a0526432405154a04380a250a240324042866483a083)) = box36653_14_gram594_run16 := by decide +kernel

private def box36653_14_gram594_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram594_run16.bind (run row36653Orientation.signs 8 0x4251542121544263436254a1425154a0a4804380a150324021a54263a152a05264324051))).map Grid.toRows)
private def box36653_14_gram594_run24 : Option (Grid 11) := box36653_14_gram594_run24Rows.map Grid.ofRows
private theorem box36653_14_gram594_run24_eq : (box36653_14_gram594_run16.bind (run row36653Orientation.signs 8 0x4251542121544263436254a1425154a0a4804380a150324021a54263a152a05264324051)) = box36653_14_gram594_run24 := by decide +kernel

private def box36653_14_gram594_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram594_run24.bind (run row36653Orientation.signs 8 0x4251542121544263436254a1425154a0a4804380))).map Grid.toRows)
private def box36653_14_gram594_run32 : Option (Grid 11) := box36653_14_gram594_run32Rows.map Grid.ofRows
private theorem box36653_14_gram594_run32_eq : (box36653_14_gram594_run24.bind (run row36653Orientation.signs 8 0x4251542121544263436254a1425154a0a4804380)) = box36653_14_gram594_run32 := by decide +kernel

private def box36653_14_gram594_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram594_run32.bind (run row36653Orientation.signs 2 0x42515421))).map Grid.toRows)
private def box36653_14_gram594_run40 : Option (Grid 11) := box36653_14_gram594_run40Rows.map Grid.ofRows
private theorem box36653_14_gram594_run40_eq : (box36653_14_gram594_run32.bind (run row36653Orientation.signs 2 0x42515421)) = box36653_14_gram594_run40 := by decide +kernel

private theorem box36653_14_gram594_run : box36653_14_gram593_left.bind (run row36653Orientation.signs 42 0x4251542121544263436254a1425154a0a4804380a150324021a54263a152a0526432405154a04380a250a240324042866483a0834251405154a04380a340a083a052405154804380a385a2854051548053808250) = box36653_14_gram594_run40 :=
  run_from_eq row36653Orientation.signs 8 34 0x4251542121544263436254a1425154a0a4804380a150324021a54263a152a0526432405154a04380a250a240324042866483a0834251405154a04380a340a083a052405154804380a385a2854051548053808250 box36653_14_gram594_run0_eq (run_from_eq row36653Orientation.signs 8 26 0x4251542121544263436254a1425154a0a4804380a150324021a54263a152a0526432405154a04380a250a240324042866483a0834251405154a04380a340a083a0524051 box36653_14_gram594_run8_eq (run_from_eq row36653Orientation.signs 8 18 0x4251542121544263436254a1425154a0a4804380a150324021a54263a152a0526432405154a04380a250a240324042866483a083 box36653_14_gram594_run16_eq (run_from_eq row36653Orientation.signs 8 10 0x4251542121544263436254a1425154a0a4804380a150324021a54263a152a05264324051 box36653_14_gram594_run24_eq (run_from_eq row36653Orientation.signs 8 2 0x4251542121544263436254a1425154a0a4804380 box36653_14_gram594_run32_eq (box36653_14_gram594_run40_eq)))))

def box36653_14_gram594 : Tree 11 := .close 42 0x4251542121544263436254a1425154a0a4804380a150324021a54263a152a0526432405154a04380a250a240324042866483a0834251405154a04380a340a083a052405154804380a385a2854051548053808250
private theorem box36653_14_gram594_checked : box36653_14_gram594.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram593_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram594_run (by decide +kernel)

private def box36653_14_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram593_right.bind (run row36653Orientation.signs 5 0x4380a083408340818150))).map Grid.toRows)
private def box36653_14_gram595_run0 : Option (Grid 11) := box36653_14_gram595_run0Rows.map Grid.ofRows
private theorem box36653_14_gram595_run0_eq : (box36653_14_gram593_right.bind (run row36653Orientation.signs 5 0x4380a083408340818150)) = box36653_14_gram595_run0 := by decide +kernel

private theorem box36653_14_gram595_run : box36653_14_gram593_right.bind (run row36653Orientation.signs 5 0x4380a083408340818150) = box36653_14_gram595_run0 :=
  box36653_14_gram595_run0_eq

private def box36653_14_gram595_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram595_run0 0 0 5 8 (-28069434922940) false).map Grid.toRows)
private def box36653_14_gram595_left : Option (Grid 11) := box36653_14_gram595_leftRows.map Grid.ofRows
private theorem box36653_14_gram595_left_eq : splitChild? row36653Orientation.signs box36653_14_gram595_run0 0 0 5 8 (-28069434922940) false = box36653_14_gram595_left := by decide +kernel

private def box36653_14_gram595_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram595_run0 0 0 5 8 (-28069434922940) true).map Grid.toRows)
private def box36653_14_gram595_right : Option (Grid 11) := box36653_14_gram595_rightRows.map Grid.ofRows
private theorem box36653_14_gram595_right_eq : splitChild? row36653Orientation.signs box36653_14_gram595_run0 0 0 5 8 (-28069434922940) true = box36653_14_gram595_right := by decide +kernel

private def box36653_14_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram595_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_14_gram596_run0 : Option (Grid 11) := box36653_14_gram596_run0Rows.map Grid.ofRows
private theorem box36653_14_gram596_run0_eq : (box36653_14_gram595_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_14_gram596_run0 := by decide +kernel

private theorem box36653_14_gram596_run : box36653_14_gram595_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_14_gram596_run0 :=
  box36653_14_gram596_run0_eq

def box36653_14_gram596 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_14_gram596_checked : box36653_14_gram596.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram595_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram596_run (by decide +kernel)

private def box36653_14_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram595_right.bind (run row36653Orientation.signs 8 0xa0515041a150a140a4205420a084a2544263a043643254a1405154a0a4804380a150a340324042864385a084a083643254a14251405154a0a150a34042866483a083a0524380a340321053a84385a285a185405154805380318082508150))).map Grid.toRows)
private def box36653_14_gram597_run0 : Option (Grid 11) := box36653_14_gram597_run0Rows.map Grid.ofRows
private theorem box36653_14_gram597_run0_eq : (box36653_14_gram595_right.bind (run row36653Orientation.signs 8 0xa0515041a150a140a4205420a084a2544263a043643254a1405154a0a4804380a150a340324042864385a084a083643254a14251405154a0a150a34042866483a083a0524380a340321053a84385a285a185405154805380318082508150)) = box36653_14_gram597_run0 := by decide +kernel

private def box36653_14_gram597_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram597_run0.bind (run row36653Orientation.signs 8 0xa0515041a150a140a4205420a084a2544263a043643254a1405154a0a4804380a150a340324042864385a084a083643254a14251405154a0a150a34042866483a083a0524380a340321053a84385))).map Grid.toRows)
private def box36653_14_gram597_run8 : Option (Grid 11) := box36653_14_gram597_run8Rows.map Grid.ofRows
private theorem box36653_14_gram597_run8_eq : (box36653_14_gram597_run0.bind (run row36653Orientation.signs 8 0xa0515041a150a140a4205420a084a2544263a043643254a1405154a0a4804380a150a340324042864385a084a083643254a14251405154a0a150a34042866483a083a0524380a340321053a84385)) = box36653_14_gram597_run8 := by decide +kernel

private def box36653_14_gram597_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram597_run8.bind (run row36653Orientation.signs 8 0xa0515041a150a140a4205420a084a2544263a043643254a1405154a0a4804380a150a340324042864385a084a083643254a14251405154a0a150a3404286))).map Grid.toRows)
private def box36653_14_gram597_run16 : Option (Grid 11) := box36653_14_gram597_run16Rows.map Grid.ofRows
private theorem box36653_14_gram597_run16_eq : (box36653_14_gram597_run8.bind (run row36653Orientation.signs 8 0xa0515041a150a140a4205420a084a2544263a043643254a1405154a0a4804380a150a340324042864385a084a083643254a14251405154a0a150a3404286)) = box36653_14_gram597_run16 := by decide +kernel

private def box36653_14_gram597_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram597_run16.bind (run row36653Orientation.signs 8 0xa0515041a150a140a4205420a084a2544263a043643254a1405154a0a4804380a150a340324042864385a084a083))).map Grid.toRows)
private def box36653_14_gram597_run24 : Option (Grid 11) := box36653_14_gram597_run24Rows.map Grid.ofRows
private theorem box36653_14_gram597_run24_eq : (box36653_14_gram597_run16.bind (run row36653Orientation.signs 8 0xa0515041a150a140a4205420a084a2544263a043643254a1405154a0a4804380a150a340324042864385a084a083)) = box36653_14_gram597_run24 := by decide +kernel

private def box36653_14_gram597_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram597_run24.bind (run row36653Orientation.signs 8 0xa0515041a150a140a4205420a084a2544263a043643254a1405154a0a480))).map Grid.toRows)
private def box36653_14_gram597_run32 : Option (Grid 11) := box36653_14_gram597_run32Rows.map Grid.ofRows
private theorem box36653_14_gram597_run32_eq : (box36653_14_gram597_run24.bind (run row36653Orientation.signs 8 0xa0515041a150a140a4205420a084a2544263a043643254a1405154a0a480)) = box36653_14_gram597_run32 := by decide +kernel

private def box36653_14_gram597_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram597_run32.bind (run row36653Orientation.signs 7 0xa0515041a150a140a4205420a084))).map Grid.toRows)
private def box36653_14_gram597_run40 : Option (Grid 11) := box36653_14_gram597_run40Rows.map Grid.ofRows
private theorem box36653_14_gram597_run40_eq : (box36653_14_gram597_run32.bind (run row36653Orientation.signs 7 0xa0515041a150a140a4205420a084)) = box36653_14_gram597_run40 := by decide +kernel

private theorem box36653_14_gram597_run : box36653_14_gram595_right.bind (run row36653Orientation.signs 47 0xa0515041a150a140a4205420a084a2544263a043643254a1405154a0a4804380a150a340324042864385a084a083643254a14251405154a0a150a34042866483a083a0524380a340321053a84385a285a185405154805380318082508150) = box36653_14_gram597_run40 :=
  run_from_eq row36653Orientation.signs 8 39 0xa0515041a150a140a4205420a084a2544263a043643254a1405154a0a4804380a150a340324042864385a084a083643254a14251405154a0a150a34042866483a083a0524380a340321053a84385a285a185405154805380318082508150 box36653_14_gram597_run0_eq (run_from_eq row36653Orientation.signs 8 31 0xa0515041a150a140a4205420a084a2544263a043643254a1405154a0a4804380a150a340324042864385a084a083643254a14251405154a0a150a34042866483a083a0524380a340321053a84385 box36653_14_gram597_run8_eq (run_from_eq row36653Orientation.signs 8 23 0xa0515041a150a140a4205420a084a2544263a043643254a1405154a0a4804380a150a340324042864385a084a083643254a14251405154a0a150a3404286 box36653_14_gram597_run16_eq (run_from_eq row36653Orientation.signs 8 15 0xa0515041a150a140a4205420a084a2544263a043643254a1405154a0a4804380a150a340324042864385a084a083 box36653_14_gram597_run24_eq (run_from_eq row36653Orientation.signs 8 7 0xa0515041a150a140a4205420a084a2544263a043643254a1405154a0a480 box36653_14_gram597_run32_eq (box36653_14_gram597_run40_eq)))))

def box36653_14_gram597 : Tree 11 := .close 47 0xa0515041a150a140a4205420a084a2544263a043643254a1405154a0a4804380a150a340324042864385a084a083643254a14251405154a0a150a34042866483a083a0524380a340321053a84385a285a185405154805380318082508150
private theorem box36653_14_gram597_checked : box36653_14_gram597.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram595_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram597_run (by decide +kernel)

def box36653_14_gram595 : Tree 11 := .split 5 0x4380a083408340818150 5 8 (-28069434922940) box36653_14_gram596 box36653_14_gram597
private theorem box36653_14_gram595_checked : box36653_14_gram595.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram593_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram595_run box36653_14_gram595_left_eq box36653_14_gram595_right_eq box36653_14_gram596_checked box36653_14_gram597_checked

def box36653_14_gram593 : Tree 11 := .split 2 0xa0522150 0 8 (126695877778564) box36653_14_gram594 box36653_14_gram595
private theorem box36653_14_gram593_checked : box36653_14_gram593.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram592_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram593_run box36653_14_gram593_left_eq box36653_14_gram593_right_eq box36653_14_gram594_checked box36653_14_gram595_checked

private def box36653_14_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram592_right.bind (run row36653Orientation.signs 3 0xa05240512150))).map Grid.toRows)
private def box36653_14_gram598_run0 : Option (Grid 11) := box36653_14_gram598_run0Rows.map Grid.ofRows
private theorem box36653_14_gram598_run0_eq : (box36653_14_gram592_right.bind (run row36653Orientation.signs 3 0xa05240512150)) = box36653_14_gram598_run0 := by decide +kernel

private theorem box36653_14_gram598_run : box36653_14_gram592_right.bind (run row36653Orientation.signs 3 0xa05240512150) = box36653_14_gram598_run0 :=
  box36653_14_gram598_run0_eq

private def box36653_14_gram598_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram598_run0 0 0 0 8 (126695877778564) false).map Grid.toRows)
private def box36653_14_gram598_left : Option (Grid 11) := box36653_14_gram598_leftRows.map Grid.ofRows
private theorem box36653_14_gram598_left_eq : splitChild? row36653Orientation.signs box36653_14_gram598_run0 0 0 0 8 (126695877778564) false = box36653_14_gram598_left := by decide +kernel

private def box36653_14_gram598_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram598_run0 0 0 0 8 (126695877778564) true).map Grid.toRows)
private def box36653_14_gram598_right : Option (Grid 11) := box36653_14_gram598_rightRows.map Grid.ofRows
private theorem box36653_14_gram598_right_eq : splitChild? row36653Orientation.signs box36653_14_gram598_run0 0 0 0 8 (126695877778564) true = box36653_14_gram598_right := by decide +kernel

private def box36653_14_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram598_left.bind (run row36653Orientation.signs 8 0xa451a4805420426340514380324054204263a05264324251405154a04380a240324042866483a083405154a04380a340405154a0a083a340a083a0524380a385a28542514051548053808250))).map Grid.toRows)
private def box36653_14_gram599_run0 : Option (Grid 11) := box36653_14_gram599_run0Rows.map Grid.ofRows
private theorem box36653_14_gram599_run0_eq : (box36653_14_gram598_left.bind (run row36653Orientation.signs 8 0xa451a4805420426340514380324054204263a05264324251405154a04380a240324042866483a083405154a04380a340405154a0a083a340a083a0524380a385a28542514051548053808250)) = box36653_14_gram599_run0 := by decide +kernel

private def box36653_14_gram599_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram599_run0.bind (run row36653Orientation.signs 8 0xa451a4805420426340514380324054204263a05264324251405154a04380a240324042866483a083405154a04380a340405154a0a083a340a083a052))).map Grid.toRows)
private def box36653_14_gram599_run8 : Option (Grid 11) := box36653_14_gram599_run8Rows.map Grid.ofRows
private theorem box36653_14_gram599_run8_eq : (box36653_14_gram599_run0.bind (run row36653Orientation.signs 8 0xa451a4805420426340514380324054204263a05264324251405154a04380a240324042866483a083405154a04380a340405154a0a083a340a083a052)) = box36653_14_gram599_run8 := by decide +kernel

private def box36653_14_gram599_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram599_run8.bind (run row36653Orientation.signs 8 0xa451a4805420426340514380324054204263a05264324251405154a04380a240324042866483a083405154a0))).map Grid.toRows)
private def box36653_14_gram599_run16 : Option (Grid 11) := box36653_14_gram599_run16Rows.map Grid.ofRows
private theorem box36653_14_gram599_run16_eq : (box36653_14_gram599_run8.bind (run row36653Orientation.signs 8 0xa451a4805420426340514380324054204263a05264324251405154a04380a240324042866483a083405154a0)) = box36653_14_gram599_run16 := by decide +kernel

private def box36653_14_gram599_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram599_run16.bind (run row36653Orientation.signs 8 0xa451a4805420426340514380324054204263a05264324251405154a0))).map Grid.toRows)
private def box36653_14_gram599_run24 : Option (Grid 11) := box36653_14_gram599_run24Rows.map Grid.ofRows
private theorem box36653_14_gram599_run24_eq : (box36653_14_gram599_run16.bind (run row36653Orientation.signs 8 0xa451a4805420426340514380324054204263a05264324251405154a0)) = box36653_14_gram599_run24 := by decide +kernel

private def box36653_14_gram599_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram599_run24.bind (run row36653Orientation.signs 6 0xa451a4805420426340514380))).map Grid.toRows)
private def box36653_14_gram599_run32 : Option (Grid 11) := box36653_14_gram599_run32Rows.map Grid.ofRows
private theorem box36653_14_gram599_run32_eq : (box36653_14_gram599_run24.bind (run row36653Orientation.signs 6 0xa451a4805420426340514380)) = box36653_14_gram599_run32 := by decide +kernel

private theorem box36653_14_gram599_run : box36653_14_gram598_left.bind (run row36653Orientation.signs 38 0xa451a4805420426340514380324054204263a05264324251405154a04380a240324042866483a083405154a04380a340405154a0a083a340a083a0524380a385a28542514051548053808250) = box36653_14_gram599_run32 :=
  run_from_eq row36653Orientation.signs 8 30 0xa451a4805420426340514380324054204263a05264324251405154a04380a240324042866483a083405154a04380a340405154a0a083a340a083a0524380a385a28542514051548053808250 box36653_14_gram599_run0_eq (run_from_eq row36653Orientation.signs 8 22 0xa451a4805420426340514380324054204263a05264324251405154a04380a240324042866483a083405154a04380a340405154a0a083a340a083a052 box36653_14_gram599_run8_eq (run_from_eq row36653Orientation.signs 8 14 0xa451a4805420426340514380324054204263a05264324251405154a04380a240324042866483a083405154a0 box36653_14_gram599_run16_eq (run_from_eq row36653Orientation.signs 8 6 0xa451a4805420426340514380324054204263a05264324251405154a0 box36653_14_gram599_run24_eq (box36653_14_gram599_run32_eq))))

def box36653_14_gram599 : Tree 11 := .close 38 0xa451a4805420426340514380324054204263a05264324251405154a04380a240324042866483a083405154a04380a340405154a0a083a340a083a0524380a385a28542514051548053808250
private theorem box36653_14_gram599_checked : box36653_14_gram599.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram598_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram599_run (by decide +kernel)

private def box36653_14_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram598_right.bind (run row36653Orientation.signs 7 0xa083a38553804380531040833180))).map Grid.toRows)
private def box36653_14_gram600_run0 : Option (Grid 11) := box36653_14_gram600_run0Rows.map Grid.ofRows
private theorem box36653_14_gram600_run0_eq : (box36653_14_gram598_right.bind (run row36653Orientation.signs 7 0xa083a38553804380531040833180)) = box36653_14_gram600_run0 := by decide +kernel

private theorem box36653_14_gram600_run : box36653_14_gram598_right.bind (run row36653Orientation.signs 7 0xa083a38553804380531040833180) = box36653_14_gram600_run0 :=
  box36653_14_gram600_run0_eq

private def box36653_14_gram600_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram600_run0 0 0 5 8 (-28069434922940) false).map Grid.toRows)
private def box36653_14_gram600_left : Option (Grid 11) := box36653_14_gram600_leftRows.map Grid.ofRows
private theorem box36653_14_gram600_left_eq : splitChild? row36653Orientation.signs box36653_14_gram600_run0 0 0 5 8 (-28069434922940) false = box36653_14_gram600_left := by decide +kernel

private def box36653_14_gram600_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram600_run0 0 0 5 8 (-28069434922940) true).map Grid.toRows)
private def box36653_14_gram600_right : Option (Grid 11) := box36653_14_gram600_rightRows.map Grid.ofRows
private theorem box36653_14_gram600_right_eq : splitChild? row36653Orientation.signs box36653_14_gram600_run0 0 0 5 8 (-28069434922940) true = box36653_14_gram600_right := by decide +kernel

private def box36653_14_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram600_left.bind (run row36653Orientation.signs 8 0x80535380853053a8a340a052408181504385a2855083825053a8a385a083508353a8a3855380))).map Grid.toRows)
private def box36653_14_gram601_run0 : Option (Grid 11) := box36653_14_gram601_run0Rows.map Grid.ofRows
private theorem box36653_14_gram601_run0_eq : (box36653_14_gram600_left.bind (run row36653Orientation.signs 8 0x80535380853053a8a340a052408181504385a2855083825053a8a385a083508353a8a3855380)) = box36653_14_gram601_run0 := by decide +kernel

private def box36653_14_gram601_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram601_run0.bind (run row36653Orientation.signs 8 0x80535380853053a8a340a052408181504385a2855083))).map Grid.toRows)
private def box36653_14_gram601_run8 : Option (Grid 11) := box36653_14_gram601_run8Rows.map Grid.ofRows
private theorem box36653_14_gram601_run8_eq : (box36653_14_gram601_run0.bind (run row36653Orientation.signs 8 0x80535380853053a8a340a052408181504385a2855083)) = box36653_14_gram601_run8 := by decide +kernel

private def box36653_14_gram601_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram601_run8.bind (run row36653Orientation.signs 3 0x805353808530))).map Grid.toRows)
private def box36653_14_gram601_run16 : Option (Grid 11) := box36653_14_gram601_run16Rows.map Grid.ofRows
private theorem box36653_14_gram601_run16_eq : (box36653_14_gram601_run8.bind (run row36653Orientation.signs 3 0x805353808530)) = box36653_14_gram601_run16 := by decide +kernel

private theorem box36653_14_gram601_run : box36653_14_gram600_left.bind (run row36653Orientation.signs 19 0x80535380853053a8a340a052408181504385a2855083825053a8a385a083508353a8a3855380) = box36653_14_gram601_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x80535380853053a8a340a052408181504385a2855083825053a8a385a083508353a8a3855380 box36653_14_gram601_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x80535380853053a8a340a052408181504385a2855083 box36653_14_gram601_run8_eq (box36653_14_gram601_run16_eq))

def box36653_14_gram601 : Tree 11 := .close 19 0x80535380853053a8a340a052408181504385a2855083825053a8a385a083508353a8a3855380
private theorem box36653_14_gram601_checked : box36653_14_gram601.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram600_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram601_run (by decide +kernel)

private def box36653_14_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram600_right.bind (run row36653Orientation.signs 8 0x4362425132405420541042636432405154a043803240428643856483a083a05240514380a340421054a853a84385a2854051548053808250))).map Grid.toRows)
private def box36653_14_gram602_run0 : Option (Grid 11) := box36653_14_gram602_run0Rows.map Grid.ofRows
private theorem box36653_14_gram602_run0_eq : (box36653_14_gram600_right.bind (run row36653Orientation.signs 8 0x4362425132405420541042636432405154a043803240428643856483a083a05240514380a340421054a853a84385a2854051548053808250)) = box36653_14_gram602_run0 := by decide +kernel

private def box36653_14_gram602_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram602_run0.bind (run row36653Orientation.signs 8 0x4362425132405420541042636432405154a043803240428643856483a083a05240514380a3404210))).map Grid.toRows)
private def box36653_14_gram602_run8 : Option (Grid 11) := box36653_14_gram602_run8Rows.map Grid.ofRows
private theorem box36653_14_gram602_run8_eq : (box36653_14_gram602_run0.bind (run row36653Orientation.signs 8 0x4362425132405420541042636432405154a043803240428643856483a083a05240514380a3404210)) = box36653_14_gram602_run8 := by decide +kernel

private def box36653_14_gram602_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram602_run8.bind (run row36653Orientation.signs 8 0x4362425132405420541042636432405154a0438032404286))).map Grid.toRows)
private def box36653_14_gram602_run16 : Option (Grid 11) := box36653_14_gram602_run16Rows.map Grid.ofRows
private theorem box36653_14_gram602_run16_eq : (box36653_14_gram602_run8.bind (run row36653Orientation.signs 8 0x4362425132405420541042636432405154a0438032404286)) = box36653_14_gram602_run16 := by decide +kernel

private def box36653_14_gram602_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram602_run16.bind (run row36653Orientation.signs 4 0x4362425132405420))).map Grid.toRows)
private def box36653_14_gram602_run24 : Option (Grid 11) := box36653_14_gram602_run24Rows.map Grid.ofRows
private theorem box36653_14_gram602_run24_eq : (box36653_14_gram602_run16.bind (run row36653Orientation.signs 4 0x4362425132405420)) = box36653_14_gram602_run24 := by decide +kernel

private theorem box36653_14_gram602_run : box36653_14_gram600_right.bind (run row36653Orientation.signs 28 0x4362425132405420541042636432405154a043803240428643856483a083a05240514380a340421054a853a84385a2854051548053808250) = box36653_14_gram602_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x4362425132405420541042636432405154a043803240428643856483a083a05240514380a340421054a853a84385a2854051548053808250 box36653_14_gram602_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x4362425132405420541042636432405154a043803240428643856483a083a05240514380a3404210 box36653_14_gram602_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x4362425132405420541042636432405154a0438032404286 box36653_14_gram602_run16_eq (box36653_14_gram602_run24_eq)))

def box36653_14_gram602 : Tree 11 := .close 28 0x4362425132405420541042636432405154a043803240428643856483a083a05240514380a340421054a853a84385a2854051548053808250
private theorem box36653_14_gram602_checked : box36653_14_gram602.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram600_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram602_run (by decide +kernel)

def box36653_14_gram600 : Tree 11 := .split 7 0xa083a38553804380531040833180 5 8 (-28069434922940) box36653_14_gram601 box36653_14_gram602
private theorem box36653_14_gram600_checked : box36653_14_gram600.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram598_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram600_run box36653_14_gram600_left_eq box36653_14_gram600_right_eq box36653_14_gram601_checked box36653_14_gram602_checked

def box36653_14_gram598 : Tree 11 := .split 3 0xa05240512150 0 8 (126695877778564) box36653_14_gram599 box36653_14_gram600
private theorem box36653_14_gram598_checked : box36653_14_gram598.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram592_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram598_run box36653_14_gram598_left_eq box36653_14_gram598_right_eq box36653_14_gram599_checked box36653_14_gram600_checked

def box36653_14_gram592 : Tree 11 := .split 2 0x53a8a285 0 5 (126695877778564) box36653_14_gram593 box36653_14_gram598
private theorem box36653_14_gram592_checked : box36653_14_gram592.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram562_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram592_run box36653_14_gram592_left_eq box36653_14_gram592_right_eq box36653_14_gram593_checked box36653_14_gram598_checked

def box36653_14_gram562 : Tree 11 := .split 0 0x0 5 8 (-52726045636846) box36653_14_gram563 box36653_14_gram592
theorem box36653_14_gram562_checked : box36653_14_gram562.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram561_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram562_run box36653_14_gram562_left_eq box36653_14_gram562_right_eq box36653_14_gram563_checked box36653_14_gram592_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
