module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

/-! # Gram checks for row 27686 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_7_gram499_run : box27686_7_gram498_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram498_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram498_left

private def box27686_7_gram499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram498_left 0 0 1 10 (64341176766531) false).map Grid.toRows)
private def box27686_7_gram499_left : Option (Grid 12) := box27686_7_gram499_leftRows.map Grid.ofRows
private theorem box27686_7_gram499_left_eq : splitChild? row27686Orientation.signs box27686_7_gram498_left 0 0 1 10 (64341176766531) false = box27686_7_gram499_left := by decide +kernel

private def box27686_7_gram499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram498_left 0 0 1 10 (64341176766531) true).map Grid.toRows)
private def box27686_7_gram499_right : Option (Grid 12) := box27686_7_gram499_rightRows.map Grid.ofRows
private theorem box27686_7_gram499_right_eq : splitChild? row27686Orientation.signs box27686_7_gram498_left 0 0 1 10 (64341176766531) true = box27686_7_gram499_right := by decide +kernel

private theorem box27686_7_gram500_run : box27686_7_gram499_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram499_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram499_left

private def box27686_7_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram499_left 0 0 3 7 (84636757684777) false).map Grid.toRows)
private def box27686_7_gram500_left : Option (Grid 12) := box27686_7_gram500_leftRows.map Grid.ofRows
private theorem box27686_7_gram500_left_eq : splitChild? row27686Orientation.signs box27686_7_gram499_left 0 0 3 7 (84636757684777) false = box27686_7_gram500_left := by decide +kernel

private def box27686_7_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram499_left 0 0 3 7 (84636757684777) true).map Grid.toRows)
private def box27686_7_gram500_right : Option (Grid 12) := box27686_7_gram500_rightRows.map Grid.ofRows
private theorem box27686_7_gram500_right_eq : splitChild? row27686Orientation.signs box27686_7_gram499_left 0 0 3 7 (84636757684777) true = box27686_7_gram500_right := by decide +kernel

private theorem box27686_7_gram501_run : box27686_7_gram500_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram500_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram500_left

private def box27686_7_gram501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram500_left 0 0 1 7 (-87828585099818) false).map Grid.toRows)
private def box27686_7_gram501_left : Option (Grid 12) := box27686_7_gram501_leftRows.map Grid.ofRows
private theorem box27686_7_gram501_left_eq : splitChild? row27686Orientation.signs box27686_7_gram500_left 0 0 1 7 (-87828585099818) false = box27686_7_gram501_left := by decide +kernel

private def box27686_7_gram501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram500_left 0 0 1 7 (-87828585099818) true).map Grid.toRows)
private def box27686_7_gram501_right : Option (Grid 12) := box27686_7_gram501_rightRows.map Grid.ofRows
private theorem box27686_7_gram501_right_eq : splitChild? row27686Orientation.signs box27686_7_gram500_left 0 0 1 7 (-87828585099818) true = box27686_7_gram501_right := by decide +kernel

private def box27686_7_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram501_left.bind (run row27686Orientation.signs 5 0x32102130327197317031))).map Grid.toRows)
private def box27686_7_gram502_run0 : Option (Grid 12) := box27686_7_gram502_run0Rows.map Grid.ofRows
private theorem box27686_7_gram502_run0_eq : (box27686_7_gram501_left.bind (run row27686Orientation.signs 5 0x32102130327197317031)) = box27686_7_gram502_run0 := by decide +kernel

private theorem box27686_7_gram502_run : box27686_7_gram501_left.bind (run row27686Orientation.signs 5 0x32102130327197317031) = box27686_7_gram502_run0 :=
  box27686_7_gram502_run0_eq

private def box27686_7_gram502_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram502_run0 0 0 1 10 (40853768433245) false).map Grid.toRows)
private def box27686_7_gram502_left : Option (Grid 12) := box27686_7_gram502_leftRows.map Grid.ofRows
private theorem box27686_7_gram502_left_eq : splitChild? row27686Orientation.signs box27686_7_gram502_run0 0 0 1 10 (40853768433245) false = box27686_7_gram502_left := by decide +kernel

private def box27686_7_gram502_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram502_run0 0 0 1 10 (40853768433245) true).map Grid.toRows)
private def box27686_7_gram502_right : Option (Grid 12) := box27686_7_gram502_rightRows.map Grid.ofRows
private theorem box27686_7_gram502_right_eq : splitChild? row27686Orientation.signs box27686_7_gram502_run0 0 0 1 10 (40853768433245) true = box27686_7_gram502_right := by decide +kernel

private def box27686_7_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram502_left.bind (run row27686Orientation.signs 6 0x8490983084a7807387a1a471))).map Grid.toRows)
private def box27686_7_gram503_run0 : Option (Grid 12) := box27686_7_gram503_run0Rows.map Grid.ofRows
private theorem box27686_7_gram503_run0_eq : (box27686_7_gram502_left.bind (run row27686Orientation.signs 6 0x8490983084a7807387a1a471)) = box27686_7_gram503_run0 := by decide +kernel

private theorem box27686_7_gram503_run : box27686_7_gram502_left.bind (run row27686Orientation.signs 6 0x8490983084a7807387a1a471) = box27686_7_gram503_run0 :=
  box27686_7_gram503_run0_eq

def box27686_7_gram503 : Tree 12 := .close 6 0x8490983084a7807387a1a471
private theorem box27686_7_gram503_checked : box27686_7_gram503.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram502_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram503_run (by decide +kernel)

private def box27686_7_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram502_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471))).map Grid.toRows)
private def box27686_7_gram504_run0 : Option (Grid 12) := box27686_7_gram504_run0Rows.map Grid.ofRows
private theorem box27686_7_gram504_run0_eq : (box27686_7_gram502_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471)) = box27686_7_gram504_run0 := by decide +kernel

private theorem box27686_7_gram504_run : box27686_7_gram502_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471) = box27686_7_gram504_run0 :=
  box27686_7_gram504_run0_eq

private def box27686_7_gram504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram504_run0 0 0 3 7 (72573870776630) false).map Grid.toRows)
private def box27686_7_gram504_left : Option (Grid 12) := box27686_7_gram504_leftRows.map Grid.ofRows
private theorem box27686_7_gram504_left_eq : splitChild? row27686Orientation.signs box27686_7_gram504_run0 0 0 3 7 (72573870776630) false = box27686_7_gram504_left := by decide +kernel

private def box27686_7_gram504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram504_run0 0 0 3 7 (72573870776630) true).map Grid.toRows)
private def box27686_7_gram504_right : Option (Grid 12) := box27686_7_gram504_rightRows.map Grid.ofRows
private theorem box27686_7_gram504_right_eq : splitChild? row27686Orientation.signs box27686_7_gram504_run0 0 0 3 7 (72573870776630) true = box27686_7_gram504_right := by decide +kernel

private def box27686_7_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram504_left.bind (run row27686Orientation.signs 12 0x97809840974084a7807387a1403187a38493a37143717031))).map Grid.toRows)
private def box27686_7_gram505_run0 : Option (Grid 12) := box27686_7_gram505_run0Rows.map Grid.ofRows
private theorem box27686_7_gram505_run0_eq : (box27686_7_gram504_left.bind (run row27686Orientation.signs 12 0x97809840974084a7807387a1403187a38493a37143717031)) = box27686_7_gram505_run0 := by decide +kernel

private theorem box27686_7_gram505_run : box27686_7_gram504_left.bind (run row27686Orientation.signs 12 0x97809840974084a7807387a1403187a38493a37143717031) = box27686_7_gram505_run0 :=
  box27686_7_gram505_run0_eq

def box27686_7_gram505 : Tree 12 := .close 12 0x97809840974084a7807387a1403187a38493a37143717031
private theorem box27686_7_gram505_checked : box27686_7_gram505.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram504_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram505_run (by decide +kernel)

private def box27686_7_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram504_right.bind (run row27686Orientation.signs 22 0x817484938173847287a198714271872182a142a1a27197412130321081a7a273827391732173437132718731))).map Grid.toRows)
private def box27686_7_gram506_run0 : Option (Grid 12) := box27686_7_gram506_run0Rows.map Grid.ofRows
private theorem box27686_7_gram506_run0_eq : (box27686_7_gram504_right.bind (run row27686Orientation.signs 22 0x817484938173847287a198714271872182a142a1a27197412130321081a7a273827391732173437132718731)) = box27686_7_gram506_run0 := by decide +kernel

private theorem box27686_7_gram506_run : box27686_7_gram504_right.bind (run row27686Orientation.signs 22 0x817484938173847287a198714271872182a142a1a27197412130321081a7a273827391732173437132718731) = box27686_7_gram506_run0 :=
  box27686_7_gram506_run0_eq

def box27686_7_gram506 : Tree 12 := .close 22 0x817484938173847287a198714271872182a142a1a27197412130321081a7a273827391732173437132718731
private theorem box27686_7_gram506_checked : box27686_7_gram506.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram504_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram506_run (by decide +kernel)

def box27686_7_gram504 : Tree 12 := .split 4 0xa341435154a1a471 3 7 (72573870776630) box27686_7_gram505 box27686_7_gram506
private theorem box27686_7_gram504_checked : box27686_7_gram504.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram502_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram504_run box27686_7_gram504_left_eq box27686_7_gram504_right_eq box27686_7_gram505_checked box27686_7_gram506_checked

def box27686_7_gram502 : Tree 12 := .split 5 0x32102130327197317031 1 10 (40853768433245) box27686_7_gram503 box27686_7_gram504
private theorem box27686_7_gram502_checked : box27686_7_gram502.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram501_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram502_run box27686_7_gram502_left_eq box27686_7_gram502_right_eq box27686_7_gram503_checked box27686_7_gram504_checked

private def box27686_7_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram501_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a1a47184717031))).map Grid.toRows)
private def box27686_7_gram507_run0 : Option (Grid 12) := box27686_7_gram507_run0Rows.map Grid.ofRows
private theorem box27686_7_gram507_run0_eq : (box27686_7_gram501_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a1a47184717031)) = box27686_7_gram507_run0 := by decide +kernel

private theorem box27686_7_gram507_run : box27686_7_gram501_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a1a47184717031) = box27686_7_gram507_run0 :=
  box27686_7_gram507_run0_eq

def box27686_7_gram507 : Tree 12 := .close 9 0x87418490984084a7807387a1a47184717031
private theorem box27686_7_gram507_checked : box27686_7_gram507.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram501_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram507_run (by decide +kernel)

def box27686_7_gram501 : Tree 12 := .split 0 0x0 1 7 (-87828585099818) box27686_7_gram502 box27686_7_gram507
private theorem box27686_7_gram501_checked : box27686_7_gram501.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram500_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram501_run box27686_7_gram501_left_eq box27686_7_gram501_right_eq box27686_7_gram502_checked box27686_7_gram507_checked

private theorem box27686_7_gram508_run : box27686_7_gram500_right.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram500_right :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram500_right

private def box27686_7_gram508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram500_right 0 0 1 7 (-87828585099818) false).map Grid.toRows)
private def box27686_7_gram508_left : Option (Grid 12) := box27686_7_gram508_leftRows.map Grid.ofRows
private theorem box27686_7_gram508_left_eq : splitChild? row27686Orientation.signs box27686_7_gram500_right 0 0 1 7 (-87828585099818) false = box27686_7_gram508_left := by decide +kernel

private def box27686_7_gram508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram500_right 0 0 1 7 (-87828585099818) true).map Grid.toRows)
private def box27686_7_gram508_right : Option (Grid 12) := box27686_7_gram508_rightRows.map Grid.ofRows
private theorem box27686_7_gram508_right_eq : splitChild? row27686Orientation.signs box27686_7_gram500_right 0 0 1 7 (-87828585099818) true = box27686_7_gram508_right := by decide +kernel

private def box27686_7_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram508_left.bind (run row27686Orientation.signs 3 0xa18787a18731))).map Grid.toRows)
private def box27686_7_gram509_run0 : Option (Grid 12) := box27686_7_gram509_run0Rows.map Grid.ofRows
private theorem box27686_7_gram509_run0_eq : (box27686_7_gram508_left.bind (run row27686Orientation.signs 3 0xa18787a18731)) = box27686_7_gram509_run0 := by decide +kernel

private theorem box27686_7_gram509_run : box27686_7_gram508_left.bind (run row27686Orientation.signs 3 0xa18787a18731) = box27686_7_gram509_run0 :=
  box27686_7_gram509_run0_eq

def box27686_7_gram509 : Tree 12 := .close 3 0xa18787a18731
private theorem box27686_7_gram509_checked : box27686_7_gram509.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram508_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram509_run (by decide +kernel)

private def box27686_7_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram508_right.bind (run row27686Orientation.signs 10 0x87418490984084a784938173807387a1a4714371))).map Grid.toRows)
private def box27686_7_gram510_run0 : Option (Grid 12) := box27686_7_gram510_run0Rows.map Grid.ofRows
private theorem box27686_7_gram510_run0_eq : (box27686_7_gram508_right.bind (run row27686Orientation.signs 10 0x87418490984084a784938173807387a1a4714371)) = box27686_7_gram510_run0 := by decide +kernel

private theorem box27686_7_gram510_run : box27686_7_gram508_right.bind (run row27686Orientation.signs 10 0x87418490984084a784938173807387a1a4714371) = box27686_7_gram510_run0 :=
  box27686_7_gram510_run0_eq

def box27686_7_gram510 : Tree 12 := .close 10 0x87418490984084a784938173807387a1a4714371
private theorem box27686_7_gram510_checked : box27686_7_gram510.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram508_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram510_run (by decide +kernel)

def box27686_7_gram508 : Tree 12 := .split 0 0x0 1 7 (-87828585099818) box27686_7_gram509 box27686_7_gram510
private theorem box27686_7_gram508_checked : box27686_7_gram508.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram500_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram508_run box27686_7_gram508_left_eq box27686_7_gram508_right_eq box27686_7_gram509_checked box27686_7_gram510_checked

def box27686_7_gram500 : Tree 12 := .split 0 0x0 3 7 (84636757684777) box27686_7_gram501 box27686_7_gram508
private theorem box27686_7_gram500_checked : box27686_7_gram500.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram499_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram500_run box27686_7_gram500_left_eq box27686_7_gram500_right_eq box27686_7_gram501_checked box27686_7_gram508_checked

private def box27686_7_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram499_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_7_gram511_run0 : Option (Grid 12) := box27686_7_gram511_run0Rows.map Grid.ofRows
private theorem box27686_7_gram511_run0_eq : (box27686_7_gram499_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_7_gram511_run0 := by decide +kernel

private theorem box27686_7_gram511_run : box27686_7_gram499_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_7_gram511_run0 :=
  box27686_7_gram511_run0_eq

private def box27686_7_gram511_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram511_run0 0 0 3 7 (84636757684777) false).map Grid.toRows)
private def box27686_7_gram511_left : Option (Grid 12) := box27686_7_gram511_leftRows.map Grid.ofRows
private theorem box27686_7_gram511_left_eq : splitChild? row27686Orientation.signs box27686_7_gram511_run0 0 0 3 7 (84636757684777) false = box27686_7_gram511_left := by decide +kernel

private def box27686_7_gram511_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram511_run0 0 0 3 7 (84636757684777) true).map Grid.toRows)
private def box27686_7_gram511_right : Option (Grid 12) := box27686_7_gram511_rightRows.map Grid.ofRows
private theorem box27686_7_gram511_right_eq : splitChild? row27686Orientation.signs box27686_7_gram511_run0 0 0 3 7 (84636757684777) true = box27686_7_gram511_right := by decide +kernel

private theorem box27686_7_gram512_run : box27686_7_gram511_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram511_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram511_left

private def box27686_7_gram512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram511_left 0 0 1 7 (-87828585099818) false).map Grid.toRows)
private def box27686_7_gram512_left : Option (Grid 12) := box27686_7_gram512_leftRows.map Grid.ofRows
private theorem box27686_7_gram512_left_eq : splitChild? row27686Orientation.signs box27686_7_gram511_left 0 0 1 7 (-87828585099818) false = box27686_7_gram512_left := by decide +kernel

private def box27686_7_gram512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram511_left 0 0 1 7 (-87828585099818) true).map Grid.toRows)
private def box27686_7_gram512_right : Option (Grid 12) := box27686_7_gram512_rightRows.map Grid.ofRows
private theorem box27686_7_gram512_right_eq : splitChild? row27686Orientation.signs box27686_7_gram511_left 0 0 1 7 (-87828585099818) true = box27686_7_gram512_right := by decide +kernel

private def box27686_7_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram512_left.bind (run row27686Orientation.signs 3 0x973187317031))).map Grid.toRows)
private def box27686_7_gram513_run0 : Option (Grid 12) := box27686_7_gram513_run0Rows.map Grid.ofRows
private theorem box27686_7_gram513_run0_eq : (box27686_7_gram512_left.bind (run row27686Orientation.signs 3 0x973187317031)) = box27686_7_gram513_run0 := by decide +kernel

private theorem box27686_7_gram513_run : box27686_7_gram512_left.bind (run row27686Orientation.signs 3 0x973187317031) = box27686_7_gram513_run0 :=
  box27686_7_gram513_run0_eq

private def box27686_7_gram513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram513_run0 0 0 1 10 (87828585099816) false).map Grid.toRows)
private def box27686_7_gram513_left : Option (Grid 12) := box27686_7_gram513_leftRows.map Grid.ofRows
private theorem box27686_7_gram513_left_eq : splitChild? row27686Orientation.signs box27686_7_gram513_run0 0 0 1 10 (87828585099816) false = box27686_7_gram513_left := by decide +kernel

private def box27686_7_gram513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram513_run0 0 0 1 10 (87828585099816) true).map Grid.toRows)
private def box27686_7_gram513_right : Option (Grid 12) := box27686_7_gram513_rightRows.map Grid.ofRows
private theorem box27686_7_gram513_right_eq : splitChild? row27686Orientation.signs box27686_7_gram513_run0 0 0 1 10 (87828585099816) true = box27686_7_gram513_right := by decide +kernel

private def box27686_7_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram513_left.bind (run row27686Orientation.signs 9 0xa341403143714351a051507375a154a1a471))).map Grid.toRows)
private def box27686_7_gram514_run0 : Option (Grid 12) := box27686_7_gram514_run0Rows.map Grid.ofRows
private theorem box27686_7_gram514_run0_eq : (box27686_7_gram513_left.bind (run row27686Orientation.signs 9 0xa341403143714351a051507375a154a1a471)) = box27686_7_gram514_run0 := by decide +kernel

private theorem box27686_7_gram514_run : box27686_7_gram513_left.bind (run row27686Orientation.signs 9 0xa341403143714351a051507375a154a1a471) = box27686_7_gram514_run0 :=
  box27686_7_gram514_run0_eq

private def box27686_7_gram514_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram514_run0 0 0 3 7 (72573870776630) false).map Grid.toRows)
private def box27686_7_gram514_left : Option (Grid 12) := box27686_7_gram514_leftRows.map Grid.ofRows
private theorem box27686_7_gram514_left_eq : splitChild? row27686Orientation.signs box27686_7_gram514_run0 0 0 3 7 (72573870776630) false = box27686_7_gram514_left := by decide +kernel

private def box27686_7_gram514_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram514_run0 0 0 3 7 (72573870776630) true).map Grid.toRows)
private def box27686_7_gram514_right : Option (Grid 12) := box27686_7_gram514_rightRows.map Grid.ofRows
private theorem box27686_7_gram514_right_eq : splitChild? row27686Orientation.signs box27686_7_gram514_run0 0 0 3 7 (72573870776630) true = box27686_7_gram514_right := by decide +kernel

private def box27686_7_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram514_left.bind (run row27686Orientation.signs 19 0x81979187718491748174849397838473817387a19840974084a787a384938073a37143717031))).map Grid.toRows)
private def box27686_7_gram515_run0 : Option (Grid 12) := box27686_7_gram515_run0Rows.map Grid.ofRows
private theorem box27686_7_gram515_run0_eq : (box27686_7_gram514_left.bind (run row27686Orientation.signs 19 0x81979187718491748174849397838473817387a19840974084a787a384938073a37143717031)) = box27686_7_gram515_run0 := by decide +kernel

private theorem box27686_7_gram515_run : box27686_7_gram514_left.bind (run row27686Orientation.signs 19 0x81979187718491748174849397838473817387a19840974084a787a384938073a37143717031) = box27686_7_gram515_run0 :=
  box27686_7_gram515_run0_eq

def box27686_7_gram515 : Tree 12 := .close 19 0x81979187718491748174849397838473817387a19840974084a787a384938073a37143717031
private theorem box27686_7_gram515_checked : box27686_7_gram515.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram514_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram515_run (by decide +kernel)

private def box27686_7_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram514_right.bind (run row27686Orientation.signs 15 0x81979187917497837183817387a187a097409830a0738073a37187317031))).map Grid.toRows)
private def box27686_7_gram516_run0 : Option (Grid 12) := box27686_7_gram516_run0Rows.map Grid.ofRows
private theorem box27686_7_gram516_run0_eq : (box27686_7_gram514_right.bind (run row27686Orientation.signs 15 0x81979187917497837183817387a187a097409830a0738073a37187317031)) = box27686_7_gram516_run0 := by decide +kernel

private theorem box27686_7_gram516_run : box27686_7_gram514_right.bind (run row27686Orientation.signs 15 0x81979187917497837183817387a187a097409830a0738073a37187317031) = box27686_7_gram516_run0 :=
  box27686_7_gram516_run0_eq

def box27686_7_gram516 : Tree 12 := .close 15 0x81979187917497837183817387a187a097409830a0738073a37187317031
private theorem box27686_7_gram516_checked : box27686_7_gram516.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram514_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram516_run (by decide +kernel)

def box27686_7_gram514 : Tree 12 := .split 9 0xa341403143714351a051507375a154a1a471 3 7 (72573870776630) box27686_7_gram515 box27686_7_gram516
private theorem box27686_7_gram514_checked : box27686_7_gram514.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram513_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram514_run box27686_7_gram514_left_eq box27686_7_gram514_right_eq box27686_7_gram515_checked box27686_7_gram516_checked

private def box27686_7_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram513_right.bind (run row27686Orientation.signs 8 0xa3414351a051507375a154a1a471a941))).map Grid.toRows)
private def box27686_7_gram517_run0 : Option (Grid 12) := box27686_7_gram517_run0Rows.map Grid.ofRows
private theorem box27686_7_gram517_run0_eq : (box27686_7_gram513_right.bind (run row27686Orientation.signs 8 0xa3414351a051507375a154a1a471a941)) = box27686_7_gram517_run0 := by decide +kernel

private theorem box27686_7_gram517_run : box27686_7_gram513_right.bind (run row27686Orientation.signs 8 0xa3414351a051507375a154a1a471a941) = box27686_7_gram517_run0 :=
  box27686_7_gram517_run0_eq

private def box27686_7_gram517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram517_run0 0 0 3 7 (72573870776630) false).map Grid.toRows)
private def box27686_7_gram517_left : Option (Grid 12) := box27686_7_gram517_leftRows.map Grid.ofRows
private theorem box27686_7_gram517_left_eq : splitChild? row27686Orientation.signs box27686_7_gram517_run0 0 0 3 7 (72573870776630) false = box27686_7_gram517_left := by decide +kernel

private def box27686_7_gram517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram517_run0 0 0 3 7 (72573870776630) true).map Grid.toRows)
private def box27686_7_gram517_right : Option (Grid 12) := box27686_7_gram517_rightRows.map Grid.ofRows
private theorem box27686_7_gram517_right_eq : splitChild? row27686Orientation.signs box27686_7_gram517_run0 0 0 3 7 (72573870776630) true = box27686_7_gram517_right := by decide +kernel

private def box27686_7_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram517_left.bind (run row27686Orientation.signs 18 0x9074978387a198a0983087a3a983a0738073a3414031a940983087a38073a37143717031))).map Grid.toRows)
private def box27686_7_gram518_run0 : Option (Grid 12) := box27686_7_gram518_run0Rows.map Grid.ofRows
private theorem box27686_7_gram518_run0_eq : (box27686_7_gram517_left.bind (run row27686Orientation.signs 18 0x9074978387a198a0983087a3a983a0738073a3414031a940983087a38073a37143717031)) = box27686_7_gram518_run0 := by decide +kernel

private theorem box27686_7_gram518_run : box27686_7_gram517_left.bind (run row27686Orientation.signs 18 0x9074978387a198a0983087a3a983a0738073a3414031a940983087a38073a37143717031) = box27686_7_gram518_run0 :=
  box27686_7_gram518_run0_eq

def box27686_7_gram518 : Tree 12 := .close 18 0x9074978387a198a0983087a3a983a0738073a3414031a940983087a38073a37143717031
private theorem box27686_7_gram518_checked : box27686_7_gram518.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram517_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram518_run (by decide +kernel)

private def box27686_7_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram517_right.bind (run row27686Orientation.signs 16 0x9074978387a19841403187a084a0984084a784939173a0738073437187317031))).map Grid.toRows)
private def box27686_7_gram519_run0 : Option (Grid 12) := box27686_7_gram519_run0Rows.map Grid.ofRows
private theorem box27686_7_gram519_run0_eq : (box27686_7_gram517_right.bind (run row27686Orientation.signs 16 0x9074978387a19841403187a084a0984084a784939173a0738073437187317031)) = box27686_7_gram519_run0 := by decide +kernel

private theorem box27686_7_gram519_run : box27686_7_gram517_right.bind (run row27686Orientation.signs 16 0x9074978387a19841403187a084a0984084a784939173a0738073437187317031) = box27686_7_gram519_run0 :=
  box27686_7_gram519_run0_eq

def box27686_7_gram519 : Tree 12 := .close 16 0x9074978387a19841403187a084a0984084a784939173a0738073437187317031
private theorem box27686_7_gram519_checked : box27686_7_gram519.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram517_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram519_run (by decide +kernel)

def box27686_7_gram517 : Tree 12 := .split 8 0xa3414351a051507375a154a1a471a941 3 7 (72573870776630) box27686_7_gram518 box27686_7_gram519
private theorem box27686_7_gram517_checked : box27686_7_gram517.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram513_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram517_run box27686_7_gram517_left_eq box27686_7_gram517_right_eq box27686_7_gram518_checked box27686_7_gram519_checked

def box27686_7_gram513 : Tree 12 := .split 3 0x973187317031 1 10 (87828585099816) box27686_7_gram514 box27686_7_gram517
private theorem box27686_7_gram513_checked : box27686_7_gram513.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram512_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram513_run box27686_7_gram513_left_eq box27686_7_gram513_right_eq box27686_7_gram514_checked box27686_7_gram517_checked

private def box27686_7_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram512_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_7_gram520_run0 : Option (Grid 12) := box27686_7_gram520_run0Rows.map Grid.ofRows
private theorem box27686_7_gram520_run0_eq : (box27686_7_gram512_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_7_gram520_run0 := by decide +kernel

private theorem box27686_7_gram520_run : box27686_7_gram512_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_7_gram520_run0 :=
  box27686_7_gram520_run0_eq

private def box27686_7_gram520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram520_run0 0 0 1 10 (87828585099816) false).map Grid.toRows)
private def box27686_7_gram520_left : Option (Grid 12) := box27686_7_gram520_leftRows.map Grid.ofRows
private theorem box27686_7_gram520_left_eq : splitChild? row27686Orientation.signs box27686_7_gram520_run0 0 0 1 10 (87828585099816) false = box27686_7_gram520_left := by decide +kernel

private def box27686_7_gram520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram520_run0 0 0 1 10 (87828585099816) true).map Grid.toRows)
private def box27686_7_gram520_right : Option (Grid 12) := box27686_7_gram520_rightRows.map Grid.ofRows
private theorem box27686_7_gram520_right_eq : splitChild? row27686Orientation.signs box27686_7_gram520_run0 0 0 1 10 (87828585099816) true = box27686_7_gram520_right := by decide +kernel

private def box27686_7_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram520_left.bind (run row27686Orientation.signs 7 0x81748490983084a7807387a1a471))).map Grid.toRows)
private def box27686_7_gram521_run0 : Option (Grid 12) := box27686_7_gram521_run0Rows.map Grid.ofRows
private theorem box27686_7_gram521_run0_eq : (box27686_7_gram520_left.bind (run row27686Orientation.signs 7 0x81748490983084a7807387a1a471)) = box27686_7_gram521_run0 := by decide +kernel

private theorem box27686_7_gram521_run : box27686_7_gram520_left.bind (run row27686Orientation.signs 7 0x81748490983084a7807387a1a471) = box27686_7_gram521_run0 :=
  box27686_7_gram521_run0_eq

def box27686_7_gram521 : Tree 12 := .close 7 0x81748490983084a7807387a1a471
private theorem box27686_7_gram521_checked : box27686_7_gram521.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram520_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram521_run (by decide +kernel)

private def box27686_7_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram520_right.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_7_gram522_run0 : Option (Grid 12) := box27686_7_gram522_run0Rows.map Grid.ofRows
private theorem box27686_7_gram522_run0_eq : (box27686_7_gram520_right.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_7_gram522_run0 := by decide +kernel

private theorem box27686_7_gram522_run : box27686_7_gram520_right.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_7_gram522_run0 :=
  box27686_7_gram522_run0_eq

private def box27686_7_gram522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram522_run0 0 0 3 7 (72573870776630) false).map Grid.toRows)
private def box27686_7_gram522_left : Option (Grid 12) := box27686_7_gram522_leftRows.map Grid.ofRows
private theorem box27686_7_gram522_left_eq : splitChild? row27686Orientation.signs box27686_7_gram522_run0 0 0 3 7 (72573870776630) false = box27686_7_gram522_left := by decide +kernel

private def box27686_7_gram522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram522_run0 0 0 3 7 (72573870776630) true).map Grid.toRows)
private def box27686_7_gram522_right : Option (Grid 12) := box27686_7_gram522_rightRows.map Grid.ofRows
private theorem box27686_7_gram522_right_eq : splitChild? row27686Orientation.signs box27686_7_gram522_run0 0 0 3 7 (72573870776630) true = box27686_7_gram522_right := by decide +kernel

private def box27686_7_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram522_left.bind (run row27686Orientation.signs 14 0xa1848174a48184718741849098308430807387a1403187a3a3714371))).map Grid.toRows)
private def box27686_7_gram523_run0 : Option (Grid 12) := box27686_7_gram523_run0Rows.map Grid.ofRows
private theorem box27686_7_gram523_run0_eq : (box27686_7_gram522_left.bind (run row27686Orientation.signs 14 0xa1848174a48184718741849098308430807387a1403187a3a3714371)) = box27686_7_gram523_run0 := by decide +kernel

private theorem box27686_7_gram523_run : box27686_7_gram522_left.bind (run row27686Orientation.signs 14 0xa1848174a48184718741849098308430807387a1403187a3a3714371) = box27686_7_gram523_run0 :=
  box27686_7_gram523_run0_eq

def box27686_7_gram523 : Tree 12 := .close 14 0xa1848174a48184718741849098308430807387a1403187a3a3714371
private theorem box27686_7_gram523_checked : box27686_7_gram523.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram522_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram523_run (by decide +kernel)

private def box27686_7_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram522_right.bind (run row27686Orientation.signs 12 0x817484718741849098308430807387a1403187a3a3714371))).map Grid.toRows)
private def box27686_7_gram524_run0 : Option (Grid 12) := box27686_7_gram524_run0Rows.map Grid.ofRows
private theorem box27686_7_gram524_run0_eq : (box27686_7_gram522_right.bind (run row27686Orientation.signs 12 0x817484718741849098308430807387a1403187a3a3714371)) = box27686_7_gram524_run0 := by decide +kernel

private theorem box27686_7_gram524_run : box27686_7_gram522_right.bind (run row27686Orientation.signs 12 0x817484718741849098308430807387a1403187a3a3714371) = box27686_7_gram524_run0 :=
  box27686_7_gram524_run0_eq

def box27686_7_gram524 : Tree 12 := .close 12 0x817484718741849098308430807387a1403187a3a3714371
private theorem box27686_7_gram524_checked : box27686_7_gram524.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram522_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram524_run (by decide +kernel)

def box27686_7_gram522 : Tree 12 := .split 3 0x435154a1a471 3 7 (72573870776630) box27686_7_gram523 box27686_7_gram524
private theorem box27686_7_gram522_checked : box27686_7_gram522.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram520_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram522_run box27686_7_gram522_left_eq box27686_7_gram522_right_eq box27686_7_gram523_checked box27686_7_gram524_checked

def box27686_7_gram520 : Tree 12 := .split 2 0x84717031 1 10 (87828585099816) box27686_7_gram521 box27686_7_gram522
private theorem box27686_7_gram520_checked : box27686_7_gram520.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram512_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram520_run box27686_7_gram520_left_eq box27686_7_gram520_right_eq box27686_7_gram521_checked box27686_7_gram522_checked

def box27686_7_gram512 : Tree 12 := .split 0 0x0 1 7 (-87828585099818) box27686_7_gram513 box27686_7_gram520
private theorem box27686_7_gram512_checked : box27686_7_gram512.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram511_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram512_run box27686_7_gram512_left_eq box27686_7_gram512_right_eq box27686_7_gram513_checked box27686_7_gram520_checked

private def box27686_7_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram511_right.bind (run row27686Orientation.signs 8 0x321021303210a9412130321021733271))).map Grid.toRows)
private def box27686_7_gram525_run0 : Option (Grid 12) := box27686_7_gram525_run0Rows.map Grid.ofRows
private theorem box27686_7_gram525_run0_eq : (box27686_7_gram511_right.bind (run row27686Orientation.signs 8 0x321021303210a9412130321021733271)) = box27686_7_gram525_run0 := by decide +kernel

private theorem box27686_7_gram525_run : box27686_7_gram511_right.bind (run row27686Orientation.signs 8 0x321021303210a9412130321021733271) = box27686_7_gram525_run0 :=
  box27686_7_gram525_run0_eq

private def box27686_7_gram525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram525_run0 0 0 1 7 (-87828585099818) false).map Grid.toRows)
private def box27686_7_gram525_left : Option (Grid 12) := box27686_7_gram525_leftRows.map Grid.ofRows
private theorem box27686_7_gram525_left_eq : splitChild? row27686Orientation.signs box27686_7_gram525_run0 0 0 1 7 (-87828585099818) false = box27686_7_gram525_left := by decide +kernel

private def box27686_7_gram525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram525_run0 0 0 1 7 (-87828585099818) true).map Grid.toRows)
private def box27686_7_gram525_right : Option (Grid 12) := box27686_7_gram525_rightRows.map Grid.ofRows
private theorem box27686_7_gram525_right_eq : splitChild? row27686Orientation.signs box27686_7_gram525_run0 0 0 1 7 (-87828585099818) true = box27686_7_gram525_right := by decide +kernel

private def box27686_7_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram525_left.bind (run row27686Orientation.signs 32 0xa083a073a382a372a281a27182302130321081a780a4a07387a282a1a481a2718741a32184a0a49084902130321084a7a9838273a0738073a2714031a32198a087a0a94021303210a983a073a2714351a3219830213032108493807370325471a271a05121303210a2732173507375a1a4714371327187317031))).map Grid.toRows)
private def box27686_7_gram526_run0 : Option (Grid 12) := box27686_7_gram526_run0Rows.map Grid.ofRows
private theorem box27686_7_gram526_run0_eq : (box27686_7_gram525_left.bind (run row27686Orientation.signs 32 0xa083a073a382a372a281a27182302130321081a780a4a07387a282a1a481a2718741a32184a0a49084902130321084a7a9838273a0738073a2714031a32198a087a0a94021303210a983a073a2714351a3219830213032108493807370325471a271a05121303210a2732173507375a1a4714371327187317031)) = box27686_7_gram526_run0 := by decide +kernel

private def box27686_7_gram526_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram526_run0.bind (run row27686Orientation.signs 29 0xa083a073a382a372a281a27182302130321081a780a4a07387a282a1a481a2718741a32184a0a49084902130321084a7a9838273a0738073a271))).map Grid.toRows)
private def box27686_7_gram526_run32 : Option (Grid 12) := box27686_7_gram526_run32Rows.map Grid.ofRows
private theorem box27686_7_gram526_run32_eq : (box27686_7_gram526_run0.bind (run row27686Orientation.signs 29 0xa083a073a382a372a281a27182302130321081a780a4a07387a282a1a481a2718741a32184a0a49084902130321084a7a9838273a0738073a271)) = box27686_7_gram526_run32 := by decide +kernel

private theorem box27686_7_gram526_run : box27686_7_gram525_left.bind (run row27686Orientation.signs 61 0xa083a073a382a372a281a27182302130321081a780a4a07387a282a1a481a2718741a32184a0a49084902130321084a7a9838273a0738073a2714031a32198a087a0a94021303210a983a073a2714351a3219830213032108493807370325471a271a05121303210a2732173507375a1a4714371327187317031) = box27686_7_gram526_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0xa083a073a382a372a281a27182302130321081a780a4a07387a282a1a481a2718741a32184a0a49084902130321084a7a9838273a0738073a2714031a32198a087a0a94021303210a983a073a2714351a3219830213032108493807370325471a271a05121303210a2732173507375a1a4714371327187317031 box27686_7_gram526_run0_eq (box27686_7_gram526_run32_eq)

def box27686_7_gram526 : Tree 12 := .close 61 0xa083a073a382a372a281a27182302130321081a780a4a07387a282a1a481a2718741a32184a0a49084902130321084a7a9838273a0738073a2714031a32198a087a0a94021303210a983a073a2714351a3219830213032108493807370325471a271a05121303210a2732173507375a1a4714371327187317031
private theorem box27686_7_gram526_checked : box27686_7_gram526.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram525_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram526_run (by decide +kernel)

private def box27686_7_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram525_right.bind (run row27686Orientation.signs 5 0x84938073437187317031))).map Grid.toRows)
private def box27686_7_gram527_run0 : Option (Grid 12) := box27686_7_gram527_run0Rows.map Grid.ofRows
private theorem box27686_7_gram527_run0_eq : (box27686_7_gram525_right.bind (run row27686Orientation.signs 5 0x84938073437187317031)) = box27686_7_gram527_run0 := by decide +kernel

private theorem box27686_7_gram527_run : box27686_7_gram525_right.bind (run row27686Orientation.signs 5 0x84938073437187317031) = box27686_7_gram527_run0 :=
  box27686_7_gram527_run0_eq

private def box27686_7_gram527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram527_run0 0 0 1 10 (87828585099816) false).map Grid.toRows)
private def box27686_7_gram527_left : Option (Grid 12) := box27686_7_gram527_leftRows.map Grid.ofRows
private theorem box27686_7_gram527_left_eq : splitChild? row27686Orientation.signs box27686_7_gram527_run0 0 0 1 10 (87828585099816) false = box27686_7_gram527_left := by decide +kernel

private def box27686_7_gram527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram527_run0 0 0 1 10 (87828585099816) true).map Grid.toRows)
private def box27686_7_gram527_right : Option (Grid 12) := box27686_7_gram527_rightRows.map Grid.ofRows
private theorem box27686_7_gram527_right_eq : splitChild? row27686Orientation.signs box27686_7_gram527_run0 0 0 1 10 (87828585099816) true = box27686_7_gram527_right := by decide +kernel

private def box27686_7_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram527_left.bind (run row27686Orientation.signs 7 0x87418490984084a78173807387a1))).map Grid.toRows)
private def box27686_7_gram528_run0 : Option (Grid 12) := box27686_7_gram528_run0Rows.map Grid.ofRows
private theorem box27686_7_gram528_run0_eq : (box27686_7_gram527_left.bind (run row27686Orientation.signs 7 0x87418490984084a78173807387a1)) = box27686_7_gram528_run0 := by decide +kernel

private theorem box27686_7_gram528_run : box27686_7_gram527_left.bind (run row27686Orientation.signs 7 0x87418490984084a78173807387a1) = box27686_7_gram528_run0 :=
  box27686_7_gram528_run0_eq

def box27686_7_gram528 : Tree 12 := .close 7 0x87418490984084a78173807387a1
private theorem box27686_7_gram528_checked : box27686_7_gram528.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram527_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram528_run (by decide +kernel)

private def box27686_7_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram527_right.bind (run row27686Orientation.signs 10 0xa051a341984084935073435184a775a154a1a471))).map Grid.toRows)
private def box27686_7_gram529_run0 : Option (Grid 12) := box27686_7_gram529_run0Rows.map Grid.ofRows
private theorem box27686_7_gram529_run0_eq : (box27686_7_gram527_right.bind (run row27686Orientation.signs 10 0xa051a341984084935073435184a775a154a1a471)) = box27686_7_gram529_run0 := by decide +kernel

private theorem box27686_7_gram529_run : box27686_7_gram527_right.bind (run row27686Orientation.signs 10 0xa051a341984084935073435184a775a154a1a471) = box27686_7_gram529_run0 :=
  box27686_7_gram529_run0_eq

private def box27686_7_gram529_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram529_run0 0 0 3 7 (96699644592924) false).map Grid.toRows)
private def box27686_7_gram529_left : Option (Grid 12) := box27686_7_gram529_leftRows.map Grid.ofRows
private theorem box27686_7_gram529_left_eq : splitChild? row27686Orientation.signs box27686_7_gram529_run0 0 0 3 7 (96699644592924) false = box27686_7_gram529_left := by decide +kernel

private def box27686_7_gram529_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram529_run0 0 0 3 7 (96699644592924) true).map Grid.toRows)
private def box27686_7_gram529_right : Option (Grid 12) := box27686_7_gram529_rightRows.map Grid.ofRows
private theorem box27686_7_gram529_right_eq : splitChild? row27686Orientation.signs box27686_7_gram529_run0 0 0 3 7 (96699644592924) true = box27686_7_gram529_right := by decide +kernel

private def box27686_7_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram529_left.bind (run row27686Orientation.signs 8 0x984084a04031a0738073a37143717031))).map Grid.toRows)
private def box27686_7_gram530_run0 : Option (Grid 12) := box27686_7_gram530_run0Rows.map Grid.ofRows
private theorem box27686_7_gram530_run0_eq : (box27686_7_gram529_left.bind (run row27686Orientation.signs 8 0x984084a04031a0738073a37143717031)) = box27686_7_gram530_run0 := by decide +kernel

private theorem box27686_7_gram530_run : box27686_7_gram529_left.bind (run row27686Orientation.signs 8 0x984084a04031a0738073a37143717031) = box27686_7_gram530_run0 :=
  box27686_7_gram530_run0_eq

private def box27686_7_gram530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram530_run0 0 0 1 7 (-76084880933175) false).map Grid.toRows)
private def box27686_7_gram530_left : Option (Grid 12) := box27686_7_gram530_leftRows.map Grid.ofRows
private theorem box27686_7_gram530_left_eq : splitChild? row27686Orientation.signs box27686_7_gram530_run0 0 0 1 7 (-76084880933175) false = box27686_7_gram530_left := by decide +kernel

private def box27686_7_gram530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram530_run0 0 0 1 7 (-76084880933175) true).map Grid.toRows)
private def box27686_7_gram530_right : Option (Grid 12) := box27686_7_gram530_rightRows.map Grid.ofRows
private theorem box27686_7_gram530_right_eq : splitChild? row27686Orientation.signs box27686_7_gram530_run0 0 0 1 7 (-76084880933175) true = box27686_7_gram530_right := by decide +kernel

private def box27686_7_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram530_left.bind (run row27686Orientation.signs 7 0xa094a0848493a983a471a3714371))).map Grid.toRows)
private def box27686_7_gram531_run0 : Option (Grid 12) := box27686_7_gram531_run0Rows.map Grid.ofRows
private theorem box27686_7_gram531_run0_eq : (box27686_7_gram530_left.bind (run row27686Orientation.signs 7 0xa094a0848493a983a471a3714371)) = box27686_7_gram531_run0 := by decide +kernel

private theorem box27686_7_gram531_run : box27686_7_gram530_left.bind (run row27686Orientation.signs 7 0xa094a0848493a983a471a3714371) = box27686_7_gram531_run0 :=
  box27686_7_gram531_run0_eq

def box27686_7_gram531 : Tree 12 := .close 7 0xa094a0848493a983a471a3714371
private theorem box27686_7_gram531_checked : box27686_7_gram531.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram530_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram531_run (by decide +kernel)

private def box27686_7_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram530_right.bind (run row27686Orientation.signs 13 0xa980a940983090a480a4a094a0848493a9838043a471a3714371))).map Grid.toRows)
private def box27686_7_gram532_run0 : Option (Grid 12) := box27686_7_gram532_run0Rows.map Grid.ofRows
private theorem box27686_7_gram532_run0_eq : (box27686_7_gram530_right.bind (run row27686Orientation.signs 13 0xa980a940983090a480a4a094a0848493a9838043a471a3714371)) = box27686_7_gram532_run0 := by decide +kernel

private theorem box27686_7_gram532_run : box27686_7_gram530_right.bind (run row27686Orientation.signs 13 0xa980a940983090a480a4a094a0848493a9838043a471a3714371) = box27686_7_gram532_run0 :=
  box27686_7_gram532_run0_eq

def box27686_7_gram532 : Tree 12 := .close 13 0xa980a940983090a480a4a094a0848493a9838043a471a3714371
private theorem box27686_7_gram532_checked : box27686_7_gram532.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram530_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram532_run (by decide +kernel)

def box27686_7_gram530 : Tree 12 := .split 8 0x984084a04031a0738073a37143717031 1 7 (-76084880933175) box27686_7_gram531 box27686_7_gram532
private theorem box27686_7_gram530_checked : box27686_7_gram530.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram529_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram530_run box27686_7_gram530_left_eq box27686_7_gram530_right_eq box27686_7_gram531_checked box27686_7_gram532_checked

private def box27686_7_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram529_right.bind (run row27686Orientation.signs 15 0x917497839183817387a198a087a0a9409840a9839173a0738073a3717031))).map Grid.toRows)
private def box27686_7_gram533_run0 : Option (Grid 12) := box27686_7_gram533_run0Rows.map Grid.ofRows
private theorem box27686_7_gram533_run0_eq : (box27686_7_gram529_right.bind (run row27686Orientation.signs 15 0x917497839183817387a198a087a0a9409840a9839173a0738073a3717031)) = box27686_7_gram533_run0 := by decide +kernel

private theorem box27686_7_gram533_run : box27686_7_gram529_right.bind (run row27686Orientation.signs 15 0x917497839183817387a198a087a0a9409840a9839173a0738073a3717031) = box27686_7_gram533_run0 :=
  box27686_7_gram533_run0_eq

def box27686_7_gram533 : Tree 12 := .close 15 0x917497839183817387a198a087a0a9409840a9839173a0738073a3717031
private theorem box27686_7_gram533_checked : box27686_7_gram533.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram529_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram533_run (by decide +kernel)

def box27686_7_gram529 : Tree 12 := .split 10 0xa051a341984084935073435184a775a154a1a471 3 7 (96699644592924) box27686_7_gram530 box27686_7_gram533
private theorem box27686_7_gram529_checked : box27686_7_gram529.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram527_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram529_run box27686_7_gram529_left_eq box27686_7_gram529_right_eq box27686_7_gram530_checked box27686_7_gram533_checked

def box27686_7_gram527 : Tree 12 := .split 5 0x84938073437187317031 1 10 (87828585099816) box27686_7_gram528 box27686_7_gram529
private theorem box27686_7_gram527_checked : box27686_7_gram527.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram525_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram527_run box27686_7_gram527_left_eq box27686_7_gram527_right_eq box27686_7_gram528_checked box27686_7_gram529_checked

def box27686_7_gram525 : Tree 12 := .split 8 0x321021303210a9412130321021733271 1 7 (-87828585099818) box27686_7_gram526 box27686_7_gram527
private theorem box27686_7_gram525_checked : box27686_7_gram525.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram511_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram525_run box27686_7_gram525_left_eq box27686_7_gram525_right_eq box27686_7_gram526_checked box27686_7_gram527_checked

def box27686_7_gram511 : Tree 12 := .split 1 0xa471 3 7 (84636757684777) box27686_7_gram512 box27686_7_gram525
private theorem box27686_7_gram511_checked : box27686_7_gram511.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram499_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram511_run box27686_7_gram511_left_eq box27686_7_gram511_right_eq box27686_7_gram512_checked box27686_7_gram525_checked

def box27686_7_gram499 : Tree 12 := .split 0 0x0 1 10 (64341176766531) box27686_7_gram500 box27686_7_gram511
theorem box27686_7_gram499_checked : box27686_7_gram499.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram498_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram499_run box27686_7_gram499_left_eq box27686_7_gram499_right_eq box27686_7_gram500_checked box27686_7_gram511_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
