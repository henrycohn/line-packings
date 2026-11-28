module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

/-! # Gram checks for row 27686 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_8_gram505_run : box27686_8_gram504_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram504_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram504_left

private def box27686_8_gram505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram504_left 0 0 1 10 (64791291125860) false).map Grid.toRows)
private def box27686_8_gram505_left : Option (Grid 12) := box27686_8_gram505_leftRows.map Grid.ofRows
private theorem box27686_8_gram505_left_eq : splitChild? row27686Orientation.signs box27686_8_gram504_left 0 0 1 10 (64791291125860) false = box27686_8_gram505_left := by decide +kernel

private def box27686_8_gram505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram504_left 0 0 1 10 (64791291125860) true).map Grid.toRows)
private def box27686_8_gram505_right : Option (Grid 12) := box27686_8_gram505_rightRows.map Grid.ofRows
private theorem box27686_8_gram505_right_eq : splitChild? row27686Orientation.signs box27686_8_gram504_left 0 0 1 10 (64791291125860) true = box27686_8_gram505_right := by decide +kernel

private theorem box27686_8_gram506_run : box27686_8_gram505_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram505_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram505_left

private def box27686_8_gram506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram505_left 0 0 3 7 (84958179441322) false).map Grid.toRows)
private def box27686_8_gram506_left : Option (Grid 12) := box27686_8_gram506_leftRows.map Grid.ofRows
private theorem box27686_8_gram506_left_eq : splitChild? row27686Orientation.signs box27686_8_gram505_left 0 0 3 7 (84958179441322) false = box27686_8_gram506_left := by decide +kernel

private def box27686_8_gram506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram505_left 0 0 3 7 (84958179441322) true).map Grid.toRows)
private def box27686_8_gram506_right : Option (Grid 12) := box27686_8_gram506_rightRows.map Grid.ofRows
private theorem box27686_8_gram506_right_eq : splitChild? row27686Orientation.signs box27686_8_gram505_left 0 0 3 7 (84958179441322) true = box27686_8_gram506_right := by decide +kernel

private theorem box27686_8_gram507_run : box27686_8_gram506_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram506_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram506_left

private def box27686_8_gram507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram506_left 0 0 1 7 (-88234466724836) false).map Grid.toRows)
private def box27686_8_gram507_left : Option (Grid 12) := box27686_8_gram507_leftRows.map Grid.ofRows
private theorem box27686_8_gram507_left_eq : splitChild? row27686Orientation.signs box27686_8_gram506_left 0 0 1 7 (-88234466724836) false = box27686_8_gram507_left := by decide +kernel

private def box27686_8_gram507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram506_left 0 0 1 7 (-88234466724836) true).map Grid.toRows)
private def box27686_8_gram507_right : Option (Grid 12) := box27686_8_gram507_rightRows.map Grid.ofRows
private theorem box27686_8_gram507_right_eq : splitChild? row27686Orientation.signs box27686_8_gram506_left 0 0 1 7 (-88234466724836) true = box27686_8_gram507_right := by decide +kernel

private def box27686_8_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram507_left.bind (run row27686Orientation.signs 5 0x32102130327197317031))).map Grid.toRows)
private def box27686_8_gram508_run0 : Option (Grid 12) := box27686_8_gram508_run0Rows.map Grid.ofRows
private theorem box27686_8_gram508_run0_eq : (box27686_8_gram507_left.bind (run row27686Orientation.signs 5 0x32102130327197317031)) = box27686_8_gram508_run0 := by decide +kernel

private theorem box27686_8_gram508_run : box27686_8_gram507_left.bind (run row27686Orientation.signs 5 0x32102130327197317031) = box27686_8_gram508_run0 :=
  box27686_8_gram508_run0_eq

private def box27686_8_gram508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram508_run0 0 0 1 10 (41348115526885) false).map Grid.toRows)
private def box27686_8_gram508_left : Option (Grid 12) := box27686_8_gram508_leftRows.map Grid.ofRows
private theorem box27686_8_gram508_left_eq : splitChild? row27686Orientation.signs box27686_8_gram508_run0 0 0 1 10 (41348115526885) false = box27686_8_gram508_left := by decide +kernel

private def box27686_8_gram508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram508_run0 0 0 1 10 (41348115526885) true).map Grid.toRows)
private def box27686_8_gram508_right : Option (Grid 12) := box27686_8_gram508_rightRows.map Grid.ofRows
private theorem box27686_8_gram508_right_eq : splitChild? row27686Orientation.signs box27686_8_gram508_run0 0 0 1 10 (41348115526885) true = box27686_8_gram508_right := by decide +kernel

private def box27686_8_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram508_left.bind (run row27686Orientation.signs 6 0x8490983084a7807387a1a471))).map Grid.toRows)
private def box27686_8_gram509_run0 : Option (Grid 12) := box27686_8_gram509_run0Rows.map Grid.ofRows
private theorem box27686_8_gram509_run0_eq : (box27686_8_gram508_left.bind (run row27686Orientation.signs 6 0x8490983084a7807387a1a471)) = box27686_8_gram509_run0 := by decide +kernel

private theorem box27686_8_gram509_run : box27686_8_gram508_left.bind (run row27686Orientation.signs 6 0x8490983084a7807387a1a471) = box27686_8_gram509_run0 :=
  box27686_8_gram509_run0_eq

def box27686_8_gram509 : Tree 12 := .close 6 0x8490983084a7807387a1a471
private theorem box27686_8_gram509_checked : box27686_8_gram509.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram508_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram509_run (by decide +kernel)

private def box27686_8_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram508_right.bind (run row27686Orientation.signs 4 0x4351a34154a1a471))).map Grid.toRows)
private def box27686_8_gram510_run0 : Option (Grid 12) := box27686_8_gram510_run0Rows.map Grid.ofRows
private theorem box27686_8_gram510_run0_eq : (box27686_8_gram508_right.bind (run row27686Orientation.signs 4 0x4351a34154a1a471)) = box27686_8_gram510_run0 := by decide +kernel

private theorem box27686_8_gram510_run : box27686_8_gram508_right.bind (run row27686Orientation.signs 4 0x4351a34154a1a471) = box27686_8_gram510_run0 :=
  box27686_8_gram510_run0_eq

private def box27686_8_gram510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram510_run0 0 0 3 7 (72908962913483) false).map Grid.toRows)
private def box27686_8_gram510_left : Option (Grid 12) := box27686_8_gram510_leftRows.map Grid.ofRows
private theorem box27686_8_gram510_left_eq : splitChild? row27686Orientation.signs box27686_8_gram510_run0 0 0 3 7 (72908962913483) false = box27686_8_gram510_left := by decide +kernel

private def box27686_8_gram510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram510_run0 0 0 3 7 (72908962913483) true).map Grid.toRows)
private def box27686_8_gram510_right : Option (Grid 12) := box27686_8_gram510_rightRows.map Grid.ofRows
private theorem box27686_8_gram510_right_eq : splitChild? row27686Orientation.signs box27686_8_gram510_run0 0 0 3 7 (72908962913483) true = box27686_8_gram510_right := by decide +kernel

private def box27686_8_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram510_left.bind (run row27686Orientation.signs 13 0x97809840974084a784939083807387a1403187a3a37143717031))).map Grid.toRows)
private def box27686_8_gram511_run0 : Option (Grid 12) := box27686_8_gram511_run0Rows.map Grid.ofRows
private theorem box27686_8_gram511_run0_eq : (box27686_8_gram510_left.bind (run row27686Orientation.signs 13 0x97809840974084a784939083807387a1403187a3a37143717031)) = box27686_8_gram511_run0 := by decide +kernel

private theorem box27686_8_gram511_run : box27686_8_gram510_left.bind (run row27686Orientation.signs 13 0x97809840974084a784939083807387a1403187a3a37143717031) = box27686_8_gram511_run0 :=
  box27686_8_gram511_run0_eq

def box27686_8_gram511 : Tree 12 := .close 13 0x97809840974084a784939083807387a1403187a3a37143717031
private theorem box27686_8_gram511_checked : box27686_8_gram511.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram510_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram511_run (by decide +kernel)

private def box27686_8_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram510_right.bind (run row27686Orientation.signs 25 0x847287a184a142718490983081a78493807387a282a142a1a2719830823021303210a2738273217380734371327187317031))).map Grid.toRows)
private def box27686_8_gram512_run0 : Option (Grid 12) := box27686_8_gram512_run0Rows.map Grid.ofRows
private theorem box27686_8_gram512_run0_eq : (box27686_8_gram510_right.bind (run row27686Orientation.signs 25 0x847287a184a142718490983081a78493807387a282a142a1a2719830823021303210a2738273217380734371327187317031)) = box27686_8_gram512_run0 := by decide +kernel

private theorem box27686_8_gram512_run : box27686_8_gram510_right.bind (run row27686Orientation.signs 25 0x847287a184a142718490983081a78493807387a282a142a1a2719830823021303210a2738273217380734371327187317031) = box27686_8_gram512_run0 :=
  box27686_8_gram512_run0_eq

def box27686_8_gram512 : Tree 12 := .close 25 0x847287a184a142718490983081a78493807387a282a142a1a2719830823021303210a2738273217380734371327187317031
private theorem box27686_8_gram512_checked : box27686_8_gram512.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram510_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram512_run (by decide +kernel)

def box27686_8_gram510 : Tree 12 := .split 4 0x4351a34154a1a471 3 7 (72908962913483) box27686_8_gram511 box27686_8_gram512
private theorem box27686_8_gram510_checked : box27686_8_gram510.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram508_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram510_run box27686_8_gram510_left_eq box27686_8_gram510_right_eq box27686_8_gram511_checked box27686_8_gram512_checked

def box27686_8_gram508 : Tree 12 := .split 5 0x32102130327197317031 1 10 (41348115526885) box27686_8_gram509 box27686_8_gram510
private theorem box27686_8_gram508_checked : box27686_8_gram508.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram507_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram508_run box27686_8_gram508_left_eq box27686_8_gram508_right_eq box27686_8_gram509_checked box27686_8_gram510_checked

private def box27686_8_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram507_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a1a47184717031))).map Grid.toRows)
private def box27686_8_gram513_run0 : Option (Grid 12) := box27686_8_gram513_run0Rows.map Grid.ofRows
private theorem box27686_8_gram513_run0_eq : (box27686_8_gram507_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a1a47184717031)) = box27686_8_gram513_run0 := by decide +kernel

private theorem box27686_8_gram513_run : box27686_8_gram507_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a1a47184717031) = box27686_8_gram513_run0 :=
  box27686_8_gram513_run0_eq

def box27686_8_gram513 : Tree 12 := .close 9 0x87418490984084a7807387a1a47184717031
private theorem box27686_8_gram513_checked : box27686_8_gram513.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram507_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram513_run (by decide +kernel)

def box27686_8_gram507 : Tree 12 := .split 0 0x0 1 7 (-88234466724836) box27686_8_gram508 box27686_8_gram513
private theorem box27686_8_gram507_checked : box27686_8_gram507.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram506_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram507_run box27686_8_gram507_left_eq box27686_8_gram507_right_eq box27686_8_gram508_checked box27686_8_gram513_checked

private theorem box27686_8_gram514_run : box27686_8_gram506_right.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram506_right :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram506_right

private def box27686_8_gram514_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram506_right 0 0 1 7 (-88234466724836) false).map Grid.toRows)
private def box27686_8_gram514_left : Option (Grid 12) := box27686_8_gram514_leftRows.map Grid.ofRows
private theorem box27686_8_gram514_left_eq : splitChild? row27686Orientation.signs box27686_8_gram506_right 0 0 1 7 (-88234466724836) false = box27686_8_gram514_left := by decide +kernel

private def box27686_8_gram514_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram506_right 0 0 1 7 (-88234466724836) true).map Grid.toRows)
private def box27686_8_gram514_right : Option (Grid 12) := box27686_8_gram514_rightRows.map Grid.ofRows
private theorem box27686_8_gram514_right_eq : splitChild? row27686Orientation.signs box27686_8_gram506_right 0 0 1 7 (-88234466724836) true = box27686_8_gram514_right := by decide +kernel

private def box27686_8_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram514_left.bind (run row27686Orientation.signs 3 0xa18787a18731))).map Grid.toRows)
private def box27686_8_gram515_run0 : Option (Grid 12) := box27686_8_gram515_run0Rows.map Grid.ofRows
private theorem box27686_8_gram515_run0_eq : (box27686_8_gram514_left.bind (run row27686Orientation.signs 3 0xa18787a18731)) = box27686_8_gram515_run0 := by decide +kernel

private theorem box27686_8_gram515_run : box27686_8_gram514_left.bind (run row27686Orientation.signs 3 0xa18787a18731) = box27686_8_gram515_run0 :=
  box27686_8_gram515_run0_eq

def box27686_8_gram515 : Tree 12 := .close 3 0xa18787a18731
private theorem box27686_8_gram515_checked : box27686_8_gram515.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram514_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram515_run (by decide +kernel)

private def box27686_8_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram514_right.bind (run row27686Orientation.signs 10 0x87418490984084a784938173807387a1a4714371))).map Grid.toRows)
private def box27686_8_gram516_run0 : Option (Grid 12) := box27686_8_gram516_run0Rows.map Grid.ofRows
private theorem box27686_8_gram516_run0_eq : (box27686_8_gram514_right.bind (run row27686Orientation.signs 10 0x87418490984084a784938173807387a1a4714371)) = box27686_8_gram516_run0 := by decide +kernel

private theorem box27686_8_gram516_run : box27686_8_gram514_right.bind (run row27686Orientation.signs 10 0x87418490984084a784938173807387a1a4714371) = box27686_8_gram516_run0 :=
  box27686_8_gram516_run0_eq

def box27686_8_gram516 : Tree 12 := .close 10 0x87418490984084a784938173807387a1a4714371
private theorem box27686_8_gram516_checked : box27686_8_gram516.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram514_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram516_run (by decide +kernel)

def box27686_8_gram514 : Tree 12 := .split 0 0x0 1 7 (-88234466724836) box27686_8_gram515 box27686_8_gram516
private theorem box27686_8_gram514_checked : box27686_8_gram514.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram506_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram514_run box27686_8_gram514_left_eq box27686_8_gram514_right_eq box27686_8_gram515_checked box27686_8_gram516_checked

def box27686_8_gram506 : Tree 12 := .split 0 0x0 3 7 (84958179441322) box27686_8_gram507 box27686_8_gram514
private theorem box27686_8_gram506_checked : box27686_8_gram506.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram505_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram506_run box27686_8_gram506_left_eq box27686_8_gram506_right_eq box27686_8_gram507_checked box27686_8_gram514_checked

private theorem box27686_8_gram517_run : box27686_8_gram505_right.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram505_right :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram505_right

private def box27686_8_gram517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram505_right 0 0 3 7 (84958179441322) false).map Grid.toRows)
private def box27686_8_gram517_left : Option (Grid 12) := box27686_8_gram517_leftRows.map Grid.ofRows
private theorem box27686_8_gram517_left_eq : splitChild? row27686Orientation.signs box27686_8_gram505_right 0 0 3 7 (84958179441322) false = box27686_8_gram517_left := by decide +kernel

private def box27686_8_gram517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram505_right 0 0 3 7 (84958179441322) true).map Grid.toRows)
private def box27686_8_gram517_right : Option (Grid 12) := box27686_8_gram517_rightRows.map Grid.ofRows
private theorem box27686_8_gram517_right_eq : splitChild? row27686Orientation.signs box27686_8_gram505_right 0 0 3 7 (84958179441322) true = box27686_8_gram517_right := by decide +kernel

private theorem box27686_8_gram518_run : box27686_8_gram517_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram517_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram517_left

private def box27686_8_gram518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram517_left 0 0 1 7 (-88234466724836) false).map Grid.toRows)
private def box27686_8_gram518_left : Option (Grid 12) := box27686_8_gram518_leftRows.map Grid.ofRows
private theorem box27686_8_gram518_left_eq : splitChild? row27686Orientation.signs box27686_8_gram517_left 0 0 1 7 (-88234466724836) false = box27686_8_gram518_left := by decide +kernel

private def box27686_8_gram518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram517_left 0 0 1 7 (-88234466724836) true).map Grid.toRows)
private def box27686_8_gram518_right : Option (Grid 12) := box27686_8_gram518_rightRows.map Grid.ofRows
private theorem box27686_8_gram518_right_eq : splitChild? row27686Orientation.signs box27686_8_gram517_left 0 0 1 7 (-88234466724836) true = box27686_8_gram518_right := by decide +kernel

private def box27686_8_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram518_left.bind (run row27686Orientation.signs 4 0x9173973187317031))).map Grid.toRows)
private def box27686_8_gram519_run0 : Option (Grid 12) := box27686_8_gram519_run0Rows.map Grid.ofRows
private theorem box27686_8_gram519_run0_eq : (box27686_8_gram518_left.bind (run row27686Orientation.signs 4 0x9173973187317031)) = box27686_8_gram519_run0 := by decide +kernel

private theorem box27686_8_gram519_run : box27686_8_gram518_left.bind (run row27686Orientation.signs 4 0x9173973187317031) = box27686_8_gram519_run0 :=
  box27686_8_gram519_run0_eq

private def box27686_8_gram519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram519_run0 0 0 1 10 (88234466724835) false).map Grid.toRows)
private def box27686_8_gram519_left : Option (Grid 12) := box27686_8_gram519_leftRows.map Grid.ofRows
private theorem box27686_8_gram519_left_eq : splitChild? row27686Orientation.signs box27686_8_gram519_run0 0 0 1 10 (88234466724835) false = box27686_8_gram519_left := by decide +kernel

private def box27686_8_gram519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram519_run0 0 0 1 10 (88234466724835) true).map Grid.toRows)
private def box27686_8_gram519_right : Option (Grid 12) := box27686_8_gram519_rightRows.map Grid.ofRows
private theorem box27686_8_gram519_right_eq : splitChild? row27686Orientation.signs box27686_8_gram519_run0 0 0 1 10 (88234466724835) true = box27686_8_gram519_right := by decide +kernel

private def box27686_8_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram519_left.bind (run row27686Orientation.signs 10 0xa341403143714351a051507375a154a1a471a941))).map Grid.toRows)
private def box27686_8_gram520_run0 : Option (Grid 12) := box27686_8_gram520_run0Rows.map Grid.ofRows
private theorem box27686_8_gram520_run0_eq : (box27686_8_gram519_left.bind (run row27686Orientation.signs 10 0xa341403143714351a051507375a154a1a471a941)) = box27686_8_gram520_run0 := by decide +kernel

private theorem box27686_8_gram520_run : box27686_8_gram519_left.bind (run row27686Orientation.signs 10 0xa341403143714351a051507375a154a1a471a941) = box27686_8_gram520_run0 :=
  box27686_8_gram520_run0_eq

private def box27686_8_gram520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram520_run0 0 0 3 7 (72908962913483) false).map Grid.toRows)
private def box27686_8_gram520_left : Option (Grid 12) := box27686_8_gram520_leftRows.map Grid.ofRows
private theorem box27686_8_gram520_left_eq : splitChild? row27686Orientation.signs box27686_8_gram520_run0 0 0 3 7 (72908962913483) false = box27686_8_gram520_left := by decide +kernel

private def box27686_8_gram520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram520_run0 0 0 3 7 (72908962913483) true).map Grid.toRows)
private def box27686_8_gram520_right : Option (Grid 12) := box27686_8_gram520_rightRows.map Grid.ofRows
private theorem box27686_8_gram520_right_eq : splitChild? row27686Orientation.signs box27686_8_gram520_run0 0 0 3 7 (72908962913483) true = box27686_8_gram520_right := by decide +kernel

private def box27686_8_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram520_left.bind (run row27686Orientation.signs 13 0x90a8a983807387a1a940984084a787a38493a0738073a3714371))).map Grid.toRows)
private def box27686_8_gram521_run0 : Option (Grid 12) := box27686_8_gram521_run0Rows.map Grid.ofRows
private theorem box27686_8_gram521_run0_eq : (box27686_8_gram520_left.bind (run row27686Orientation.signs 13 0x90a8a983807387a1a940984084a787a38493a0738073a3714371)) = box27686_8_gram521_run0 := by decide +kernel

private theorem box27686_8_gram521_run : box27686_8_gram520_left.bind (run row27686Orientation.signs 13 0x90a8a983807387a1a940984084a787a38493a0738073a3714371) = box27686_8_gram521_run0 :=
  box27686_8_gram521_run0_eq

def box27686_8_gram521 : Tree 12 := .close 13 0x90a8a983807387a1a940984084a787a38493a0738073a3714371
private theorem box27686_8_gram521_checked : box27686_8_gram521.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram520_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram521_run (by decide +kernel)

private def box27686_8_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram520_right.bind (run row27686Orientation.signs 21 0x81979187987595749174978371838573817387a1957187a09840974084a784939173a073807387317031))).map Grid.toRows)
private def box27686_8_gram522_run0 : Option (Grid 12) := box27686_8_gram522_run0Rows.map Grid.ofRows
private theorem box27686_8_gram522_run0_eq : (box27686_8_gram520_right.bind (run row27686Orientation.signs 21 0x81979187987595749174978371838573817387a1957187a09840974084a784939173a073807387317031)) = box27686_8_gram522_run0 := by decide +kernel

private theorem box27686_8_gram522_run : box27686_8_gram520_right.bind (run row27686Orientation.signs 21 0x81979187987595749174978371838573817387a1957187a09840974084a784939173a073807387317031) = box27686_8_gram522_run0 :=
  box27686_8_gram522_run0_eq

def box27686_8_gram522 : Tree 12 := .close 21 0x81979187987595749174978371838573817387a1957187a09840974084a784939173a073807387317031
private theorem box27686_8_gram522_checked : box27686_8_gram522.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram520_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram522_run (by decide +kernel)

def box27686_8_gram520 : Tree 12 := .split 10 0xa341403143714351a051507375a154a1a471a941 3 7 (72908962913483) box27686_8_gram521 box27686_8_gram522
private theorem box27686_8_gram520_checked : box27686_8_gram520.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram519_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram520_run box27686_8_gram520_left_eq box27686_8_gram520_right_eq box27686_8_gram521_checked box27686_8_gram522_checked

private def box27686_8_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram519_right.bind (run row27686Orientation.signs 8 0xa3414351a051507375a154a1a471a941))).map Grid.toRows)
private def box27686_8_gram523_run0 : Option (Grid 12) := box27686_8_gram523_run0Rows.map Grid.ofRows
private theorem box27686_8_gram523_run0_eq : (box27686_8_gram519_right.bind (run row27686Orientation.signs 8 0xa3414351a051507375a154a1a471a941)) = box27686_8_gram523_run0 := by decide +kernel

private theorem box27686_8_gram523_run : box27686_8_gram519_right.bind (run row27686Orientation.signs 8 0xa3414351a051507375a154a1a471a941) = box27686_8_gram523_run0 :=
  box27686_8_gram523_run0_eq

private def box27686_8_gram523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram523_run0 0 0 3 7 (72908962913483) false).map Grid.toRows)
private def box27686_8_gram523_left : Option (Grid 12) := box27686_8_gram523_leftRows.map Grid.ofRows
private theorem box27686_8_gram523_left_eq : splitChild? row27686Orientation.signs box27686_8_gram523_run0 0 0 3 7 (72908962913483) false = box27686_8_gram523_left := by decide +kernel

private def box27686_8_gram523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram523_run0 0 0 3 7 (72908962913483) true).map Grid.toRows)
private def box27686_8_gram523_right : Option (Grid 12) := box27686_8_gram523_rightRows.map Grid.ofRows
private theorem box27686_8_gram523_right_eq : splitChild? row27686Orientation.signs box27686_8_gram523_run0 0 0 3 7 (72908962913483) true = box27686_8_gram523_right := by decide +kernel

private def box27686_8_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram523_left.bind (run row27686Orientation.signs 20 0x9074978387a198a0984084a787a38493a983a0738073a3414031a940983087a38073a37143717031))).map Grid.toRows)
private def box27686_8_gram524_run0 : Option (Grid 12) := box27686_8_gram524_run0Rows.map Grid.ofRows
private theorem box27686_8_gram524_run0_eq : (box27686_8_gram523_left.bind (run row27686Orientation.signs 20 0x9074978387a198a0984084a787a38493a983a0738073a3414031a940983087a38073a37143717031)) = box27686_8_gram524_run0 := by decide +kernel

private theorem box27686_8_gram524_run : box27686_8_gram523_left.bind (run row27686Orientation.signs 20 0x9074978387a198a0984084a787a38493a983a0738073a3414031a940983087a38073a37143717031) = box27686_8_gram524_run0 :=
  box27686_8_gram524_run0_eq

def box27686_8_gram524 : Tree 12 := .close 20 0x9074978387a198a0984084a787a38493a983a0738073a3414031a940983087a38073a37143717031
private theorem box27686_8_gram524_checked : box27686_8_gram524.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram523_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram524_run (by decide +kernel)

private def box27686_8_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram523_right.bind (run row27686Orientation.signs 16 0x9074978387a19841403187a084a0984084a784939173a0738073437187317031))).map Grid.toRows)
private def box27686_8_gram525_run0 : Option (Grid 12) := box27686_8_gram525_run0Rows.map Grid.ofRows
private theorem box27686_8_gram525_run0_eq : (box27686_8_gram523_right.bind (run row27686Orientation.signs 16 0x9074978387a19841403187a084a0984084a784939173a0738073437187317031)) = box27686_8_gram525_run0 := by decide +kernel

private theorem box27686_8_gram525_run : box27686_8_gram523_right.bind (run row27686Orientation.signs 16 0x9074978387a19841403187a084a0984084a784939173a0738073437187317031) = box27686_8_gram525_run0 :=
  box27686_8_gram525_run0_eq

def box27686_8_gram525 : Tree 12 := .close 16 0x9074978387a19841403187a084a0984084a784939173a0738073437187317031
private theorem box27686_8_gram525_checked : box27686_8_gram525.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram523_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram525_run (by decide +kernel)

def box27686_8_gram523 : Tree 12 := .split 8 0xa3414351a051507375a154a1a471a941 3 7 (72908962913483) box27686_8_gram524 box27686_8_gram525
private theorem box27686_8_gram523_checked : box27686_8_gram523.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram519_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram523_run box27686_8_gram523_left_eq box27686_8_gram523_right_eq box27686_8_gram524_checked box27686_8_gram525_checked

def box27686_8_gram519 : Tree 12 := .split 4 0x9173973187317031 1 10 (88234466724835) box27686_8_gram520 box27686_8_gram523
private theorem box27686_8_gram519_checked : box27686_8_gram519.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram518_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram519_run box27686_8_gram519_left_eq box27686_8_gram519_right_eq box27686_8_gram520_checked box27686_8_gram523_checked

private def box27686_8_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram518_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_8_gram526_run0 : Option (Grid 12) := box27686_8_gram526_run0Rows.map Grid.ofRows
private theorem box27686_8_gram526_run0_eq : (box27686_8_gram518_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_8_gram526_run0 := by decide +kernel

private theorem box27686_8_gram526_run : box27686_8_gram518_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_8_gram526_run0 :=
  box27686_8_gram526_run0_eq

private def box27686_8_gram526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram526_run0 0 0 1 10 (88234466724835) false).map Grid.toRows)
private def box27686_8_gram526_left : Option (Grid 12) := box27686_8_gram526_leftRows.map Grid.ofRows
private theorem box27686_8_gram526_left_eq : splitChild? row27686Orientation.signs box27686_8_gram526_run0 0 0 1 10 (88234466724835) false = box27686_8_gram526_left := by decide +kernel

private def box27686_8_gram526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram526_run0 0 0 1 10 (88234466724835) true).map Grid.toRows)
private def box27686_8_gram526_right : Option (Grid 12) := box27686_8_gram526_rightRows.map Grid.ofRows
private theorem box27686_8_gram526_right_eq : splitChild? row27686Orientation.signs box27686_8_gram526_run0 0 0 1 10 (88234466724835) true = box27686_8_gram526_right := by decide +kernel

private def box27686_8_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram526_left.bind (run row27686Orientation.signs 17 0x874184a084909830807387a187a3a073a051a3415041403184934371435154a1a471))).map Grid.toRows)
private def box27686_8_gram527_run0 : Option (Grid 12) := box27686_8_gram527_run0Rows.map Grid.ofRows
private theorem box27686_8_gram527_run0_eq : (box27686_8_gram526_left.bind (run row27686Orientation.signs 17 0x874184a084909830807387a187a3a073a051a3415041403184934371435154a1a471)) = box27686_8_gram527_run0 := by decide +kernel

private theorem box27686_8_gram527_run : box27686_8_gram526_left.bind (run row27686Orientation.signs 17 0x874184a084909830807387a187a3a073a051a3415041403184934371435154a1a471) = box27686_8_gram527_run0 :=
  box27686_8_gram527_run0_eq

def box27686_8_gram527 : Tree 12 := .close 17 0x874184a084909830807387a187a3a073a051a3415041403184934371435154a1a471
private theorem box27686_8_gram527_checked : box27686_8_gram527.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram526_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram527_run (by decide +kernel)

private def box27686_8_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram526_right.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_8_gram528_run0 : Option (Grid 12) := box27686_8_gram528_run0Rows.map Grid.ofRows
private theorem box27686_8_gram528_run0_eq : (box27686_8_gram526_right.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_8_gram528_run0 := by decide +kernel

private theorem box27686_8_gram528_run : box27686_8_gram526_right.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_8_gram528_run0 :=
  box27686_8_gram528_run0_eq

private def box27686_8_gram528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram528_run0 0 0 3 7 (72908962913483) false).map Grid.toRows)
private def box27686_8_gram528_left : Option (Grid 12) := box27686_8_gram528_leftRows.map Grid.ofRows
private theorem box27686_8_gram528_left_eq : splitChild? row27686Orientation.signs box27686_8_gram528_run0 0 0 3 7 (72908962913483) false = box27686_8_gram528_left := by decide +kernel

private def box27686_8_gram528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram528_run0 0 0 3 7 (72908962913483) true).map Grid.toRows)
private def box27686_8_gram528_right : Option (Grid 12) := box27686_8_gram528_rightRows.map Grid.ofRows
private theorem box27686_8_gram528_right_eq : splitChild? row27686Orientation.signs box27686_8_gram528_run0 0 0 3 7 (72908962913483) true = box27686_8_gram528_right := by decide +kernel

private def box27686_8_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram528_left.bind (run row27686Orientation.signs 17 0xa1848174a481847184a084909840a073807387a1403184a787a38493a37143717031))).map Grid.toRows)
private def box27686_8_gram529_run0 : Option (Grid 12) := box27686_8_gram529_run0Rows.map Grid.ofRows
private theorem box27686_8_gram529_run0_eq : (box27686_8_gram528_left.bind (run row27686Orientation.signs 17 0xa1848174a481847184a084909840a073807387a1403184a787a38493a37143717031)) = box27686_8_gram529_run0 := by decide +kernel

private theorem box27686_8_gram529_run : box27686_8_gram528_left.bind (run row27686Orientation.signs 17 0xa1848174a481847184a084909840a073807387a1403184a787a38493a37143717031) = box27686_8_gram529_run0 :=
  box27686_8_gram529_run0_eq

def box27686_8_gram529 : Tree 12 := .close 17 0xa1848174a481847184a084909840a073807387a1403184a787a38493a37143717031
private theorem box27686_8_gram529_checked : box27686_8_gram529.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram528_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram529_run (by decide +kernel)

private def box27686_8_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram528_right.bind (run row27686Orientation.signs 13 0x81748741849098308430807387a1403187a38493a37143717031))).map Grid.toRows)
private def box27686_8_gram530_run0 : Option (Grid 12) := box27686_8_gram530_run0Rows.map Grid.ofRows
private theorem box27686_8_gram530_run0_eq : (box27686_8_gram528_right.bind (run row27686Orientation.signs 13 0x81748741849098308430807387a1403187a38493a37143717031)) = box27686_8_gram530_run0 := by decide +kernel

private theorem box27686_8_gram530_run : box27686_8_gram528_right.bind (run row27686Orientation.signs 13 0x81748741849098308430807387a1403187a38493a37143717031) = box27686_8_gram530_run0 :=
  box27686_8_gram530_run0_eq

def box27686_8_gram530 : Tree 12 := .close 13 0x81748741849098308430807387a1403187a38493a37143717031
private theorem box27686_8_gram530_checked : box27686_8_gram530.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram528_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram530_run (by decide +kernel)

def box27686_8_gram528 : Tree 12 := .split 3 0x435154a1a471 3 7 (72908962913483) box27686_8_gram529 box27686_8_gram530
private theorem box27686_8_gram528_checked : box27686_8_gram528.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram526_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram528_run box27686_8_gram528_left_eq box27686_8_gram528_right_eq box27686_8_gram529_checked box27686_8_gram530_checked

def box27686_8_gram526 : Tree 12 := .split 1 0x7031 1 10 (88234466724835) box27686_8_gram527 box27686_8_gram528
private theorem box27686_8_gram526_checked : box27686_8_gram526.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram518_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram526_run box27686_8_gram526_left_eq box27686_8_gram526_right_eq box27686_8_gram527_checked box27686_8_gram528_checked

def box27686_8_gram518 : Tree 12 := .split 0 0x0 1 7 (-88234466724836) box27686_8_gram519 box27686_8_gram526
private theorem box27686_8_gram518_checked : box27686_8_gram518.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram517_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram518_run box27686_8_gram518_left_eq box27686_8_gram518_right_eq box27686_8_gram519_checked box27686_8_gram526_checked

private def box27686_8_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram517_right.bind (run row27686Orientation.signs 2 0x32102173))).map Grid.toRows)
private def box27686_8_gram531_run0 : Option (Grid 12) := box27686_8_gram531_run0Rows.map Grid.ofRows
private theorem box27686_8_gram531_run0_eq : (box27686_8_gram517_right.bind (run row27686Orientation.signs 2 0x32102173)) = box27686_8_gram531_run0 := by decide +kernel

private theorem box27686_8_gram531_run : box27686_8_gram517_right.bind (run row27686Orientation.signs 2 0x32102173) = box27686_8_gram531_run0 :=
  box27686_8_gram531_run0_eq

private def box27686_8_gram531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram531_run0 0 0 1 7 (-88234466724836) false).map Grid.toRows)
private def box27686_8_gram531_left : Option (Grid 12) := box27686_8_gram531_leftRows.map Grid.ofRows
private theorem box27686_8_gram531_left_eq : splitChild? row27686Orientation.signs box27686_8_gram531_run0 0 0 1 7 (-88234466724836) false = box27686_8_gram531_left := by decide +kernel

private def box27686_8_gram531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram531_run0 0 0 1 7 (-88234466724836) true).map Grid.toRows)
private def box27686_8_gram531_right : Option (Grid 12) := box27686_8_gram531_rightRows.map Grid.ofRows
private theorem box27686_8_gram531_right_eq : splitChild? row27686Orientation.signs box27686_8_gram531_run0 0 0 1 7 (-88234466724836) true = box27686_8_gram531_right := by decide +kernel

private def box27686_8_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram531_left.bind (run row27686Orientation.signs 32 0xa980a940984090a880a4a084a983a073807387a282a1a32184a0a4908490a9402130321084a78273a07380734031a32198a087a0a940a983a0737032a2714351a32121303210807370325471a271a051a94198308230213032108493a27321738073507375a1a4714371327187317031))).map Grid.toRows)
private def box27686_8_gram532_run0 : Option (Grid 12) := box27686_8_gram532_run0Rows.map Grid.ofRows
private theorem box27686_8_gram532_run0_eq : (box27686_8_gram531_left.bind (run row27686Orientation.signs 32 0xa980a940984090a880a4a084a983a073807387a282a1a32184a0a4908490a9402130321084a78273a07380734031a32198a087a0a940a983a0737032a2714351a32121303210807370325471a271a051a94198308230213032108493a27321738073507375a1a4714371327187317031)) = box27686_8_gram532_run0 := by decide +kernel

private def box27686_8_gram532_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram532_run0.bind (run row27686Orientation.signs 24 0xa980a940984090a880a4a084a983a073807387a282a1a32184a0a4908490a9402130321084a78273a07380734031a321))).map Grid.toRows)
private def box27686_8_gram532_run32 : Option (Grid 12) := box27686_8_gram532_run32Rows.map Grid.ofRows
private theorem box27686_8_gram532_run32_eq : (box27686_8_gram532_run0.bind (run row27686Orientation.signs 24 0xa980a940984090a880a4a084a983a073807387a282a1a32184a0a4908490a9402130321084a78273a07380734031a321)) = box27686_8_gram532_run32 := by decide +kernel

private theorem box27686_8_gram532_run : box27686_8_gram531_left.bind (run row27686Orientation.signs 56 0xa980a940984090a880a4a084a983a073807387a282a1a32184a0a4908490a9402130321084a78273a07380734031a32198a087a0a940a983a0737032a2714351a32121303210807370325471a271a051a94198308230213032108493a27321738073507375a1a4714371327187317031) = box27686_8_gram532_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0xa980a940984090a880a4a084a983a073807387a282a1a32184a0a4908490a9402130321084a78273a07380734031a32198a087a0a940a983a0737032a2714351a32121303210807370325471a271a051a94198308230213032108493a27321738073507375a1a4714371327187317031 box27686_8_gram532_run0_eq (box27686_8_gram532_run32_eq)

def box27686_8_gram532 : Tree 12 := .close 56 0xa980a940984090a880a4a084a983a073807387a282a1a32184a0a4908490a9402130321084a78273a07380734031a32198a087a0a940a983a0737032a2714351a32121303210807370325471a271a051a94198308230213032108493a27321738073507375a1a4714371327187317031
private theorem box27686_8_gram532_checked : box27686_8_gram532.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram531_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram532_run (by decide +kernel)

private def box27686_8_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram531_right.bind (run row27686Orientation.signs 4 0x8073437187317031))).map Grid.toRows)
private def box27686_8_gram533_run0 : Option (Grid 12) := box27686_8_gram533_run0Rows.map Grid.ofRows
private theorem box27686_8_gram533_run0_eq : (box27686_8_gram531_right.bind (run row27686Orientation.signs 4 0x8073437187317031)) = box27686_8_gram533_run0 := by decide +kernel

private theorem box27686_8_gram533_run : box27686_8_gram531_right.bind (run row27686Orientation.signs 4 0x8073437187317031) = box27686_8_gram533_run0 :=
  box27686_8_gram533_run0_eq

private def box27686_8_gram533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram533_run0 0 0 1 10 (88234466724835) false).map Grid.toRows)
private def box27686_8_gram533_left : Option (Grid 12) := box27686_8_gram533_leftRows.map Grid.ofRows
private theorem box27686_8_gram533_left_eq : splitChild? row27686Orientation.signs box27686_8_gram533_run0 0 0 1 10 (88234466724835) false = box27686_8_gram533_left := by decide +kernel

private def box27686_8_gram533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram533_run0 0 0 1 10 (88234466724835) true).map Grid.toRows)
private def box27686_8_gram533_right : Option (Grid 12) := box27686_8_gram533_rightRows.map Grid.ofRows
private theorem box27686_8_gram533_right_eq : splitChild? row27686Orientation.signs box27686_8_gram533_run0 0 0 1 10 (88234466724835) true = box27686_8_gram533_right := by decide +kernel

private def box27686_8_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram533_left.bind (run row27686Orientation.signs 13 0x98408493a051a3419840849350734351a94184a775a154a1a471))).map Grid.toRows)
private def box27686_8_gram534_run0 : Option (Grid 12) := box27686_8_gram534_run0Rows.map Grid.ofRows
private theorem box27686_8_gram534_run0_eq : (box27686_8_gram533_left.bind (run row27686Orientation.signs 13 0x98408493a051a3419840849350734351a94184a775a154a1a471)) = box27686_8_gram534_run0 := by decide +kernel

private theorem box27686_8_gram534_run : box27686_8_gram533_left.bind (run row27686Orientation.signs 13 0x98408493a051a3419840849350734351a94184a775a154a1a471) = box27686_8_gram534_run0 :=
  box27686_8_gram534_run0_eq

private def box27686_8_gram534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram534_run0 0 0 3 7 (97007395969161) false).map Grid.toRows)
private def box27686_8_gram534_left : Option (Grid 12) := box27686_8_gram534_leftRows.map Grid.ofRows
private theorem box27686_8_gram534_left_eq : splitChild? row27686Orientation.signs box27686_8_gram534_run0 0 0 3 7 (97007395969161) false = box27686_8_gram534_left := by decide +kernel

private def box27686_8_gram534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram534_run0 0 0 3 7 (97007395969161) true).map Grid.toRows)
private def box27686_8_gram534_right : Option (Grid 12) := box27686_8_gram534_rightRows.map Grid.ofRows
private theorem box27686_8_gram534_right_eq : splitChild? row27686Orientation.signs box27686_8_gram534_run0 0 0 3 7 (97007395969161) true = box27686_8_gram534_right := by decide +kernel

private def box27686_8_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram534_left.bind (run row27686Orientation.signs 17 0x817484938473817387a198a0a940984084a787a38493a983a0738073a37143717031))).map Grid.toRows)
private def box27686_8_gram535_run0 : Option (Grid 12) := box27686_8_gram535_run0Rows.map Grid.ofRows
private theorem box27686_8_gram535_run0_eq : (box27686_8_gram534_left.bind (run row27686Orientation.signs 17 0x817484938473817387a198a0a940984084a787a38493a983a0738073a37143717031)) = box27686_8_gram535_run0 := by decide +kernel

private theorem box27686_8_gram535_run : box27686_8_gram534_left.bind (run row27686Orientation.signs 17 0x817484938473817387a198a0a940984084a787a38493a983a0738073a37143717031) = box27686_8_gram535_run0 :=
  box27686_8_gram535_run0_eq

def box27686_8_gram535 : Tree 12 := .close 17 0x817484938473817387a198a0a940984084a787a38493a983a0738073a37143717031
private theorem box27686_8_gram535_checked : box27686_8_gram535.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram534_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram535_run (by decide +kernel)

private def box27686_8_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram534_right.bind (run row27686Orientation.signs 13 0x81748493817387a1984187a084a09173a0738073a37143717031))).map Grid.toRows)
private def box27686_8_gram536_run0 : Option (Grid 12) := box27686_8_gram536_run0Rows.map Grid.ofRows
private theorem box27686_8_gram536_run0_eq : (box27686_8_gram534_right.bind (run row27686Orientation.signs 13 0x81748493817387a1984187a084a09173a0738073a37143717031)) = box27686_8_gram536_run0 := by decide +kernel

private theorem box27686_8_gram536_run : box27686_8_gram534_right.bind (run row27686Orientation.signs 13 0x81748493817387a1984187a084a09173a0738073a37143717031) = box27686_8_gram536_run0 :=
  box27686_8_gram536_run0_eq

def box27686_8_gram536 : Tree 12 := .close 13 0x81748493817387a1984187a084a09173a0738073a37143717031
private theorem box27686_8_gram536_checked : box27686_8_gram536.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram534_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram536_run (by decide +kernel)

def box27686_8_gram534 : Tree 12 := .split 13 0x98408493a051a3419840849350734351a94184a775a154a1a471 3 7 (97007395969161) box27686_8_gram535 box27686_8_gram536
private theorem box27686_8_gram534_checked : box27686_8_gram534.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram533_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram534_run box27686_8_gram534_left_eq box27686_8_gram534_right_eq box27686_8_gram535_checked box27686_8_gram536_checked

private def box27686_8_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram533_right.bind (run row27686Orientation.signs 11 0xa051a3419840849350734351a94184a775a154a1a471))).map Grid.toRows)
private def box27686_8_gram537_run0 : Option (Grid 12) := box27686_8_gram537_run0Rows.map Grid.ofRows
private theorem box27686_8_gram537_run0_eq : (box27686_8_gram533_right.bind (run row27686Orientation.signs 11 0xa051a3419840849350734351a94184a775a154a1a471)) = box27686_8_gram537_run0 := by decide +kernel

private theorem box27686_8_gram537_run : box27686_8_gram533_right.bind (run row27686Orientation.signs 11 0xa051a3419840849350734351a94184a775a154a1a471) = box27686_8_gram537_run0 :=
  box27686_8_gram537_run0_eq

private def box27686_8_gram537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram537_run0 0 0 3 7 (97007395969161) false).map Grid.toRows)
private def box27686_8_gram537_left : Option (Grid 12) := box27686_8_gram537_leftRows.map Grid.ofRows
private theorem box27686_8_gram537_left_eq : splitChild? row27686Orientation.signs box27686_8_gram537_run0 0 0 3 7 (97007395969161) false = box27686_8_gram537_left := by decide +kernel

private def box27686_8_gram537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram537_run0 0 0 3 7 (97007395969161) true).map Grid.toRows)
private def box27686_8_gram537_right : Option (Grid 12) := box27686_8_gram537_rightRows.map Grid.ofRows
private theorem box27686_8_gram537_right_eq : splitChild? row27686Orientation.signs box27686_8_gram537_run0 0 0 3 7 (97007395969161) true = box27686_8_gram537_right := by decide +kernel

private def box27686_8_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram537_left.bind (run row27686Orientation.signs 9 0x984084a084934031a0738073a37143717031))).map Grid.toRows)
private def box27686_8_gram538_run0 : Option (Grid 12) := box27686_8_gram538_run0Rows.map Grid.ofRows
private theorem box27686_8_gram538_run0_eq : (box27686_8_gram537_left.bind (run row27686Orientation.signs 9 0x984084a084934031a0738073a37143717031)) = box27686_8_gram538_run0 := by decide +kernel

private theorem box27686_8_gram538_run : box27686_8_gram537_left.bind (run row27686Orientation.signs 9 0x984084a084934031a0738073a37143717031) = box27686_8_gram538_run0 :=
  box27686_8_gram538_run0_eq

private def box27686_8_gram538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram538_run0 0 0 1 7 (-76512878925349) false).map Grid.toRows)
private def box27686_8_gram538_left : Option (Grid 12) := box27686_8_gram538_leftRows.map Grid.ofRows
private theorem box27686_8_gram538_left_eq : splitChild? row27686Orientation.signs box27686_8_gram538_run0 0 0 1 7 (-76512878925349) false = box27686_8_gram538_left := by decide +kernel

private def box27686_8_gram538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram538_run0 0 0 1 7 (-76512878925349) true).map Grid.toRows)
private def box27686_8_gram538_right : Option (Grid 12) := box27686_8_gram538_rightRows.map Grid.ofRows
private theorem box27686_8_gram538_right_eq : splitChild? row27686Orientation.signs box27686_8_gram538_run0 0 0 1 7 (-76512878925349) true = box27686_8_gram538_right := by decide +kernel

private def box27686_8_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram538_left.bind (run row27686Orientation.signs 7 0xa094a0848493a983a471a3714371))).map Grid.toRows)
private def box27686_8_gram539_run0 : Option (Grid 12) := box27686_8_gram539_run0Rows.map Grid.ofRows
private theorem box27686_8_gram539_run0_eq : (box27686_8_gram538_left.bind (run row27686Orientation.signs 7 0xa094a0848493a983a471a3714371)) = box27686_8_gram539_run0 := by decide +kernel

private theorem box27686_8_gram539_run : box27686_8_gram538_left.bind (run row27686Orientation.signs 7 0xa094a0848493a983a471a3714371) = box27686_8_gram539_run0 :=
  box27686_8_gram539_run0_eq

def box27686_8_gram539 : Tree 12 := .close 7 0xa094a0848493a983a471a3714371
private theorem box27686_8_gram539_checked : box27686_8_gram539.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram538_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram539_run (by decide +kernel)

private def box27686_8_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram538_right.bind (run row27686Orientation.signs 15 0xa84184a081a0a49080a4a094a08484938193a98391438043a471a3714371))).map Grid.toRows)
private def box27686_8_gram540_run0 : Option (Grid 12) := box27686_8_gram540_run0Rows.map Grid.ofRows
private theorem box27686_8_gram540_run0_eq : (box27686_8_gram538_right.bind (run row27686Orientation.signs 15 0xa84184a081a0a49080a4a094a08484938193a98391438043a471a3714371)) = box27686_8_gram540_run0 := by decide +kernel

private theorem box27686_8_gram540_run : box27686_8_gram538_right.bind (run row27686Orientation.signs 15 0xa84184a081a0a49080a4a094a08484938193a98391438043a471a3714371) = box27686_8_gram540_run0 :=
  box27686_8_gram540_run0_eq

def box27686_8_gram540 : Tree 12 := .close 15 0xa84184a081a0a49080a4a094a08484938193a98391438043a471a3714371
private theorem box27686_8_gram540_checked : box27686_8_gram540.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram538_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram540_run (by decide +kernel)

def box27686_8_gram538 : Tree 12 := .split 9 0x984084a084934031a0738073a37143717031 1 7 (-76512878925349) box27686_8_gram539 box27686_8_gram540
private theorem box27686_8_gram538_checked : box27686_8_gram538.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram537_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram538_run box27686_8_gram538_left_eq box27686_8_gram538_right_eq box27686_8_gram539_checked box27686_8_gram540_checked

private def box27686_8_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram537_right.bind (run row27686Orientation.signs 15 0x917497839183817387a198a087a0a9409840a9839173a0738073a3717031))).map Grid.toRows)
private def box27686_8_gram541_run0 : Option (Grid 12) := box27686_8_gram541_run0Rows.map Grid.ofRows
private theorem box27686_8_gram541_run0_eq : (box27686_8_gram537_right.bind (run row27686Orientation.signs 15 0x917497839183817387a198a087a0a9409840a9839173a0738073a3717031)) = box27686_8_gram541_run0 := by decide +kernel

private theorem box27686_8_gram541_run : box27686_8_gram537_right.bind (run row27686Orientation.signs 15 0x917497839183817387a198a087a0a9409840a9839173a0738073a3717031) = box27686_8_gram541_run0 :=
  box27686_8_gram541_run0_eq

def box27686_8_gram541 : Tree 12 := .close 15 0x917497839183817387a198a087a0a9409840a9839173a0738073a3717031
private theorem box27686_8_gram541_checked : box27686_8_gram541.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram537_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram541_run (by decide +kernel)

def box27686_8_gram537 : Tree 12 := .split 11 0xa051a3419840849350734351a94184a775a154a1a471 3 7 (97007395969161) box27686_8_gram538 box27686_8_gram541
private theorem box27686_8_gram537_checked : box27686_8_gram537.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram533_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram537_run box27686_8_gram537_left_eq box27686_8_gram537_right_eq box27686_8_gram538_checked box27686_8_gram541_checked

def box27686_8_gram533 : Tree 12 := .split 4 0x8073437187317031 1 10 (88234466724835) box27686_8_gram534 box27686_8_gram537
private theorem box27686_8_gram533_checked : box27686_8_gram533.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram531_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram533_run box27686_8_gram533_left_eq box27686_8_gram533_right_eq box27686_8_gram534_checked box27686_8_gram537_checked

def box27686_8_gram531 : Tree 12 := .split 2 0x32102173 1 7 (-88234466724836) box27686_8_gram532 box27686_8_gram533
private theorem box27686_8_gram531_checked : box27686_8_gram531.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram517_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram531_run box27686_8_gram531_left_eq box27686_8_gram531_right_eq box27686_8_gram532_checked box27686_8_gram533_checked

def box27686_8_gram517 : Tree 12 := .split 0 0x0 3 7 (84958179441322) box27686_8_gram518 box27686_8_gram531
private theorem box27686_8_gram517_checked : box27686_8_gram517.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram505_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram517_run box27686_8_gram517_left_eq box27686_8_gram517_right_eq box27686_8_gram518_checked box27686_8_gram531_checked

def box27686_8_gram505 : Tree 12 := .split 0 0x0 1 10 (64791291125860) box27686_8_gram506 box27686_8_gram517
theorem box27686_8_gram505_checked : box27686_8_gram505.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram504_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram505_run box27686_8_gram505_left_eq box27686_8_gram505_right_eq box27686_8_gram506_checked box27686_8_gram517_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
