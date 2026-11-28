module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.Bounds

/-! # Gram checks for row 30328 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_21_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram442_right.bind (run row30328Orientation.signs 1 0x65a7))).map Grid.toRows)
private def box30328_21_gram506_run0 : Option (Grid 12) := box30328_21_gram506_run0Rows.map Grid.ofRows
private theorem box30328_21_gram506_run0_eq : (box30328_21_gram442_right.bind (run row30328Orientation.signs 1 0x65a7)) = box30328_21_gram506_run0 := by decide +kernel

private theorem box30328_21_gram506_run : box30328_21_gram442_right.bind (run row30328Orientation.signs 1 0x65a7) = box30328_21_gram506_run0 :=
  box30328_21_gram506_run0_eq

private def box30328_21_gram506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram506_run0 0 0 0 5 (162126409134170) false).map Grid.toRows)
private def box30328_21_gram506_left : Option (Grid 12) := box30328_21_gram506_leftRows.map Grid.ofRows
private theorem box30328_21_gram506_left_eq : splitChild? row30328Orientation.signs box30328_21_gram506_run0 0 0 0 5 (162126409134170) false = box30328_21_gram506_left := by decide +kernel

private def box30328_21_gram506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram506_run0 0 0 0 5 (162126409134170) true).map Grid.toRows)
private def box30328_21_gram506_right : Option (Grid 12) := box30328_21_gram506_rightRows.map Grid.ofRows
private theorem box30328_21_gram506_right_eq : splitChild? row30328Orientation.signs box30328_21_gram506_run0 0 0 0 5 (162126409134170) true = box30328_21_gram506_right := by decide +kernel

private theorem box30328_21_gram507_run : box30328_21_gram506_left.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram506_left :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram506_left

private def box30328_21_gram507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram506_left 0 0 0 7 (162126409134170) false).map Grid.toRows)
private def box30328_21_gram507_left : Option (Grid 12) := box30328_21_gram507_leftRows.map Grid.ofRows
private theorem box30328_21_gram507_left_eq : splitChild? row30328Orientation.signs box30328_21_gram506_left 0 0 0 7 (162126409134170) false = box30328_21_gram507_left := by decide +kernel

private def box30328_21_gram507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram506_left 0 0 0 7 (162126409134170) true).map Grid.toRows)
private def box30328_21_gram507_right : Option (Grid 12) := box30328_21_gram507_rightRows.map Grid.ofRows
private theorem box30328_21_gram507_right_eq : splitChild? row30328Orientation.signs box30328_21_gram506_left 0 0 0 7 (162126409134170) true = box30328_21_gram507_right := by decide +kernel

private theorem box30328_21_gram508_run : box30328_21_gram507_left.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram507_left :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram507_left

private def box30328_21_gram508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram507_left 0 0 5 7 (-85203249883937) false).map Grid.toRows)
private def box30328_21_gram508_left : Option (Grid 12) := box30328_21_gram508_leftRows.map Grid.ofRows
private theorem box30328_21_gram508_left_eq : splitChild? row30328Orientation.signs box30328_21_gram507_left 0 0 5 7 (-85203249883937) false = box30328_21_gram508_left := by decide +kernel

private def box30328_21_gram508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram507_left 0 0 5 7 (-85203249883937) true).map Grid.toRows)
private def box30328_21_gram508_right : Option (Grid 12) := box30328_21_gram508_rightRows.map Grid.ofRows
private theorem box30328_21_gram508_right_eq : splitChild? row30328Orientation.signs box30328_21_gram507_left 0 0 5 7 (-85203249883937) true = box30328_21_gram508_right := by decide +kernel

private def box30328_21_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram508_left.bind (run row30328Orientation.signs 9 0xb2a672a680736052a6b765b7b3a787b5ba75))).map Grid.toRows)
private def box30328_21_gram509_run0 : Option (Grid 12) := box30328_21_gram509_run0Rows.map Grid.ofRows
private theorem box30328_21_gram509_run0_eq : (box30328_21_gram508_left.bind (run row30328Orientation.signs 9 0xb2a672a680736052a6b765b7b3a787b5ba75)) = box30328_21_gram509_run0 := by decide +kernel

private theorem box30328_21_gram509_run : box30328_21_gram508_left.bind (run row30328Orientation.signs 9 0xb2a672a680736052a6b765b7b3a787b5ba75) = box30328_21_gram509_run0 :=
  box30328_21_gram509_run0_eq

private def box30328_21_gram509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram509_run0 0 0 0 5 (139263774643868) false).map Grid.toRows)
private def box30328_21_gram509_left : Option (Grid 12) := box30328_21_gram509_leftRows.map Grid.ofRows
private theorem box30328_21_gram509_left_eq : splitChild? row30328Orientation.signs box30328_21_gram509_run0 0 0 0 5 (139263774643868) false = box30328_21_gram509_left := by decide +kernel

private def box30328_21_gram509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram509_run0 0 0 0 5 (139263774643868) true).map Grid.toRows)
private def box30328_21_gram509_right : Option (Grid 12) := box30328_21_gram509_rightRows.map Grid.ofRows
private theorem box30328_21_gram509_right_eq : splitChild? row30328Orientation.signs box30328_21_gram509_run0 0 0 0 5 (139263774643868) true = box30328_21_gram509_right := by decide +kernel

private def box30328_21_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram509_left.bind (run row30328Orientation.signs 2 0x82b68650))).map Grid.toRows)
private def box30328_21_gram510_run0 : Option (Grid 12) := box30328_21_gram510_run0Rows.map Grid.ofRows
private theorem box30328_21_gram510_run0_eq : (box30328_21_gram509_left.bind (run row30328Orientation.signs 2 0x82b68650)) = box30328_21_gram510_run0 := by decide +kernel

private theorem box30328_21_gram510_run : box30328_21_gram509_left.bind (run row30328Orientation.signs 2 0x82b68650) = box30328_21_gram510_run0 :=
  box30328_21_gram510_run0_eq

private def box30328_21_gram510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram510_run0 0 0 0 7 (139263774643868) false).map Grid.toRows)
private def box30328_21_gram510_left : Option (Grid 12) := box30328_21_gram510_leftRows.map Grid.ofRows
private theorem box30328_21_gram510_left_eq : splitChild? row30328Orientation.signs box30328_21_gram510_run0 0 0 0 7 (139263774643868) false = box30328_21_gram510_left := by decide +kernel

private def box30328_21_gram510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram510_run0 0 0 0 7 (139263774643868) true).map Grid.toRows)
private def box30328_21_gram510_right : Option (Grid 12) := box30328_21_gram510_rightRows.map Grid.ofRows
private theorem box30328_21_gram510_right_eq : splitChild? row30328Orientation.signs box30328_21_gram510_run0 0 0 0 7 (139263774643868) true = box30328_21_gram510_right := by decide +kernel

private def box30328_21_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram510_left.bind (run row30328Orientation.signs 12 0x70636052763063b86587b387867587308052825082303270))).map Grid.toRows)
private def box30328_21_gram511_run0 : Option (Grid 12) := box30328_21_gram511_run0Rows.map Grid.ofRows
private theorem box30328_21_gram511_run0_eq : (box30328_21_gram510_left.bind (run row30328Orientation.signs 12 0x70636052763063b86587b387867587308052825082303270)) = box30328_21_gram511_run0 := by decide +kernel

private theorem box30328_21_gram511_run : box30328_21_gram510_left.bind (run row30328Orientation.signs 12 0x70636052763063b86587b387867587308052825082303270) = box30328_21_gram511_run0 :=
  box30328_21_gram511_run0_eq

def box30328_21_gram511 : Tree 12 := .close 12 0x70636052763063b86587b387867587308052825082303270
private theorem box30328_21_gram511_checked : box30328_21_gram511.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram510_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram511_run (by decide +kernel)

private def box30328_21_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram510_right.bind (run row30328Orientation.signs 20 0x75b8857676858730652060b8b0528052865082508230b0a782b6b2a6a0738073a672a07232707230))).map Grid.toRows)
private def box30328_21_gram512_run0 : Option (Grid 12) := box30328_21_gram512_run0Rows.map Grid.ofRows
private theorem box30328_21_gram512_run0_eq : (box30328_21_gram510_right.bind (run row30328Orientation.signs 20 0x75b8857676858730652060b8b0528052865082508230b0a782b6b2a6a0738073a672a07232707230)) = box30328_21_gram512_run0 := by decide +kernel

private theorem box30328_21_gram512_run : box30328_21_gram510_right.bind (run row30328Orientation.signs 20 0x75b8857676858730652060b8b0528052865082508230b0a782b6b2a6a0738073a672a07232707230) = box30328_21_gram512_run0 :=
  box30328_21_gram512_run0_eq

def box30328_21_gram512 : Tree 12 := .close 20 0x75b8857676858730652060b8b0528052865082508230b0a782b6b2a6a0738073a672a07232707230
private theorem box30328_21_gram512_checked : box30328_21_gram512.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram510_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram512_run (by decide +kernel)

def box30328_21_gram510 : Tree 12 := .split 2 0x82b68650 0 7 (139263774643868) box30328_21_gram511 box30328_21_gram512
private theorem box30328_21_gram510_checked : box30328_21_gram510.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram509_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram510_run box30328_21_gram510_left_eq box30328_21_gram510_right_eq box30328_21_gram511_checked box30328_21_gram512_checked

private def box30328_21_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram509_right.bind (run row30328Orientation.signs 3 0x82b686506052))).map Grid.toRows)
private def box30328_21_gram513_run0 : Option (Grid 12) := box30328_21_gram513_run0Rows.map Grid.ofRows
private theorem box30328_21_gram513_run0_eq : (box30328_21_gram509_right.bind (run row30328Orientation.signs 3 0x82b686506052)) = box30328_21_gram513_run0 := by decide +kernel

private theorem box30328_21_gram513_run : box30328_21_gram509_right.bind (run row30328Orientation.signs 3 0x82b686506052) = box30328_21_gram513_run0 :=
  box30328_21_gram513_run0_eq

private def box30328_21_gram513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram513_run0 0 0 0 7 (139263774643868) false).map Grid.toRows)
private def box30328_21_gram513_left : Option (Grid 12) := box30328_21_gram513_leftRows.map Grid.ofRows
private theorem box30328_21_gram513_left_eq : splitChild? row30328Orientation.signs box30328_21_gram513_run0 0 0 0 7 (139263774643868) false = box30328_21_gram513_left := by decide +kernel

private def box30328_21_gram513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram513_run0 0 0 0 7 (139263774643868) true).map Grid.toRows)
private def box30328_21_gram513_right : Option (Grid 12) := box30328_21_gram513_rightRows.map Grid.ofRows
private theorem box30328_21_gram513_right_eq : splitChild? row30328Orientation.signs box30328_21_gram513_run0 0 0 0 7 (139263774643868) true = box30328_21_gram513_right := by decide +kernel

private def box30328_21_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram513_left.bind (run row30328Orientation.signs 11 0x652065876073873063b8b37680526370823063723270))).map Grid.toRows)
private def box30328_21_gram514_run0 : Option (Grid 12) := box30328_21_gram514_run0Rows.map Grid.ofRows
private theorem box30328_21_gram514_run0_eq : (box30328_21_gram513_left.bind (run row30328Orientation.signs 11 0x652065876073873063b8b37680526370823063723270)) = box30328_21_gram514_run0 := by decide +kernel

private theorem box30328_21_gram514_run : box30328_21_gram513_left.bind (run row30328Orientation.signs 11 0x652065876073873063b8b37680526370823063723270) = box30328_21_gram514_run0 :=
  box30328_21_gram514_run0_eq

def box30328_21_gram514 : Tree 12 := .close 11 0x652065876073873063b8b37680526370823063723270
private theorem box30328_21_gram514_checked : box30328_21_gram514.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram513_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram514_run (by decide +kernel)

private def box30328_21_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram513_right.bind (run row30328Orientation.signs 8 0xb8738730805282508273807332707230))).map Grid.toRows)
private def box30328_21_gram515_run0 : Option (Grid 12) := box30328_21_gram515_run0Rows.map Grid.ofRows
private theorem box30328_21_gram515_run0_eq : (box30328_21_gram513_right.bind (run row30328Orientation.signs 8 0xb8738730805282508273807332707230)) = box30328_21_gram515_run0 := by decide +kernel

private theorem box30328_21_gram515_run : box30328_21_gram513_right.bind (run row30328Orientation.signs 8 0xb8738730805282508273807332707230) = box30328_21_gram515_run0 :=
  box30328_21_gram515_run0_eq

def box30328_21_gram515 : Tree 12 := .close 8 0xb8738730805282508273807332707230
private theorem box30328_21_gram515_checked : box30328_21_gram515.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram513_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram515_run (by decide +kernel)

def box30328_21_gram513 : Tree 12 := .split 3 0x82b686506052 0 7 (139263774643868) box30328_21_gram514 box30328_21_gram515
private theorem box30328_21_gram513_checked : box30328_21_gram513.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram509_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram513_run box30328_21_gram513_left_eq box30328_21_gram513_right_eq box30328_21_gram514_checked box30328_21_gram515_checked

def box30328_21_gram509 : Tree 12 := .split 9 0xb2a672a680736052a6b765b7b3a787b5ba75 0 5 (139263774643868) box30328_21_gram510 box30328_21_gram513
private theorem box30328_21_gram509_checked : box30328_21_gram509.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram508_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram509_run box30328_21_gram509_left_eq box30328_21_gram509_right_eq box30328_21_gram510_checked box30328_21_gram513_checked

private def box30328_21_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram508_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_21_gram516_run0 : Option (Grid 12) := box30328_21_gram516_run0Rows.map Grid.ofRows
private theorem box30328_21_gram516_run0_eq : (box30328_21_gram508_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_21_gram516_run0 := by decide +kernel

private theorem box30328_21_gram516_run : box30328_21_gram508_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_21_gram516_run0 :=
  box30328_21_gram516_run0_eq

def box30328_21_gram516 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_21_gram516_checked : box30328_21_gram516.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram508_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram516_run (by decide +kernel)

def box30328_21_gram508 : Tree 12 := .split 0 0x0 5 7 (-85203249883937) box30328_21_gram509 box30328_21_gram516
private theorem box30328_21_gram508_checked : box30328_21_gram508.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram507_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram508_run box30328_21_gram508_left_eq box30328_21_gram508_right_eq box30328_21_gram509_checked box30328_21_gram516_checked

private def box30328_21_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram507_right.bind (run row30328Orientation.signs 7 0x723032a772a6a672a37232707230))).map Grid.toRows)
private def box30328_21_gram517_run0 : Option (Grid 12) := box30328_21_gram517_run0Rows.map Grid.ofRows
private theorem box30328_21_gram517_run0_eq : (box30328_21_gram507_right.bind (run row30328Orientation.signs 7 0x723032a772a6a672a37232707230)) = box30328_21_gram517_run0 := by decide +kernel

private theorem box30328_21_gram517_run : box30328_21_gram507_right.bind (run row30328Orientation.signs 7 0x723032a772a6a672a37232707230) = box30328_21_gram517_run0 :=
  box30328_21_gram517_run0_eq

def box30328_21_gram517 : Tree 12 := .close 7 0x723032a772a6a672a37232707230
private theorem box30328_21_gram517_checked : box30328_21_gram517.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram507_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram517_run (by decide +kernel)

def box30328_21_gram507 : Tree 12 := .split 0 0x0 0 7 (162126409134170) box30328_21_gram508 box30328_21_gram517
private theorem box30328_21_gram507_checked : box30328_21_gram507.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram506_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram507_run box30328_21_gram507_left_eq box30328_21_gram507_right_eq box30328_21_gram508_checked box30328_21_gram517_checked

private def box30328_21_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram506_right.bind (run row30328Orientation.signs 1 0xa052))).map Grid.toRows)
private def box30328_21_gram518_run0 : Option (Grid 12) := box30328_21_gram518_run0Rows.map Grid.ofRows
private theorem box30328_21_gram518_run0_eq : (box30328_21_gram506_right.bind (run row30328Orientation.signs 1 0xa052)) = box30328_21_gram518_run0 := by decide +kernel

private theorem box30328_21_gram518_run : box30328_21_gram506_right.bind (run row30328Orientation.signs 1 0xa052) = box30328_21_gram518_run0 :=
  box30328_21_gram518_run0_eq

private def box30328_21_gram518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram518_run0 0 0 0 7 (162126409134170) false).map Grid.toRows)
private def box30328_21_gram518_left : Option (Grid 12) := box30328_21_gram518_leftRows.map Grid.ofRows
private theorem box30328_21_gram518_left_eq : splitChild? row30328Orientation.signs box30328_21_gram518_run0 0 0 0 7 (162126409134170) false = box30328_21_gram518_left := by decide +kernel

private def box30328_21_gram518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram518_run0 0 0 0 7 (162126409134170) true).map Grid.toRows)
private def box30328_21_gram518_right : Option (Grid 12) := box30328_21_gram518_rightRows.map Grid.ofRows
private theorem box30328_21_gram518_right_eq : splitChild? row30328Orientation.signs box30328_21_gram518_run0 0 0 0 7 (162126409134170) true = box30328_21_gram518_right := by decide +kernel

private theorem box30328_21_gram519_run : box30328_21_gram518_left.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram518_left :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram518_left

private def box30328_21_gram519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram518_left 0 0 5 7 (-85203249883937) false).map Grid.toRows)
private def box30328_21_gram519_left : Option (Grid 12) := box30328_21_gram519_leftRows.map Grid.ofRows
private theorem box30328_21_gram519_left_eq : splitChild? row30328Orientation.signs box30328_21_gram518_left 0 0 5 7 (-85203249883937) false = box30328_21_gram519_left := by decide +kernel

private def box30328_21_gram519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram518_left 0 0 5 7 (-85203249883937) true).map Grid.toRows)
private def box30328_21_gram519_right : Option (Grid 12) := box30328_21_gram519_rightRows.map Grid.ofRows
private theorem box30328_21_gram519_right_eq : splitChild? row30328Orientation.signs box30328_21_gram518_left 0 0 5 7 (-85203249883937) true = box30328_21_gram519_right := by decide +kernel

private def box30328_21_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram519_left.bind (run row30328Orientation.signs 5 0x65b7b3a787b5ba758675))).map Grid.toRows)
private def box30328_21_gram520_run0 : Option (Grid 12) := box30328_21_gram520_run0Rows.map Grid.ofRows
private theorem box30328_21_gram520_run0_eq : (box30328_21_gram519_left.bind (run row30328Orientation.signs 5 0x65b7b3a787b5ba758675)) = box30328_21_gram520_run0 := by decide +kernel

private theorem box30328_21_gram520_run : box30328_21_gram519_left.bind (run row30328Orientation.signs 5 0x65b7b3a787b5ba758675) = box30328_21_gram520_run0 :=
  box30328_21_gram520_run0_eq

private def box30328_21_gram520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram520_run0 0 0 0 5 (184989043624472) false).map Grid.toRows)
private def box30328_21_gram520_left : Option (Grid 12) := box30328_21_gram520_leftRows.map Grid.ofRows
private theorem box30328_21_gram520_left_eq : splitChild? row30328Orientation.signs box30328_21_gram520_run0 0 0 0 5 (184989043624472) false = box30328_21_gram520_left := by decide +kernel

private def box30328_21_gram520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram520_run0 0 0 0 5 (184989043624472) true).map Grid.toRows)
private def box30328_21_gram520_right : Option (Grid 12) := box30328_21_gram520_rightRows.map Grid.ofRows
private theorem box30328_21_gram520_right_eq : splitChild? row30328Orientation.signs box30328_21_gram520_run0 0 0 0 5 (184989043624472) true = box30328_21_gram520_right := by decide +kernel

private def box30328_21_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram520_left.bind (run row30328Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30328_21_gram521_run0 : Option (Grid 12) := box30328_21_gram521_run0Rows.map Grid.ofRows
private theorem box30328_21_gram521_run0_eq : (box30328_21_gram520_left.bind (run row30328Orientation.signs 1 0x6052)) = box30328_21_gram521_run0 := by decide +kernel

private theorem box30328_21_gram521_run : box30328_21_gram520_left.bind (run row30328Orientation.signs 1 0x6052) = box30328_21_gram521_run0 :=
  box30328_21_gram521_run0_eq

private def box30328_21_gram521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram521_run0 0 0 0 7 (139263774643868) false).map Grid.toRows)
private def box30328_21_gram521_left : Option (Grid 12) := box30328_21_gram521_leftRows.map Grid.ofRows
private theorem box30328_21_gram521_left_eq : splitChild? row30328Orientation.signs box30328_21_gram521_run0 0 0 0 7 (139263774643868) false = box30328_21_gram521_left := by decide +kernel

private def box30328_21_gram521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram521_run0 0 0 0 7 (139263774643868) true).map Grid.toRows)
private def box30328_21_gram521_right : Option (Grid 12) := box30328_21_gram521_rightRows.map Grid.ofRows
private theorem box30328_21_gram521_right_eq : splitChild? row30328Orientation.signs box30328_21_gram521_run0 0 0 0 7 (139263774643868) true = box30328_21_gram521_right := by decide +kernel

private def box30328_21_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram521_left.bind (run row30328Orientation.signs 14 0x7063605263707630652063b8b3768673607363b8b376637063723270))).map Grid.toRows)
private def box30328_21_gram522_run0 : Option (Grid 12) := box30328_21_gram522_run0Rows.map Grid.ofRows
private theorem box30328_21_gram522_run0_eq : (box30328_21_gram521_left.bind (run row30328Orientation.signs 14 0x7063605263707630652063b8b3768673607363b8b376637063723270)) = box30328_21_gram522_run0 := by decide +kernel

private theorem box30328_21_gram522_run : box30328_21_gram521_left.bind (run row30328Orientation.signs 14 0x7063605263707630652063b8b3768673607363b8b376637063723270) = box30328_21_gram522_run0 :=
  box30328_21_gram522_run0_eq

def box30328_21_gram522 : Tree 12 := .close 14 0x7063605263707630652063b8b3768673607363b8b376637063723270
private theorem box30328_21_gram522_checked : box30328_21_gram522.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram521_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram522_run (by decide +kernel)

private def box30328_21_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram521_right.bind (run row30328Orientation.signs 23 0x7680867087608730763063b8b376867587658052605265a0637082508730823082b6b2a6a0738073637232707230))).map Grid.toRows)
private def box30328_21_gram523_run0 : Option (Grid 12) := box30328_21_gram523_run0Rows.map Grid.ofRows
private theorem box30328_21_gram523_run0_eq : (box30328_21_gram521_right.bind (run row30328Orientation.signs 23 0x7680867087608730763063b8b376867587658052605265a0637082508730823082b6b2a6a0738073637232707230)) = box30328_21_gram523_run0 := by decide +kernel

private theorem box30328_21_gram523_run : box30328_21_gram521_right.bind (run row30328Orientation.signs 23 0x7680867087608730763063b8b376867587658052605265a0637082508730823082b6b2a6a0738073637232707230) = box30328_21_gram523_run0 :=
  box30328_21_gram523_run0_eq

def box30328_21_gram523 : Tree 12 := .close 23 0x7680867087608730763063b8b376867587658052605265a0637082508730823082b6b2a6a0738073637232707230
private theorem box30328_21_gram523_checked : box30328_21_gram523.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram521_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram523_run (by decide +kernel)

def box30328_21_gram521 : Tree 12 := .split 1 0x6052 0 7 (139263774643868) box30328_21_gram522 box30328_21_gram523
private theorem box30328_21_gram521_checked : box30328_21_gram521.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram520_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram521_run box30328_21_gram521_left_eq box30328_21_gram521_right_eq box30328_21_gram522_checked box30328_21_gram523_checked

private def box30328_21_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram520_right.bind (run row30328Orientation.signs 4 0x876565a06052a052))).map Grid.toRows)
private def box30328_21_gram524_run0 : Option (Grid 12) := box30328_21_gram524_run0Rows.map Grid.ofRows
private theorem box30328_21_gram524_run0_eq : (box30328_21_gram520_right.bind (run row30328Orientation.signs 4 0x876565a06052a052)) = box30328_21_gram524_run0 := by decide +kernel

private theorem box30328_21_gram524_run : box30328_21_gram520_right.bind (run row30328Orientation.signs 4 0x876565a06052a052) = box30328_21_gram524_run0 :=
  box30328_21_gram524_run0_eq

private def box30328_21_gram524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram524_run0 0 0 0 7 (139263774643868) false).map Grid.toRows)
private def box30328_21_gram524_left : Option (Grid 12) := box30328_21_gram524_leftRows.map Grid.ofRows
private theorem box30328_21_gram524_left_eq : splitChild? row30328Orientation.signs box30328_21_gram524_run0 0 0 0 7 (139263774643868) false = box30328_21_gram524_left := by decide +kernel

private def box30328_21_gram524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram524_run0 0 0 0 7 (139263774643868) true).map Grid.toRows)
private def box30328_21_gram524_right : Option (Grid 12) := box30328_21_gram524_rightRows.map Grid.ofRows
private theorem box30328_21_gram524_right_eq : splitChild? row30328Orientation.signs box30328_21_gram524_run0 0 0 0 7 (139263774643868) true = box30328_21_gram524_right := by decide +kernel

private def box30328_21_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram524_left.bind (run row30328Orientation.signs 14 0x5062607363b8b3768670637063b8b37680736372605272a032a0a370))).map Grid.toRows)
private def box30328_21_gram525_run0 : Option (Grid 12) := box30328_21_gram525_run0Rows.map Grid.ofRows
private theorem box30328_21_gram525_run0_eq : (box30328_21_gram524_left.bind (run row30328Orientation.signs 14 0x5062607363b8b3768670637063b8b37680736372605272a032a0a370)) = box30328_21_gram525_run0 := by decide +kernel

private theorem box30328_21_gram525_run : box30328_21_gram524_left.bind (run row30328Orientation.signs 14 0x5062607363b8b3768670637063b8b37680736372605272a032a0a370) = box30328_21_gram525_run0 :=
  box30328_21_gram525_run0_eq

def box30328_21_gram525 : Tree 12 := .close 14 0x5062607363b8b3768670637063b8b37680736372605272a032a0a370
private theorem box30328_21_gram525_checked : box30328_21_gram525.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram524_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram525_run (by decide +kernel)

private def box30328_21_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram524_right.bind (run row30328Orientation.signs 2 0xa750a073))).map Grid.toRows)
private def box30328_21_gram526_run0 : Option (Grid 12) := box30328_21_gram526_run0Rows.map Grid.ofRows
private theorem box30328_21_gram526_run0_eq : (box30328_21_gram524_right.bind (run row30328Orientation.signs 2 0xa750a073)) = box30328_21_gram526_run0 := by decide +kernel

private theorem box30328_21_gram526_run : box30328_21_gram524_right.bind (run row30328Orientation.signs 2 0xa750a073) = box30328_21_gram526_run0 :=
  box30328_21_gram526_run0_eq

def box30328_21_gram526 : Tree 12 := .close 2 0xa750a073
private theorem box30328_21_gram526_checked : box30328_21_gram526.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram524_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram526_run (by decide +kernel)

def box30328_21_gram524 : Tree 12 := .split 4 0x876565a06052a052 0 7 (139263774643868) box30328_21_gram525 box30328_21_gram526
private theorem box30328_21_gram524_checked : box30328_21_gram524.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram520_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram524_run box30328_21_gram524_left_eq box30328_21_gram524_right_eq box30328_21_gram525_checked box30328_21_gram526_checked

def box30328_21_gram520 : Tree 12 := .split 5 0x65b7b3a787b5ba758675 0 5 (184989043624472) box30328_21_gram521 box30328_21_gram524
private theorem box30328_21_gram520_checked : box30328_21_gram520.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram519_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram520_run box30328_21_gram520_left_eq box30328_21_gram520_right_eq box30328_21_gram521_checked box30328_21_gram524_checked

private def box30328_21_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram519_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_21_gram527_run0 : Option (Grid 12) := box30328_21_gram527_run0Rows.map Grid.ofRows
private theorem box30328_21_gram527_run0_eq : (box30328_21_gram519_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_21_gram527_run0 := by decide +kernel

private theorem box30328_21_gram527_run : box30328_21_gram519_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_21_gram527_run0 :=
  box30328_21_gram527_run0_eq

def box30328_21_gram527 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_21_gram527_checked : box30328_21_gram527.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram519_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram527_run (by decide +kernel)

def box30328_21_gram519 : Tree 12 := .split 0 0x0 5 7 (-85203249883937) box30328_21_gram520 box30328_21_gram527
private theorem box30328_21_gram519_checked : box30328_21_gram519.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram518_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram519_run box30328_21_gram519_left_eq box30328_21_gram519_right_eq box30328_21_gram520_checked box30328_21_gram527_checked

private def box30328_21_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram518_right.bind (run row30328Orientation.signs 7 0x723032a772a6a672a37232707230))).map Grid.toRows)
private def box30328_21_gram528_run0 : Option (Grid 12) := box30328_21_gram528_run0Rows.map Grid.ofRows
private theorem box30328_21_gram528_run0_eq : (box30328_21_gram518_right.bind (run row30328Orientation.signs 7 0x723032a772a6a672a37232707230)) = box30328_21_gram528_run0 := by decide +kernel

private theorem box30328_21_gram528_run : box30328_21_gram518_right.bind (run row30328Orientation.signs 7 0x723032a772a6a672a37232707230) = box30328_21_gram528_run0 :=
  box30328_21_gram528_run0_eq

def box30328_21_gram528 : Tree 12 := .close 7 0x723032a772a6a672a37232707230
private theorem box30328_21_gram528_checked : box30328_21_gram528.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram518_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram528_run (by decide +kernel)

def box30328_21_gram518 : Tree 12 := .split 1 0xa052 0 7 (162126409134170) box30328_21_gram519 box30328_21_gram528
private theorem box30328_21_gram518_checked : box30328_21_gram518.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram506_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram518_run box30328_21_gram518_left_eq box30328_21_gram518_right_eq box30328_21_gram519_checked box30328_21_gram528_checked

def box30328_21_gram506 : Tree 12 := .split 1 0x65a7 0 5 (162126409134170) box30328_21_gram507 box30328_21_gram518
theorem box30328_21_gram506_checked : box30328_21_gram506.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram442_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram506_run box30328_21_gram506_left_eq box30328_21_gram506_right_eq box30328_21_gram507_checked box30328_21_gram518_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
