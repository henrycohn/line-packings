module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

/-! # Gram checks for row 12112 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_26_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram501_left.bind (run row12112Orientation.signs 5 0x51207263506365326032))).map Grid.toRows)
private def box12112_26_gram502_run0 : Option (Grid 12) := box12112_26_gram502_run0Rows.map Grid.ofRows
private theorem box12112_26_gram502_run0_eq : (box12112_26_gram501_left.bind (run row12112Orientation.signs 5 0x51207263506365326032)) = box12112_26_gram502_run0 := by decide +kernel

private theorem box12112_26_gram502_run : box12112_26_gram501_left.bind (run row12112Orientation.signs 5 0x51207263506365326032) = box12112_26_gram502_run0 :=
  box12112_26_gram502_run0_eq

private def box12112_26_gram502_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram502_run0 0 0 2 8 (-95592158019745) false).map Grid.toRows)
private def box12112_26_gram502_left : Option (Grid 12) := box12112_26_gram502_leftRows.map Grid.ofRows
private theorem box12112_26_gram502_left_eq : splitChild? row12112Orientation.signs box12112_26_gram502_run0 0 0 2 8 (-95592158019745) false = box12112_26_gram502_left := by decide +kernel

private def box12112_26_gram502_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram502_run0 0 0 2 8 (-95592158019745) true).map Grid.toRows)
private def box12112_26_gram502_right : Option (Grid 12) := box12112_26_gram502_rightRows.map Grid.ofRows
private theorem box12112_26_gram502_right_eq : splitChild? row12112Orientation.signs box12112_26_gram502_run0 0 0 2 8 (-95592158019745) true = box12112_26_gram502_right := by decide +kernel

private theorem box12112_26_gram503_run : box12112_26_gram502_left.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram502_left :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram502_left

private def box12112_26_gram503_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram502_left 0 0 2 3 (75319725583181) false).map Grid.toRows)
private def box12112_26_gram503_left : Option (Grid 12) := box12112_26_gram503_leftRows.map Grid.ofRows
private theorem box12112_26_gram503_left_eq : splitChild? row12112Orientation.signs box12112_26_gram502_left 0 0 2 3 (75319725583181) false = box12112_26_gram503_left := by decide +kernel

private def box12112_26_gram503_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram502_left 0 0 2 3 (75319725583181) true).map Grid.toRows)
private def box12112_26_gram503_right : Option (Grid 12) := box12112_26_gram503_rightRows.map Grid.ofRows
private theorem box12112_26_gram503_right_eq : splitChild? row12112Orientation.signs box12112_26_gram502_left 0 0 2 3 (75319725583181) true = box12112_26_gram503_right := by decide +kernel

private def box12112_26_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram503_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_26_gram504_run0 : Option (Grid 12) := box12112_26_gram504_run0Rows.map Grid.ofRows
private theorem box12112_26_gram504_run0_eq : (box12112_26_gram503_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_26_gram504_run0 := by decide +kernel

private theorem box12112_26_gram504_run : box12112_26_gram503_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_26_gram504_run0 :=
  box12112_26_gram504_run0_eq

private def box12112_26_gram504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram504_run0 0 0 3 6 (-15268202445207) false).map Grid.toRows)
private def box12112_26_gram504_left : Option (Grid 12) := box12112_26_gram504_leftRows.map Grid.ofRows
private theorem box12112_26_gram504_left_eq : splitChild? row12112Orientation.signs box12112_26_gram504_run0 0 0 3 6 (-15268202445207) false = box12112_26_gram504_left := by decide +kernel

private def box12112_26_gram504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram504_run0 0 0 3 6 (-15268202445207) true).map Grid.toRows)
private def box12112_26_gram504_right : Option (Grid 12) := box12112_26_gram504_rightRows.map Grid.ofRows
private theorem box12112_26_gram504_right_eq : splitChild? row12112Orientation.signs box12112_26_gram504_run0 0 0 3 6 (-15268202445207) true = box12112_26_gram504_right := by decide +kernel

private def box12112_26_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram504_left.bind (run row12112Orientation.signs 5 0x86737632728372636132))).map Grid.toRows)
private def box12112_26_gram505_run0 : Option (Grid 12) := box12112_26_gram505_run0Rows.map Grid.ofRows
private theorem box12112_26_gram505_run0_eq : (box12112_26_gram504_left.bind (run row12112Orientation.signs 5 0x86737632728372636132)) = box12112_26_gram505_run0 := by decide +kernel

private theorem box12112_26_gram505_run : box12112_26_gram504_left.bind (run row12112Orientation.signs 5 0x86737632728372636132) = box12112_26_gram505_run0 :=
  box12112_26_gram505_run0_eq

private def box12112_26_gram505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram505_run0 0 0 2 8 (-106910469005981) false).map Grid.toRows)
private def box12112_26_gram505_left : Option (Grid 12) := box12112_26_gram505_leftRows.map Grid.ofRows
private theorem box12112_26_gram505_left_eq : splitChild? row12112Orientation.signs box12112_26_gram505_run0 0 0 2 8 (-106910469005981) false = box12112_26_gram505_left := by decide +kernel

private def box12112_26_gram505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram505_run0 0 0 2 8 (-106910469005981) true).map Grid.toRows)
private def box12112_26_gram505_right : Option (Grid 12) := box12112_26_gram505_rightRows.map Grid.ofRows
private theorem box12112_26_gram505_right_eq : splitChild? row12112Orientation.signs box12112_26_gram505_run0 0 0 2 8 (-106910469005981) true = box12112_26_gram505_right := by decide +kernel

private def box12112_26_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram505_left.bind (run row12112Orientation.signs 12 0x95829172713292719286b1657283b5638163658253828632))).map Grid.toRows)
private def box12112_26_gram506_run0 : Option (Grid 12) := box12112_26_gram506_run0Rows.map Grid.ofRows
private theorem box12112_26_gram506_run0_eq : (box12112_26_gram505_left.bind (run row12112Orientation.signs 12 0x95829172713292719286b1657283b5638163658253828632)) = box12112_26_gram506_run0 := by decide +kernel

private theorem box12112_26_gram506_run : box12112_26_gram505_left.bind (run row12112Orientation.signs 12 0x95829172713292719286b1657283b5638163658253828632) = box12112_26_gram506_run0 :=
  box12112_26_gram506_run0_eq

private def box12112_26_gram506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram506_run0 0 0 2 3 (67380153336372) false).map Grid.toRows)
private def box12112_26_gram506_left : Option (Grid 12) := box12112_26_gram506_leftRows.map Grid.ofRows
private theorem box12112_26_gram506_left_eq : splitChild? row12112Orientation.signs box12112_26_gram506_run0 0 0 2 3 (67380153336372) false = box12112_26_gram506_left := by decide +kernel

private def box12112_26_gram506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram506_run0 0 0 2 3 (67380153336372) true).map Grid.toRows)
private def box12112_26_gram506_right : Option (Grid 12) := box12112_26_gram506_rightRows.map Grid.ofRows
private theorem box12112_26_gram506_right_eq : splitChild? row12112Orientation.signs box12112_26_gram506_run0 0 0 2 3 (67380153336372) true = box12112_26_gram506_right := by decide +kernel

private def box12112_26_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram506_left.bind (run row12112Orientation.signs 18 0x21b7b1a5a194b563b2639182b372653271325132b27676837283b2635382863281322130))).map Grid.toRows)
private def box12112_26_gram507_run0 : Option (Grid 12) := box12112_26_gram507_run0Rows.map Grid.ofRows
private theorem box12112_26_gram507_run0_eq : (box12112_26_gram506_left.bind (run row12112Orientation.signs 18 0x21b7b1a5a194b563b2639182b372653271325132b27676837283b2635382863281322130)) = box12112_26_gram507_run0 := by decide +kernel

private theorem box12112_26_gram507_run : box12112_26_gram506_left.bind (run row12112Orientation.signs 18 0x21b7b1a5a194b563b2639182b372653271325132b27676837283b2635382863281322130) = box12112_26_gram507_run0 :=
  box12112_26_gram507_run0_eq

def box12112_26_gram507 : Tree 12 := .close 18 0x21b7b1a5a194b563b2639182b372653271325132b27676837283b2635382863281322130
private theorem box12112_26_gram507_checked : box12112_26_gram507.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram506_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram507_run (by decide +kernel)

private def box12112_26_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram506_right.bind (run row12112Orientation.signs 20 0x84918461869061988196908690659183806395829362905286326532813261326032503292712130))).map Grid.toRows)
private def box12112_26_gram508_run0 : Option (Grid 12) := box12112_26_gram508_run0Rows.map Grid.ofRows
private theorem box12112_26_gram508_run0_eq : (box12112_26_gram506_right.bind (run row12112Orientation.signs 20 0x84918461869061988196908690659183806395829362905286326532813261326032503292712130)) = box12112_26_gram508_run0 := by decide +kernel

private theorem box12112_26_gram508_run : box12112_26_gram506_right.bind (run row12112Orientation.signs 20 0x84918461869061988196908690659183806395829362905286326532813261326032503292712130) = box12112_26_gram508_run0 :=
  box12112_26_gram508_run0_eq

def box12112_26_gram508 : Tree 12 := .close 20 0x84918461869061988196908690659183806395829362905286326532813261326032503292712130
private theorem box12112_26_gram508_checked : box12112_26_gram508.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram506_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram508_run (by decide +kernel)

def box12112_26_gram506 : Tree 12 := .split 12 0x95829172713292719286b1657283b5638163658253828632 2 3 (67380153336372) box12112_26_gram507 box12112_26_gram508
private theorem box12112_26_gram506_checked : box12112_26_gram506.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram505_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram506_run box12112_26_gram506_left_eq box12112_26_gram506_right_eq box12112_26_gram507_checked box12112_26_gram508_checked

private def box12112_26_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram505_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b376b16576837283b563658253828632))).map Grid.toRows)
private def box12112_26_gram509_run0 : Option (Grid 12) := box12112_26_gram509_run0Rows.map Grid.ofRows
private theorem box12112_26_gram509_run0_eq : (box12112_26_gram505_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b376b16576837283b563658253828632)) = box12112_26_gram509_run0 := by decide +kernel

private theorem box12112_26_gram509_run : box12112_26_gram505_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b376b16576837283b563658253828632) = box12112_26_gram509_run0 :=
  box12112_26_gram509_run0_eq

private def box12112_26_gram509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram509_run0 0 0 2 3 (67380153336372) false).map Grid.toRows)
private def box12112_26_gram509_left : Option (Grid 12) := box12112_26_gram509_leftRows.map Grid.ofRows
private theorem box12112_26_gram509_left_eq : splitChild? row12112Orientation.signs box12112_26_gram509_run0 0 0 2 3 (67380153336372) false = box12112_26_gram509_left := by decide +kernel

private def box12112_26_gram509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram509_run0 0 0 2 3 (67380153336372) true).map Grid.toRows)
private def box12112_26_gram509_right : Option (Grid 12) := box12112_26_gram509_rightRows.map Grid.ofRows
private theorem box12112_26_gram509_right_eq : splitChild? row12112Orientation.signs box12112_26_gram509_run0 0 0 2 3 (67380153336372) true = box12112_26_gram509_right := by decide +kernel

private def box12112_26_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram509_left.bind (run row12112Orientation.signs 12 0x619491846483845391824381846153828632813261322130))).map Grid.toRows)
private def box12112_26_gram510_run0 : Option (Grid 12) := box12112_26_gram510_run0Rows.map Grid.ofRows
private theorem box12112_26_gram510_run0_eq : (box12112_26_gram509_left.bind (run row12112Orientation.signs 12 0x619491846483845391824381846153828632813261322130)) = box12112_26_gram510_run0 := by decide +kernel

private theorem box12112_26_gram510_run : box12112_26_gram509_left.bind (run row12112Orientation.signs 12 0x619491846483845391824381846153828632813261322130) = box12112_26_gram510_run0 :=
  box12112_26_gram510_run0_eq

def box12112_26_gram510 : Tree 12 := .close 12 0x619491846483845391824381846153828632813261322130
private theorem box12112_26_gram510_checked : box12112_26_gram510.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram509_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram510_run (by decide +kernel)

private def box12112_26_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram509_right.bind (run row12112Orientation.signs 22 0xb1a5a194b563a9829182b372b17271329271a2519286a1947283b26391825182b37286328132713251322130))).map Grid.toRows)
private def box12112_26_gram511_run0 : Option (Grid 12) := box12112_26_gram511_run0Rows.map Grid.ofRows
private theorem box12112_26_gram511_run0_eq : (box12112_26_gram509_right.bind (run row12112Orientation.signs 22 0xb1a5a194b563a9829182b372b17271329271a2519286a1947283b26391825182b37286328132713251322130)) = box12112_26_gram511_run0 := by decide +kernel

private theorem box12112_26_gram511_run : box12112_26_gram509_right.bind (run row12112Orientation.signs 22 0xb1a5a194b563a9829182b372b17271329271a2519286a1947283b26391825182b37286328132713251322130) = box12112_26_gram511_run0 :=
  box12112_26_gram511_run0_eq

def box12112_26_gram511 : Tree 12 := .close 22 0xb1a5a194b563a9829182b372b17271329271a2519286a1947283b26391825182b37286328132713251322130
private theorem box12112_26_gram511_checked : box12112_26_gram511.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram509_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram511_run (by decide +kernel)

def box12112_26_gram509 : Tree 12 := .split 13 0xb263b372b263b372b263b376b16576837283b563658253828632 2 3 (67380153336372) box12112_26_gram510 box12112_26_gram511
private theorem box12112_26_gram509_checked : box12112_26_gram509.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram505_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram509_run box12112_26_gram509_left_eq box12112_26_gram509_right_eq box12112_26_gram510_checked box12112_26_gram511_checked

def box12112_26_gram505 : Tree 12 := .split 5 0x86737632728372636132 2 8 (-106910469005981) box12112_26_gram506 box12112_26_gram509
private theorem box12112_26_gram505_checked : box12112_26_gram505.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram504_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram505_run box12112_26_gram505_left_eq box12112_26_gram505_right_eq box12112_26_gram506_checked box12112_26_gram509_checked

private def box12112_26_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram504_right.bind (run row12112Orientation.signs 3 0x865265326132))).map Grid.toRows)
private def box12112_26_gram512_run0 : Option (Grid 12) := box12112_26_gram512_run0Rows.map Grid.ofRows
private theorem box12112_26_gram512_run0_eq : (box12112_26_gram504_right.bind (run row12112Orientation.signs 3 0x865265326132)) = box12112_26_gram512_run0 := by decide +kernel

private theorem box12112_26_gram512_run : box12112_26_gram504_right.bind (run row12112Orientation.signs 3 0x865265326132) = box12112_26_gram512_run0 :=
  box12112_26_gram512_run0_eq

private def box12112_26_gram512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram512_run0 0 0 2 8 (-106910469005981) false).map Grid.toRows)
private def box12112_26_gram512_left : Option (Grid 12) := box12112_26_gram512_leftRows.map Grid.ofRows
private theorem box12112_26_gram512_left_eq : splitChild? row12112Orientation.signs box12112_26_gram512_run0 0 0 2 8 (-106910469005981) false = box12112_26_gram512_left := by decide +kernel

private def box12112_26_gram512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram512_run0 0 0 2 8 (-106910469005981) true).map Grid.toRows)
private def box12112_26_gram512_right : Option (Grid 12) := box12112_26_gram512_rightRows.map Grid.ofRows
private theorem box12112_26_gram512_right_eq : splitChild? row12112Orientation.signs box12112_26_gram512_run0 0 0 2 8 (-106910469005981) true = box12112_26_gram512_right := by decide +kernel

private def box12112_26_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram512_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b376b1658173763271325132768372838632))).map Grid.toRows)
private def box12112_26_gram513_run0 : Option (Grid 12) := box12112_26_gram513_run0Rows.map Grid.ofRows
private theorem box12112_26_gram513_run0_eq : (box12112_26_gram512_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b376b1658173763271325132768372838632)) = box12112_26_gram513_run0 := by decide +kernel

private theorem box12112_26_gram513_run : box12112_26_gram512_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b376b1658173763271325132768372838632) = box12112_26_gram513_run0 :=
  box12112_26_gram513_run0_eq

private def box12112_26_gram513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram513_run0 0 0 2 3 (67380153336372) false).map Grid.toRows)
private def box12112_26_gram513_left : Option (Grid 12) := box12112_26_gram513_leftRows.map Grid.ofRows
private theorem box12112_26_gram513_left_eq : splitChild? row12112Orientation.signs box12112_26_gram513_run0 0 0 2 3 (67380153336372) false = box12112_26_gram513_left := by decide +kernel

private def box12112_26_gram513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram513_run0 0 0 2 3 (67380153336372) true).map Grid.toRows)
private def box12112_26_gram513_right : Option (Grid 12) := box12112_26_gram513_rightRows.map Grid.ofRows
private theorem box12112_26_gram513_right_eq : splitChild? row12112Orientation.signs box12112_26_gram513_run0 0 0 2 3 (67380153336372) true = box12112_26_gram513_right := by decide +kernel

private def box12112_26_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram513_left.bind (run row12112Orientation.signs 13 0xb1a5a194b5639182b372b1726532513292867283538286328132))).map Grid.toRows)
private def box12112_26_gram514_run0 : Option (Grid 12) := box12112_26_gram514_run0Rows.map Grid.ofRows
private theorem box12112_26_gram514_run0_eq : (box12112_26_gram513_left.bind (run row12112Orientation.signs 13 0xb1a5a194b5639182b372b1726532513292867283538286328132)) = box12112_26_gram514_run0 := by decide +kernel

private theorem box12112_26_gram514_run : box12112_26_gram513_left.bind (run row12112Orientation.signs 13 0xb1a5a194b5639182b372b1726532513292867283538286328132) = box12112_26_gram514_run0 :=
  box12112_26_gram514_run0_eq

def box12112_26_gram514 : Tree 12 := .close 13 0xb1a5a194b5639182b372b1726532513292867283538286328132
private theorem box12112_26_gram514_checked : box12112_26_gram514.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram513_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram514_run (by decide +kernel)

private def box12112_26_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram513_right.bind (run row12112Orientation.signs 26 0x21b7b1a5a194b563b263a9829182b372653271329271a2519286a19472839183b26353825182b372936286328132513292712130))).map Grid.toRows)
private def box12112_26_gram515_run0 : Option (Grid 12) := box12112_26_gram515_run0Rows.map Grid.ofRows
private theorem box12112_26_gram515_run0_eq : (box12112_26_gram513_right.bind (run row12112Orientation.signs 26 0x21b7b1a5a194b563b263a9829182b372653271329271a2519286a19472839183b26353825182b372936286328132513292712130)) = box12112_26_gram515_run0 := by decide +kernel

private theorem box12112_26_gram515_run : box12112_26_gram513_right.bind (run row12112Orientation.signs 26 0x21b7b1a5a194b563b263a9829182b372653271329271a2519286a19472839183b26353825182b372936286328132513292712130) = box12112_26_gram515_run0 :=
  box12112_26_gram515_run0_eq

def box12112_26_gram515 : Tree 12 := .close 26 0x21b7b1a5a194b563b263a9829182b372653271329271a2519286a19472839183b26353825182b372936286328132513292712130
private theorem box12112_26_gram515_checked : box12112_26_gram515.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram513_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram515_run (by decide +kernel)

def box12112_26_gram513 : Tree 12 := .split 18 0xb263b372b263b372b263b372b263b372b263b376b1658173763271325132768372838632 2 3 (67380153336372) box12112_26_gram514 box12112_26_gram515
private theorem box12112_26_gram513_checked : box12112_26_gram513.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram512_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram513_run box12112_26_gram513_left_eq box12112_26_gram513_right_eq box12112_26_gram514_checked box12112_26_gram515_checked

private def box12112_26_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram512_right.bind (run row12112Orientation.signs 25 0xa285b263b372b263b372a8b5b873b863b563b263b372b263b372b263b372b263b372b276b16576837283b563658253828632))).map Grid.toRows)
private def box12112_26_gram516_run0 : Option (Grid 12) := box12112_26_gram516_run0Rows.map Grid.ofRows
private theorem box12112_26_gram516_run0_eq : (box12112_26_gram512_right.bind (run row12112Orientation.signs 25 0xa285b263b372b263b372a8b5b873b863b563b263b372b263b372b263b372b263b372b276b16576837283b563658253828632)) = box12112_26_gram516_run0 := by decide +kernel

private theorem box12112_26_gram516_run : box12112_26_gram512_right.bind (run row12112Orientation.signs 25 0xa285b263b372b263b372a8b5b873b863b563b263b372b263b372b263b372b263b372b276b16576837283b563658253828632) = box12112_26_gram516_run0 :=
  box12112_26_gram516_run0_eq

private def box12112_26_gram516_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram516_run0 0 0 2 3 (67380153336372) false).map Grid.toRows)
private def box12112_26_gram516_left : Option (Grid 12) := box12112_26_gram516_leftRows.map Grid.ofRows
private theorem box12112_26_gram516_left_eq : splitChild? row12112Orientation.signs box12112_26_gram516_run0 0 0 2 3 (67380153336372) false = box12112_26_gram516_left := by decide +kernel

private def box12112_26_gram516_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram516_run0 0 0 2 3 (67380153336372) true).map Grid.toRows)
private def box12112_26_gram516_right : Option (Grid 12) := box12112_26_gram516_rightRows.map Grid.ofRows
private theorem box12112_26_gram516_right_eq : splitChild? row12112Orientation.signs box12112_26_gram516_run0 0 0 2 3 (67380153336372) true = box12112_26_gram516_right := by decide +kernel

private def box12112_26_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram516_left.bind (run row12112Orientation.signs 14 0x825151bab1a5a194b563538291825182a1526532b132813251322130))).map Grid.toRows)
private def box12112_26_gram517_run0 : Option (Grid 12) := box12112_26_gram517_run0Rows.map Grid.ofRows
private theorem box12112_26_gram517_run0_eq : (box12112_26_gram516_left.bind (run row12112Orientation.signs 14 0x825151bab1a5a194b563538291825182a1526532b132813251322130)) = box12112_26_gram517_run0 := by decide +kernel

private theorem box12112_26_gram517_run : box12112_26_gram516_left.bind (run row12112Orientation.signs 14 0x825151bab1a5a194b563538291825182a1526532b132813251322130) = box12112_26_gram517_run0 :=
  box12112_26_gram517_run0_eq

def box12112_26_gram517 : Tree 12 := .close 14 0x825151bab1a5a194b563538291825182a1526532b132813251322130
private theorem box12112_26_gram517_checked : box12112_26_gram517.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram516_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram517_run (by decide +kernel)

private def box12112_26_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram516_right.bind (run row12112Orientation.signs 26 0x865464838453653254b1438184615461532151bab1a5a194b5636582538291825182b372a15286326532b1328132613251322130))).map Grid.toRows)
private def box12112_26_gram518_run0 : Option (Grid 12) := box12112_26_gram518_run0Rows.map Grid.ofRows
private theorem box12112_26_gram518_run0_eq : (box12112_26_gram516_right.bind (run row12112Orientation.signs 26 0x865464838453653254b1438184615461532151bab1a5a194b5636582538291825182b372a15286326532b1328132613251322130)) = box12112_26_gram518_run0 := by decide +kernel

private theorem box12112_26_gram518_run : box12112_26_gram516_right.bind (run row12112Orientation.signs 26 0x865464838453653254b1438184615461532151bab1a5a194b5636582538291825182b372a15286326532b1328132613251322130) = box12112_26_gram518_run0 :=
  box12112_26_gram518_run0_eq

def box12112_26_gram518 : Tree 12 := .close 26 0x865464838453653254b1438184615461532151bab1a5a194b5636582538291825182b372a15286326532b1328132613251322130
private theorem box12112_26_gram518_checked : box12112_26_gram518.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram516_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram518_run (by decide +kernel)

def box12112_26_gram516 : Tree 12 := .split 25 0xa285b263b372b263b372a8b5b873b863b563b263b372b263b372b263b372b263b372b276b16576837283b563658253828632 2 3 (67380153336372) box12112_26_gram517 box12112_26_gram518
private theorem box12112_26_gram516_checked : box12112_26_gram516.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram512_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram516_run box12112_26_gram516_left_eq box12112_26_gram516_right_eq box12112_26_gram517_checked box12112_26_gram518_checked

def box12112_26_gram512 : Tree 12 := .split 3 0x865265326132 2 8 (-106910469005981) box12112_26_gram513 box12112_26_gram516
private theorem box12112_26_gram512_checked : box12112_26_gram512.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram504_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram512_run box12112_26_gram512_left_eq box12112_26_gram512_right_eq box12112_26_gram513_checked box12112_26_gram516_checked

def box12112_26_gram504 : Tree 12 := .split 1 0x2130 3 6 (-15268202445207) box12112_26_gram505 box12112_26_gram512
private theorem box12112_26_gram504_checked : box12112_26_gram504.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram503_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram504_run box12112_26_gram504_left_eq box12112_26_gram504_right_eq box12112_26_gram505_checked box12112_26_gram512_checked

private def box12112_26_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram503_right.bind (run row12112Orientation.signs 8 0x92719183936292717283863281322130))).map Grid.toRows)
private def box12112_26_gram519_run0 : Option (Grid 12) := box12112_26_gram519_run0Rows.map Grid.ofRows
private theorem box12112_26_gram519_run0_eq : (box12112_26_gram503_right.bind (run row12112Orientation.signs 8 0x92719183936292717283863281322130)) = box12112_26_gram519_run0 := by decide +kernel

private theorem box12112_26_gram519_run : box12112_26_gram503_right.bind (run row12112Orientation.signs 8 0x92719183936292717283863281322130) = box12112_26_gram519_run0 :=
  box12112_26_gram519_run0_eq

private def box12112_26_gram519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram519_run0 0 0 3 6 (-15268202445207) false).map Grid.toRows)
private def box12112_26_gram519_left : Option (Grid 12) := box12112_26_gram519_leftRows.map Grid.ofRows
private theorem box12112_26_gram519_left_eq : splitChild? row12112Orientation.signs box12112_26_gram519_run0 0 0 3 6 (-15268202445207) false = box12112_26_gram519_left := by decide +kernel

private def box12112_26_gram519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram519_run0 0 0 3 6 (-15268202445207) true).map Grid.toRows)
private def box12112_26_gram519_right : Option (Grid 12) := box12112_26_gram519_rightRows.map Grid.ofRows
private theorem box12112_26_gram519_right_eq : splitChild? row12112Orientation.signs box12112_26_gram519_run0 0 0 3 6 (-15268202445207) true = box12112_26_gram519_right := by decide +kernel

private def box12112_26_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram519_left.bind (run row12112Orientation.signs 2 0x86737263))).map Grid.toRows)
private def box12112_26_gram520_run0 : Option (Grid 12) := box12112_26_gram520_run0Rows.map Grid.ofRows
private theorem box12112_26_gram520_run0_eq : (box12112_26_gram519_left.bind (run row12112Orientation.signs 2 0x86737263)) = box12112_26_gram520_run0 := by decide +kernel

private theorem box12112_26_gram520_run : box12112_26_gram519_left.bind (run row12112Orientation.signs 2 0x86737263) = box12112_26_gram520_run0 :=
  box12112_26_gram520_run0_eq

private def box12112_26_gram520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram520_run0 0 0 2 8 (-106910469005981) false).map Grid.toRows)
private def box12112_26_gram520_left : Option (Grid 12) := box12112_26_gram520_leftRows.map Grid.ofRows
private theorem box12112_26_gram520_left_eq : splitChild? row12112Orientation.signs box12112_26_gram520_run0 0 0 2 8 (-106910469005981) false = box12112_26_gram520_left := by decide +kernel

private def box12112_26_gram520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram520_run0 0 0 2 8 (-106910469005981) true).map Grid.toRows)
private def box12112_26_gram520_right : Option (Grid 12) := box12112_26_gram520_rightRows.map Grid.ofRows
private theorem box12112_26_gram520_right_eq : splitChild? row12112Orientation.signs box12112_26_gram520_run0 0 0 2 8 (-106910469005981) true = box12112_26_gram520_right := by decide +kernel

private def box12112_26_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram520_left.bind (run row12112Orientation.signs 8 0x92868692863292718296928672838632))).map Grid.toRows)
private def box12112_26_gram521_run0 : Option (Grid 12) := box12112_26_gram521_run0Rows.map Grid.ofRows
private theorem box12112_26_gram521_run0_eq : (box12112_26_gram520_left.bind (run row12112Orientation.signs 8 0x92868692863292718296928672838632)) = box12112_26_gram521_run0 := by decide +kernel

private theorem box12112_26_gram521_run : box12112_26_gram520_left.bind (run row12112Orientation.signs 8 0x92868692863292718296928672838632) = box12112_26_gram521_run0 :=
  box12112_26_gram521_run0_eq

def box12112_26_gram521 : Tree 12 := .close 8 0x92868692863292718296928672838632
private theorem box12112_26_gram521_checked : box12112_26_gram521.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram520_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram521_run (by decide +kernel)

private def box12112_26_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram520_right.bind (run row12112Orientation.signs 3 0x817371327283))).map Grid.toRows)
private def box12112_26_gram522_run0 : Option (Grid 12) := box12112_26_gram522_run0Rows.map Grid.ofRows
private theorem box12112_26_gram522_run0_eq : (box12112_26_gram520_right.bind (run row12112Orientation.signs 3 0x817371327283)) = box12112_26_gram522_run0 := by decide +kernel

private theorem box12112_26_gram522_run : box12112_26_gram520_right.bind (run row12112Orientation.signs 3 0x817371327283) = box12112_26_gram522_run0 :=
  box12112_26_gram522_run0_eq

private def box12112_26_gram522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram522_run0 0 0 2 3 (83259297829990) false).map Grid.toRows)
private def box12112_26_gram522_left : Option (Grid 12) := box12112_26_gram522_leftRows.map Grid.ofRows
private theorem box12112_26_gram522_left_eq : splitChild? row12112Orientation.signs box12112_26_gram522_run0 0 0 2 3 (83259297829990) false = box12112_26_gram522_left := by decide +kernel

private def box12112_26_gram522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram522_run0 0 0 2 3 (83259297829990) true).map Grid.toRows)
private def box12112_26_gram522_right : Option (Grid 12) := box12112_26_gram522_rightRows.map Grid.ofRows
private theorem box12112_26_gram522_right_eq : splitChild? row12112Orientation.signs box12112_26_gram522_run0 0 0 2 3 (83259297829990) true = box12112_26_gram522_right := by decide +kernel

private def box12112_26_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram522_left.bind (run row12112Orientation.signs 16 0x2198819692869186869292716198928672839183718393628632813261322130))).map Grid.toRows)
private def box12112_26_gram523_run0 : Option (Grid 12) := box12112_26_gram523_run0Rows.map Grid.ofRows
private theorem box12112_26_gram523_run0_eq : (box12112_26_gram522_left.bind (run row12112Orientation.signs 16 0x2198819692869186869292716198928672839183718393628632813261322130)) = box12112_26_gram523_run0 := by decide +kernel

private theorem box12112_26_gram523_run : box12112_26_gram522_left.bind (run row12112Orientation.signs 16 0x2198819692869186869292716198928672839183718393628632813261322130) = box12112_26_gram523_run0 :=
  box12112_26_gram523_run0_eq

def box12112_26_gram523 : Tree 12 := .close 16 0x2198819692869186869292716198928672839183718393628632813261322130
private theorem box12112_26_gram523_checked : box12112_26_gram523.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram522_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram523_run (by decide +kernel)

private def box12112_26_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram522_right.bind (run row12112Orientation.signs 4 0x8296863292712130))).map Grid.toRows)
private def box12112_26_gram524_run0 : Option (Grid 12) := box12112_26_gram524_run0Rows.map Grid.ofRows
private theorem box12112_26_gram524_run0_eq : (box12112_26_gram522_right.bind (run row12112Orientation.signs 4 0x8296863292712130)) = box12112_26_gram524_run0 := by decide +kernel

private theorem box12112_26_gram524_run : box12112_26_gram522_right.bind (run row12112Orientation.signs 4 0x8296863292712130) = box12112_26_gram524_run0 :=
  box12112_26_gram524_run0_eq

def box12112_26_gram524 : Tree 12 := .close 4 0x8296863292712130
private theorem box12112_26_gram524_checked : box12112_26_gram524.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram522_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram524_run (by decide +kernel)

def box12112_26_gram522 : Tree 12 := .split 3 0x817371327283 2 3 (83259297829990) box12112_26_gram523 box12112_26_gram524
private theorem box12112_26_gram522_checked : box12112_26_gram522.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram520_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram522_run box12112_26_gram522_left_eq box12112_26_gram522_right_eq box12112_26_gram523_checked box12112_26_gram524_checked

def box12112_26_gram520 : Tree 12 := .split 2 0x86737263 2 8 (-106910469005981) box12112_26_gram521 box12112_26_gram522
private theorem box12112_26_gram520_checked : box12112_26_gram520.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram519_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram520_run box12112_26_gram520_left_eq box12112_26_gram520_right_eq box12112_26_gram521_checked box12112_26_gram522_checked

private def box12112_26_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram519_right.bind (run row12112Orientation.signs 6 0x706376838673936265326032))).map Grid.toRows)
private def box12112_26_gram525_run0 : Option (Grid 12) := box12112_26_gram525_run0Rows.map Grid.ofRows
private theorem box12112_26_gram525_run0_eq : (box12112_26_gram519_right.bind (run row12112Orientation.signs 6 0x706376838673936265326032)) = box12112_26_gram525_run0 := by decide +kernel

private theorem box12112_26_gram525_run : box12112_26_gram519_right.bind (run row12112Orientation.signs 6 0x706376838673936265326032) = box12112_26_gram525_run0 :=
  box12112_26_gram525_run0_eq

private def box12112_26_gram525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram525_run0 0 0 2 8 (-106910469005981) false).map Grid.toRows)
private def box12112_26_gram525_left : Option (Grid 12) := box12112_26_gram525_leftRows.map Grid.ofRows
private theorem box12112_26_gram525_left_eq : splitChild? row12112Orientation.signs box12112_26_gram525_run0 0 0 2 8 (-106910469005981) false = box12112_26_gram525_left := by decide +kernel

private def box12112_26_gram525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram525_run0 0 0 2 8 (-106910469005981) true).map Grid.toRows)
private def box12112_26_gram525_right : Option (Grid 12) := box12112_26_gram525_rightRows.map Grid.ofRows
private theorem box12112_26_gram525_right_eq : splitChild? row12112Orientation.signs box12112_26_gram525_run0 0 0 2 8 (-106910469005981) true = box12112_26_gram525_right := by decide +kernel

private def box12112_26_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram525_left.bind (run row12112Orientation.signs 31 0x6320609880969086906580638692958265825082863292719071869082969286918390737063869293829362927190719031928676837283918386328132))).map Grid.toRows)
private def box12112_26_gram526_run0 : Option (Grid 12) := box12112_26_gram526_run0Rows.map Grid.ofRows
private theorem box12112_26_gram526_run0_eq : (box12112_26_gram525_left.bind (run row12112Orientation.signs 31 0x6320609880969086906580638692958265825082863292719071869082969286918390737063869293829362927190719031928676837283918386328132)) = box12112_26_gram526_run0 := by decide +kernel

private theorem box12112_26_gram526_run : box12112_26_gram525_left.bind (run row12112Orientation.signs 31 0x6320609880969086906580638692958265825082863292719071869082969286918390737063869293829362927190719031928676837283918386328132) = box12112_26_gram526_run0 :=
  box12112_26_gram526_run0_eq

def box12112_26_gram526 : Tree 12 := .close 31 0x6320609880969086906580638692958265825082863292719071869082969286918390737063869293829362927190719031928676837283918386328132
private theorem box12112_26_gram526_checked : box12112_26_gram526.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram525_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram526_run (by decide +kernel)

private theorem box12112_26_gram527_run : box12112_26_gram525_right.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram525_right :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram525_right

private def box12112_26_gram527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram525_right 0 0 2 3 (83259297829990) false).map Grid.toRows)
private def box12112_26_gram527_left : Option (Grid 12) := box12112_26_gram527_leftRows.map Grid.ofRows
private theorem box12112_26_gram527_left_eq : splitChild? row12112Orientation.signs box12112_26_gram525_right 0 0 2 3 (83259297829990) false = box12112_26_gram527_left := by decide +kernel

private def box12112_26_gram527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram525_right 0 0 2 3 (83259297829990) true).map Grid.toRows)
private def box12112_26_gram527_right : Option (Grid 12) := box12112_26_gram527_rightRows.map Grid.ofRows
private theorem box12112_26_gram527_right_eq : splitChild? row12112Orientation.signs box12112_26_gram525_right 0 0 2 3 (83259297829990) true = box12112_26_gram527_right := by decide +kernel

private def box12112_26_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram527_left.bind (run row12112Orientation.signs 25 0x8491846186909086918290829052927190719286863281327132703250327283906286528152653261325132803260322130))).map Grid.toRows)
private def box12112_26_gram528_run0 : Option (Grid 12) := box12112_26_gram528_run0Rows.map Grid.ofRows
private theorem box12112_26_gram528_run0_eq : (box12112_26_gram527_left.bind (run row12112Orientation.signs 25 0x8491846186909086918290829052927190719286863281327132703250327283906286528152653261325132803260322130)) = box12112_26_gram528_run0 := by decide +kernel

private theorem box12112_26_gram528_run : box12112_26_gram527_left.bind (run row12112Orientation.signs 25 0x8491846186909086918290829052927190719286863281327132703250327283906286528152653261325132803260322130) = box12112_26_gram528_run0 :=
  box12112_26_gram528_run0_eq

def box12112_26_gram528 : Tree 12 := .close 25 0x8491846186909086918290829052927190719286863281327132703250327283906286528152653261325132803260322130
private theorem box12112_26_gram528_checked : box12112_26_gram528.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram527_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram528_run (by decide +kernel)

private def box12112_26_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram527_right.bind (run row12112Orientation.signs 19 0x9286928586929562863265329271829692868673763271329271728391837263863281322130))).map Grid.toRows)
private def box12112_26_gram529_run0 : Option (Grid 12) := box12112_26_gram529_run0Rows.map Grid.ofRows
private theorem box12112_26_gram529_run0_eq : (box12112_26_gram527_right.bind (run row12112Orientation.signs 19 0x9286928586929562863265329271829692868673763271329271728391837263863281322130)) = box12112_26_gram529_run0 := by decide +kernel

private theorem box12112_26_gram529_run : box12112_26_gram527_right.bind (run row12112Orientation.signs 19 0x9286928586929562863265329271829692868673763271329271728391837263863281322130) = box12112_26_gram529_run0 :=
  box12112_26_gram529_run0_eq

def box12112_26_gram529 : Tree 12 := .close 19 0x9286928586929562863265329271829692868673763271329271728391837263863281322130
private theorem box12112_26_gram529_checked : box12112_26_gram529.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram527_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram529_run (by decide +kernel)

def box12112_26_gram527 : Tree 12 := .split 0 0x0 2 3 (83259297829990) box12112_26_gram528 box12112_26_gram529
private theorem box12112_26_gram527_checked : box12112_26_gram527.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram525_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram527_run box12112_26_gram527_left_eq box12112_26_gram527_right_eq box12112_26_gram528_checked box12112_26_gram529_checked

def box12112_26_gram525 : Tree 12 := .split 6 0x706376838673936265326032 2 8 (-106910469005981) box12112_26_gram526 box12112_26_gram527
private theorem box12112_26_gram525_checked : box12112_26_gram525.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram519_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram525_run box12112_26_gram525_left_eq box12112_26_gram525_right_eq box12112_26_gram526_checked box12112_26_gram527_checked

def box12112_26_gram519 : Tree 12 := .split 8 0x92719183936292717283863281322130 3 6 (-15268202445207) box12112_26_gram520 box12112_26_gram525
private theorem box12112_26_gram519_checked : box12112_26_gram519.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram503_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram519_run box12112_26_gram519_left_eq box12112_26_gram519_right_eq box12112_26_gram520_checked box12112_26_gram525_checked

def box12112_26_gram503 : Tree 12 := .split 0 0x0 2 3 (75319725583181) box12112_26_gram504 box12112_26_gram519
private theorem box12112_26_gram503_checked : box12112_26_gram503.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram502_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram503_run box12112_26_gram503_left_eq box12112_26_gram503_right_eq box12112_26_gram504_checked box12112_26_gram519_checked

private theorem box12112_26_gram530_run : box12112_26_gram502_right.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram502_right :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram502_right

private def box12112_26_gram530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram502_right 0 0 2 3 (75319725583181) false).map Grid.toRows)
private def box12112_26_gram530_left : Option (Grid 12) := box12112_26_gram530_leftRows.map Grid.ofRows
private theorem box12112_26_gram530_left_eq : splitChild? row12112Orientation.signs box12112_26_gram502_right 0 0 2 3 (75319725583181) false = box12112_26_gram530_left := by decide +kernel

private def box12112_26_gram530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram502_right 0 0 2 3 (75319725583181) true).map Grid.toRows)
private def box12112_26_gram530_right : Option (Grid 12) := box12112_26_gram530_rightRows.map Grid.ofRows
private theorem box12112_26_gram530_right_eq : splitChild? row12112Orientation.signs box12112_26_gram502_right 0 0 2 3 (75319725583181) true = box12112_26_gram530_right := by decide +kernel

private def box12112_26_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram530_left.bind (run row12112Orientation.signs 32 0xb387b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b832b263b372b263b372b263b372b276b165768386324210728386526532813251322130))).map Grid.toRows)
private def box12112_26_gram531_run0 : Option (Grid 12) := box12112_26_gram531_run0Rows.map Grid.ofRows
private theorem box12112_26_gram531_run0_eq : (box12112_26_gram530_left.bind (run row12112Orientation.signs 32 0xb387b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b832b263b372b263b372b263b372b276b165768386324210728386526532813251322130)) = box12112_26_gram531_run0 := by decide +kernel

private def box12112_26_gram531_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram531_run0.bind (run row12112Orientation.signs 3 0xb387b873b832))).map Grid.toRows)
private def box12112_26_gram531_run32 : Option (Grid 12) := box12112_26_gram531_run32Rows.map Grid.ofRows
private theorem box12112_26_gram531_run32_eq : (box12112_26_gram531_run0.bind (run row12112Orientation.signs 3 0xb387b873b832)) = box12112_26_gram531_run32 := by decide +kernel

private theorem box12112_26_gram531_run : box12112_26_gram530_left.bind (run row12112Orientation.signs 35 0xb387b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b832b263b372b263b372b263b372b276b165768386324210728386526532813251322130) = box12112_26_gram531_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb387b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b832b263b372b263b372b263b372b276b165768386324210728386526532813251322130 box12112_26_gram531_run0_eq (box12112_26_gram531_run32_eq)

private def box12112_26_gram531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram531_run32 0 0 3 6 (-15268202445207) false).map Grid.toRows)
private def box12112_26_gram531_left : Option (Grid 12) := box12112_26_gram531_leftRows.map Grid.ofRows
private theorem box12112_26_gram531_left_eq : splitChild? row12112Orientation.signs box12112_26_gram531_run32 0 0 3 6 (-15268202445207) false = box12112_26_gram531_left := by decide +kernel

private def box12112_26_gram531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram531_run32 0 0 3 6 (-15268202445207) true).map Grid.toRows)
private def box12112_26_gram531_right : Option (Grid 12) := box12112_26_gram531_rightRows.map Grid.ofRows
private theorem box12112_26_gram531_right_eq : splitChild? row12112Orientation.signs box12112_26_gram531_run32 0 0 3 6 (-15268202445207) true = box12112_26_gram531_right := by decide +kernel

private def box12112_26_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram531_left.bind (run row12112Orientation.signs 32 0xb387928676b3b8738673b38776b3b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263a052b387b873b8635082b387b873b863b06380636032))).map Grid.toRows)
private def box12112_26_gram532_run0 : Option (Grid 12) := box12112_26_gram532_run0Rows.map Grid.ofRows
private theorem box12112_26_gram532_run0_eq : (box12112_26_gram531_left.bind (run row12112Orientation.signs 32 0xb387928676b3b8738673b38776b3b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263a052b387b873b8635082b387b873b863b06380636032)) = box12112_26_gram532_run0 := by decide +kernel

private def box12112_26_gram532_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram532_run0.bind (run row12112Orientation.signs 19 0xb387928676b3b8738673b38776b3b873b832b387b873b263b832b387b873b263b832b387b873))).map Grid.toRows)
private def box12112_26_gram532_run32 : Option (Grid 12) := box12112_26_gram532_run32Rows.map Grid.ofRows
private theorem box12112_26_gram532_run32_eq : (box12112_26_gram532_run0.bind (run row12112Orientation.signs 19 0xb387928676b3b8738673b38776b3b873b832b387b873b263b832b387b873b263b832b387b873)) = box12112_26_gram532_run32 := by decide +kernel

private theorem box12112_26_gram532_run : box12112_26_gram531_left.bind (run row12112Orientation.signs 51 0xb387928676b3b8738673b38776b3b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263a052b387b873b8635082b387b873b863b06380636032) = box12112_26_gram532_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0xb387928676b3b8738673b38776b3b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263a052b387b873b8635082b387b873b863b06380636032 box12112_26_gram532_run0_eq (box12112_26_gram532_run32_eq)

private def box12112_26_gram532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram532_run32 0 0 2 8 (-84273847033509) false).map Grid.toRows)
private def box12112_26_gram532_left : Option (Grid 12) := box12112_26_gram532_leftRows.map Grid.ofRows
private theorem box12112_26_gram532_left_eq : splitChild? row12112Orientation.signs box12112_26_gram532_run32 0 0 2 8 (-84273847033509) false = box12112_26_gram532_left := by decide +kernel

private def box12112_26_gram532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram532_run32 0 0 2 8 (-84273847033509) true).map Grid.toRows)
private def box12112_26_gram532_right : Option (Grid 12) := box12112_26_gram532_rightRows.map Grid.ofRows
private theorem box12112_26_gram532_right_eq : splitChild? row12112Orientation.signs box12112_26_gram532_run32 0 0 2 8 (-84273847033509) true = box12112_26_gram532_right := by decide +kernel

private def box12112_26_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram532_left.bind (run row12112Orientation.signs 32 0xb1a5a1949182815251ba9286b1a5a1948673b563a1829182b132a251a150a2b8a0b8b3879286a8b5a19476b3b8738673b563b263806365825382918251825082b83265328132b032))).map Grid.toRows)
private def box12112_26_gram533_run0 : Option (Grid 12) := box12112_26_gram533_run0Rows.map Grid.ofRows
private theorem box12112_26_gram533_run0_eq : (box12112_26_gram532_left.bind (run row12112Orientation.signs 32 0xb1a5a1949182815251ba9286b1a5a1948673b563a1829182b132a251a150a2b8a0b8b3879286a8b5a19476b3b8738673b563b263806365825382918251825082b83265328132b032)) = box12112_26_gram533_run0 := by decide +kernel

private def box12112_26_gram533_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram533_run0.bind (run row12112Orientation.signs 4 0xb1a5a19491828152))).map Grid.toRows)
private def box12112_26_gram533_run32 : Option (Grid 12) := box12112_26_gram533_run32Rows.map Grid.ofRows
private theorem box12112_26_gram533_run32_eq : (box12112_26_gram533_run0.bind (run row12112Orientation.signs 4 0xb1a5a19491828152)) = box12112_26_gram533_run32 := by decide +kernel

private theorem box12112_26_gram533_run : box12112_26_gram532_left.bind (run row12112Orientation.signs 36 0xb1a5a1949182815251ba9286b1a5a1948673b563a1829182b132a251a150a2b8a0b8b3879286a8b5a19476b3b8738673b563b263806365825382918251825082b83265328132b032) = box12112_26_gram533_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb1a5a1949182815251ba9286b1a5a1948673b563a1829182b132a251a150a2b8a0b8b3879286a8b5a19476b3b8738673b563b263806365825382918251825082b83265328132b032 box12112_26_gram533_run0_eq (box12112_26_gram533_run32_eq)

def box12112_26_gram533 : Tree 12 := .close 36 0xb1a5a1949182815251ba9286b1a5a1948673b563a1829182b132a251a150a2b8a0b8b3879286a8b5a19476b3b8738673b563b263806365825382918251825082b83265328132b032
private theorem box12112_26_gram533_checked : box12112_26_gram533.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram532_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram533_run (by decide +kernel)

private def box12112_26_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram532_right.bind (run row12112Orientation.signs 16 0x6194918464535482918261824251842154969586538642856582518286328132))).map Grid.toRows)
private def box12112_26_gram534_run0 : Option (Grid 12) := box12112_26_gram534_run0Rows.map Grid.ofRows
private theorem box12112_26_gram534_run0_eq : (box12112_26_gram532_right.bind (run row12112Orientation.signs 16 0x6194918464535482918261824251842154969586538642856582518286328132)) = box12112_26_gram534_run0 := by decide +kernel

private theorem box12112_26_gram534_run : box12112_26_gram532_right.bind (run row12112Orientation.signs 16 0x6194918464535482918261824251842154969586538642856582518286328132) = box12112_26_gram534_run0 :=
  box12112_26_gram534_run0_eq

def box12112_26_gram534 : Tree 12 := .close 16 0x6194918464535482918261824251842154969586538642856582518286328132
private theorem box12112_26_gram534_checked : box12112_26_gram534.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram532_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram534_run (by decide +kernel)

def box12112_26_gram532 : Tree 12 := .split 51 0xb387928676b3b8738673b38776b3b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263a052b387b873b8635082b387b873b863b06380636032 2 8 (-84273847033509) box12112_26_gram533 box12112_26_gram534
private theorem box12112_26_gram532_checked : box12112_26_gram532.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram531_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram532_run box12112_26_gram532_left_eq box12112_26_gram532_right_eq box12112_26_gram533_checked box12112_26_gram534_checked

private def box12112_26_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram531_right.bind (run row12112Orientation.signs 8 0x43214398428593628461928686326132))).map Grid.toRows)
private def box12112_26_gram535_run0 : Option (Grid 12) := box12112_26_gram535_run0Rows.map Grid.ofRows
private theorem box12112_26_gram535_run0_eq : (box12112_26_gram531_right.bind (run row12112Orientation.signs 8 0x43214398428593628461928686326132)) = box12112_26_gram535_run0 := by decide +kernel

private theorem box12112_26_gram535_run : box12112_26_gram531_right.bind (run row12112Orientation.signs 8 0x43214398428593628461928686326132) = box12112_26_gram535_run0 :=
  box12112_26_gram535_run0_eq

def box12112_26_gram535 : Tree 12 := .close 8 0x43214398428593628461928686326132
private theorem box12112_26_gram535_checked : box12112_26_gram535.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram531_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram535_run (by decide +kernel)

def box12112_26_gram531 : Tree 12 := .split 35 0xb387b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b832b263b372b263b372b263b372b276b165768386324210728386526532813251322130 3 6 (-15268202445207) box12112_26_gram532 box12112_26_gram535
private theorem box12112_26_gram531_checked : box12112_26_gram531.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram530_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram531_run box12112_26_gram531_left_eq box12112_26_gram531_right_eq box12112_26_gram532_checked box12112_26_gram535_checked

private def box12112_26_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram530_right.bind (run row12112Orientation.signs 5 0x42107283726386522130))).map Grid.toRows)
private def box12112_26_gram536_run0 : Option (Grid 12) := box12112_26_gram536_run0Rows.map Grid.ofRows
private theorem box12112_26_gram536_run0_eq : (box12112_26_gram530_right.bind (run row12112Orientation.signs 5 0x42107283726386522130)) = box12112_26_gram536_run0 := by decide +kernel

private theorem box12112_26_gram536_run : box12112_26_gram530_right.bind (run row12112Orientation.signs 5 0x42107283726386522130) = box12112_26_gram536_run0 :=
  box12112_26_gram536_run0_eq

private def box12112_26_gram536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram536_run0 0 0 3 6 (-15268202445207) false).map Grid.toRows)
private def box12112_26_gram536_left : Option (Grid 12) := box12112_26_gram536_leftRows.map Grid.ofRows
private theorem box12112_26_gram536_left_eq : splitChild? row12112Orientation.signs box12112_26_gram536_run0 0 0 3 6 (-15268202445207) false = box12112_26_gram536_left := by decide +kernel

private def box12112_26_gram536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram536_run0 0 0 3 6 (-15268202445207) true).map Grid.toRows)
private def box12112_26_gram536_right : Option (Grid 12) := box12112_26_gram536_rightRows.map Grid.ofRows
private theorem box12112_26_gram536_right_eq : splitChild? row12112Orientation.signs box12112_26_gram536_run0 0 0 3 6 (-15268202445207) true = box12112_26_gram536_right := by decide +kernel

private theorem box12112_26_gram537_run : box12112_26_gram536_left.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram536_left :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram536_left

private def box12112_26_gram537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram536_left 0 0 2 8 (-84273847033509) false).map Grid.toRows)
private def box12112_26_gram537_left : Option (Grid 12) := box12112_26_gram537_leftRows.map Grid.ofRows
private theorem box12112_26_gram537_left_eq : splitChild? row12112Orientation.signs box12112_26_gram536_left 0 0 2 8 (-84273847033509) false = box12112_26_gram537_left := by decide +kernel

private def box12112_26_gram537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram536_left 0 0 2 8 (-84273847033509) true).map Grid.toRows)
private def box12112_26_gram537_right : Option (Grid 12) := box12112_26_gram537_rightRows.map Grid.ofRows
private theorem box12112_26_gram537_right_eq : splitChild? row12112Orientation.signs box12112_26_gram536_left 0 0 2 8 (-84273847033509) true = box12112_26_gram537_right := by decide +kernel

private theorem box12112_26_gram538_run : box12112_26_gram537_left.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram537_left :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram537_left

private def box12112_26_gram538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram537_left 0 0 2 3 (83259297829990) false).map Grid.toRows)
private def box12112_26_gram538_left : Option (Grid 12) := box12112_26_gram538_leftRows.map Grid.ofRows
private theorem box12112_26_gram538_left_eq : splitChild? row12112Orientation.signs box12112_26_gram537_left 0 0 2 3 (83259297829990) false = box12112_26_gram538_left := by decide +kernel

private def box12112_26_gram538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram537_left 0 0 2 3 (83259297829990) true).map Grid.toRows)
private def box12112_26_gram538_right : Option (Grid 12) := box12112_26_gram538_rightRows.map Grid.ofRows
private theorem box12112_26_gram538_right_eq : splitChild? row12112Orientation.signs box12112_26_gram537_left 0 0 2 3 (83259297829990) true = box12112_26_gram538_right := by decide +kernel

private def box12112_26_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram538_left.bind (run row12112Orientation.signs 7 0x9184918284619286863281326132))).map Grid.toRows)
private def box12112_26_gram539_run0 : Option (Grid 12) := box12112_26_gram539_run0Rows.map Grid.ofRows
private theorem box12112_26_gram539_run0_eq : (box12112_26_gram538_left.bind (run row12112Orientation.signs 7 0x9184918284619286863281326132)) = box12112_26_gram539_run0 := by decide +kernel

private theorem box12112_26_gram539_run : box12112_26_gram538_left.bind (run row12112Orientation.signs 7 0x9184918284619286863281326132) = box12112_26_gram539_run0 :=
  box12112_26_gram539_run0_eq

def box12112_26_gram539 : Tree 12 := .close 7 0x9184918284619286863281326132
private theorem box12112_26_gram539_checked : box12112_26_gram539.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram538_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram539_run (by decide +kernel)

private def box12112_26_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram538_right.bind (run row12112Orientation.signs 15 0x619881969186816386929271619892867283718391828632813261322130))).map Grid.toRows)
private def box12112_26_gram540_run0 : Option (Grid 12) := box12112_26_gram540_run0Rows.map Grid.ofRows
private theorem box12112_26_gram540_run0_eq : (box12112_26_gram538_right.bind (run row12112Orientation.signs 15 0x619881969186816386929271619892867283718391828632813261322130)) = box12112_26_gram540_run0 := by decide +kernel

private theorem box12112_26_gram540_run : box12112_26_gram538_right.bind (run row12112Orientation.signs 15 0x619881969186816386929271619892867283718391828632813261322130) = box12112_26_gram540_run0 :=
  box12112_26_gram540_run0_eq

def box12112_26_gram540 : Tree 12 := .close 15 0x619881969186816386929271619892867283718391828632813261322130
private theorem box12112_26_gram540_checked : box12112_26_gram540.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram538_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram540_run (by decide +kernel)

def box12112_26_gram538 : Tree 12 := .split 0 0x0 2 3 (83259297829990) box12112_26_gram539 box12112_26_gram540
private theorem box12112_26_gram538_checked : box12112_26_gram538.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram537_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram538_run box12112_26_gram538_left_eq box12112_26_gram538_right_eq box12112_26_gram539_checked box12112_26_gram540_checked

private def box12112_26_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram537_right.bind (run row12112Orientation.signs 5 0x81948421428591828132))).map Grid.toRows)
private def box12112_26_gram541_run0 : Option (Grid 12) := box12112_26_gram541_run0Rows.map Grid.ofRows
private theorem box12112_26_gram541_run0_eq : (box12112_26_gram537_right.bind (run row12112Orientation.signs 5 0x81948421428591828132)) = box12112_26_gram541_run0 := by decide +kernel

private theorem box12112_26_gram541_run : box12112_26_gram537_right.bind (run row12112Orientation.signs 5 0x81948421428591828132) = box12112_26_gram541_run0 :=
  box12112_26_gram541_run0_eq

def box12112_26_gram541 : Tree 12 := .close 5 0x81948421428591828132
private theorem box12112_26_gram541_checked : box12112_26_gram541.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram537_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram541_run (by decide +kernel)

def box12112_26_gram537 : Tree 12 := .split 0 0x0 2 8 (-84273847033509) box12112_26_gram538 box12112_26_gram541
private theorem box12112_26_gram537_checked : box12112_26_gram537.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram536_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram537_run box12112_26_gram537_left_eq box12112_26_gram537_right_eq box12112_26_gram538_checked box12112_26_gram541_checked

private def box12112_26_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram536_right.bind (run row12112Orientation.signs 8 0xb376b16576838673b563763265326132))).map Grid.toRows)
private def box12112_26_gram542_run0 : Option (Grid 12) := box12112_26_gram542_run0Rows.map Grid.ofRows
private theorem box12112_26_gram542_run0_eq : (box12112_26_gram536_right.bind (run row12112Orientation.signs 8 0xb376b16576838673b563763265326132)) = box12112_26_gram542_run0 := by decide +kernel

private theorem box12112_26_gram542_run : box12112_26_gram536_right.bind (run row12112Orientation.signs 8 0xb376b16576838673b563763265326132) = box12112_26_gram542_run0 :=
  box12112_26_gram542_run0_eq

private def box12112_26_gram542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram542_run0 0 0 2 8 (-84273847033509) false).map Grid.toRows)
private def box12112_26_gram542_left : Option (Grid 12) := box12112_26_gram542_leftRows.map Grid.ofRows
private theorem box12112_26_gram542_left_eq : splitChild? row12112Orientation.signs box12112_26_gram542_run0 0 0 2 8 (-84273847033509) false = box12112_26_gram542_left := by decide +kernel

private def box12112_26_gram542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram542_run0 0 0 2 8 (-84273847033509) true).map Grid.toRows)
private def box12112_26_gram542_right : Option (Grid 12) := box12112_26_gram542_rightRows.map Grid.ofRows
private theorem box12112_26_gram542_right_eq : splitChild? row12112Orientation.signs box12112_26_gram542_run0 0 0 2 8 (-84273847033509) true = box12112_26_gram542_right := by decide +kernel

private def box12112_26_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram542_left.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b37292867283b2638632))).map Grid.toRows)
private def box12112_26_gram543_run0 : Option (Grid 12) := box12112_26_gram543_run0Rows.map Grid.ofRows
private theorem box12112_26_gram543_run0_eq : (box12112_26_gram542_left.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b37292867283b2638632)) = box12112_26_gram543_run0 := by decide +kernel

private theorem box12112_26_gram543_run : box12112_26_gram542_left.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b37292867283b2638632) = box12112_26_gram543_run0 :=
  box12112_26_gram543_run0_eq

private def box12112_26_gram543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram543_run0 0 0 2 3 (83259297829990) false).map Grid.toRows)
private def box12112_26_gram543_left : Option (Grid 12) := box12112_26_gram543_leftRows.map Grid.ofRows
private theorem box12112_26_gram543_left_eq : splitChild? row12112Orientation.signs box12112_26_gram543_run0 0 0 2 3 (83259297829990) false = box12112_26_gram543_left := by decide +kernel

private def box12112_26_gram543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram543_run0 0 0 2 3 (83259297829990) true).map Grid.toRows)
private def box12112_26_gram543_right : Option (Grid 12) := box12112_26_gram543_rightRows.map Grid.ofRows
private theorem box12112_26_gram543_right_eq : splitChild? row12112Orientation.signs box12112_26_gram543_run0 0 0 2 3 (83259297829990) true = box12112_26_gram543_right := by decide +kernel

private def box12112_26_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram543_left.bind (run row12112Orientation.signs 11 0x61949184648384534381846153829182863281326132))).map Grid.toRows)
private def box12112_26_gram544_run0 : Option (Grid 12) := box12112_26_gram544_run0Rows.map Grid.ofRows
private theorem box12112_26_gram544_run0_eq : (box12112_26_gram543_left.bind (run row12112Orientation.signs 11 0x61949184648384534381846153829182863281326132)) = box12112_26_gram544_run0 := by decide +kernel

private theorem box12112_26_gram544_run : box12112_26_gram543_left.bind (run row12112Orientation.signs 11 0x61949184648384534381846153829182863281326132) = box12112_26_gram544_run0 :=
  box12112_26_gram544_run0_eq

def box12112_26_gram544 : Tree 12 := .close 11 0x61949184648384534381846153829182863281326132
private theorem box12112_26_gram544_checked : box12112_26_gram544.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram543_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram544_run (by decide +kernel)

private def box12112_26_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram543_right.bind (run row12112Orientation.signs 24 0x21b7b1a5a194b563b263a9829182b37265329271a2519286a19472837183b263538291825182b3728632813251322130))).map Grid.toRows)
private def box12112_26_gram545_run0 : Option (Grid 12) := box12112_26_gram545_run0Rows.map Grid.ofRows
private theorem box12112_26_gram545_run0_eq : (box12112_26_gram543_right.bind (run row12112Orientation.signs 24 0x21b7b1a5a194b563b263a9829182b37265329271a2519286a19472837183b263538291825182b3728632813251322130)) = box12112_26_gram545_run0 := by decide +kernel

private theorem box12112_26_gram545_run : box12112_26_gram543_right.bind (run row12112Orientation.signs 24 0x21b7b1a5a194b563b263a9829182b37265329271a2519286a19472837183b263538291825182b3728632813251322130) = box12112_26_gram545_run0 :=
  box12112_26_gram545_run0_eq

def box12112_26_gram545 : Tree 12 := .close 24 0x21b7b1a5a194b563b263a9829182b37265329271a2519286a19472837183b263538291825182b3728632813251322130
private theorem box12112_26_gram545_checked : box12112_26_gram545.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram543_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram545_run (by decide +kernel)

def box12112_26_gram543 : Tree 12 := .split 12 0xb263b372b263b372b263b372b263b37292867283b2638632 2 3 (83259297829990) box12112_26_gram544 box12112_26_gram545
private theorem box12112_26_gram543_checked : box12112_26_gram543.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram542_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram543_run box12112_26_gram543_left_eq box12112_26_gram543_right_eq box12112_26_gram544_checked box12112_26_gram545_checked

private def box12112_26_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram542_right.bind (run row12112Orientation.signs 5 0x81948421428591828132))).map Grid.toRows)
private def box12112_26_gram546_run0 : Option (Grid 12) := box12112_26_gram546_run0Rows.map Grid.ofRows
private theorem box12112_26_gram546_run0_eq : (box12112_26_gram542_right.bind (run row12112Orientation.signs 5 0x81948421428591828132)) = box12112_26_gram546_run0 := by decide +kernel

private theorem box12112_26_gram546_run : box12112_26_gram542_right.bind (run row12112Orientation.signs 5 0x81948421428591828132) = box12112_26_gram546_run0 :=
  box12112_26_gram546_run0_eq

def box12112_26_gram546 : Tree 12 := .close 5 0x81948421428591828132
private theorem box12112_26_gram546_checked : box12112_26_gram546.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram542_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram546_run (by decide +kernel)

def box12112_26_gram542 : Tree 12 := .split 8 0xb376b16576838673b563763265326132 2 8 (-84273847033509) box12112_26_gram543 box12112_26_gram546
private theorem box12112_26_gram542_checked : box12112_26_gram542.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram536_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram542_run box12112_26_gram542_left_eq box12112_26_gram542_right_eq box12112_26_gram543_checked box12112_26_gram546_checked

def box12112_26_gram536 : Tree 12 := .split 5 0x42107283726386522130 3 6 (-15268202445207) box12112_26_gram537 box12112_26_gram542
private theorem box12112_26_gram536_checked : box12112_26_gram536.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram530_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram536_run box12112_26_gram536_left_eq box12112_26_gram536_right_eq box12112_26_gram537_checked box12112_26_gram542_checked

def box12112_26_gram530 : Tree 12 := .split 0 0x0 2 3 (75319725583181) box12112_26_gram531 box12112_26_gram536
private theorem box12112_26_gram530_checked : box12112_26_gram530.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram502_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram530_run box12112_26_gram530_left_eq box12112_26_gram530_right_eq box12112_26_gram531_checked box12112_26_gram536_checked

def box12112_26_gram502 : Tree 12 := .split 5 0x51207263506365326032 2 8 (-95592158019745) box12112_26_gram503 box12112_26_gram530
theorem box12112_26_gram502_checked : box12112_26_gram502.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram501_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram502_run box12112_26_gram502_left_eq box12112_26_gram502_right_eq box12112_26_gram503_checked box12112_26_gram530_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
