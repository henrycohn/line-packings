module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box01.Bounds

/-! # Gram checks for row 12268 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12268_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_1_gram0_left.bind (run row12268Orientation.signs 32 0x2130321032a8a3b7a38682b5b28586a3a753a5b2b682213032a8a3b7a38682b5b28586a3a753a5b282b5b28582b5b285b183817364a863a8a3b782a68796a786b386a386))).map Grid.toRows)
private def box12268_1_gram1_run0 : Option (Grid 12) := box12268_1_gram1_run0Rows.map Grid.ofRows
private theorem box12268_1_gram1_run0_eq : (box12268_1_gram0_left.bind (run row12268Orientation.signs 32 0x2130321032a8a3b7a38682b5b28586a3a753a5b2b682213032a8a3b7a38682b5b28586a3a753a5b282b5b28582b5b285b183817364a863a8a3b782a68796a786b386a386)) = box12268_1_gram1_run0 := by decide +kernel

private def box12268_1_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_1_gram1_run0.bind (run row12268Orientation.signs 2 0x21303210))).map Grid.toRows)
private def box12268_1_gram1_run32 : Option (Grid 12) := box12268_1_gram1_run32Rows.map Grid.ofRows
private theorem box12268_1_gram1_run32_eq : (box12268_1_gram1_run0.bind (run row12268Orientation.signs 2 0x21303210)) = box12268_1_gram1_run32 := by decide +kernel

private theorem box12268_1_gram1_run : box12268_1_gram0_left.bind (run row12268Orientation.signs 34 0x2130321032a8a3b7a38682b5b28586a3a753a5b2b682213032a8a3b7a38682b5b28586a3a753a5b282b5b28582b5b285b183817364a863a8a3b782a68796a786b386a386) = box12268_1_gram1_run32 :=
  run_from_eq row12268Orientation.signs 32 2 0x2130321032a8a3b7a38682b5b28586a3a753a5b2b682213032a8a3b7a38682b5b28586a3a753a5b282b5b28582b5b285b183817364a863a8a3b782a68796a786b386a386 box12268_1_gram1_run0_eq (box12268_1_gram1_run32_eq)

private def box12268_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_1_gram1_run32 0 0 6 11 (-80313513738300) false).map Grid.toRows)
private def box12268_1_gram1_left : Option (Grid 12) := box12268_1_gram1_leftRows.map Grid.ofRows
private theorem box12268_1_gram1_left_eq : splitChild? row12268Orientation.signs box12268_1_gram1_run32 0 0 6 11 (-80313513738300) false = box12268_1_gram1_left := by decide +kernel

private def box12268_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_1_gram1_run32 0 0 6 11 (-80313513738300) true).map Grid.toRows)
private def box12268_1_gram1_right : Option (Grid 12) := box12268_1_gram1_rightRows.map Grid.ofRows
private theorem box12268_1_gram1_right_eq : splitChild? row12268Orientation.signs box12268_1_gram1_run32 0 0 6 11 (-80313513738300) true = box12268_1_gram1_right := by decide +kernel

private def box12268_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_1_gram1_left.bind (run row12268Orientation.signs 22 0x71a661a4a194617391b2a982b132a1322130321032b8a3b763b792b682b6a786b386a386928686b221303210))).map Grid.toRows)
private def box12268_1_gram2_run0 : Option (Grid 12) := box12268_1_gram2_run0Rows.map Grid.ofRows
private theorem box12268_1_gram2_run0_eq : (box12268_1_gram1_left.bind (run row12268Orientation.signs 22 0x71a661a4a194617391b2a982b132a1322130321032b8a3b763b792b682b6a786b386a386928686b221303210)) = box12268_1_gram2_run0 := by decide +kernel

private theorem box12268_1_gram2_run : box12268_1_gram1_left.bind (run row12268Orientation.signs 22 0x71a661a4a194617391b2a982b132a1322130321032b8a3b763b792b682b6a786b386a386928686b221303210) = box12268_1_gram2_run0 :=
  box12268_1_gram2_run0_eq

def box12268_1_gram2 : Tree 12 := .close 22 0x71a661a4a194617391b2a982b132a1322130321032b8a3b763b792b682b6a786b386a386928686b221303210
private theorem box12268_1_gram2_checked : box12268_1_gram2.checkToFrom row12268Orientation.signs (fun _ => false) box12268_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box12268_1_gram2_run (by decide +kernel)

private def box12268_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_1_gram1_right.bind (run row12268Orientation.signs 17 0x321032a821977296928682b5b28591a486a382a3a1322130321032a8a9b7a3b7a7b6))).map Grid.toRows)
private def box12268_1_gram3_run0 : Option (Grid 12) := box12268_1_gram3_run0Rows.map Grid.ofRows
private theorem box12268_1_gram3_run0_eq : (box12268_1_gram1_right.bind (run row12268Orientation.signs 17 0x321032a821977296928682b5b28591a486a382a3a1322130321032a8a9b7a3b7a7b6)) = box12268_1_gram3_run0 := by decide +kernel

private theorem box12268_1_gram3_run : box12268_1_gram1_right.bind (run row12268Orientation.signs 17 0x321032a821977296928682b5b28591a486a382a3a1322130321032a8a9b7a3b7a7b6) = box12268_1_gram3_run0 :=
  box12268_1_gram3_run0_eq

def box12268_1_gram3 : Tree 12 := .close 17 0x321032a821977296928682b5b28591a486a382a3a1322130321032a8a9b7a3b7a7b6
private theorem box12268_1_gram3_checked : box12268_1_gram3.checkToFrom row12268Orientation.signs (fun _ => false) box12268_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box12268_1_gram3_run (by decide +kernel)

def box12268_1_gram1 : Tree 12 := .split 34 0x2130321032a8a3b7a38682b5b28586a3a753a5b2b682213032a8a3b7a38682b5b28586a3a753a5b282b5b28582b5b285b183817364a863a8a3b782a68796a786b386a386 6 11 (-80313513738300) box12268_1_gram2 box12268_1_gram3
theorem box12268_1_gram1_checked : box12268_1_gram1.checkToFrom row12268Orientation.signs (fun _ => false) box12268_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box12268_1_gram1_run box12268_1_gram1_left_eq box12268_1_gram1_right_eq box12268_1_gram2_checked box12268_1_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
