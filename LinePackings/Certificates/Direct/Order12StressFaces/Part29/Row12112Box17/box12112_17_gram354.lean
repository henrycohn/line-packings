module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.Bounds

/-! # Gram checks for row 12112 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_17_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram353_left.bind (run row12112Orientation.signs 3 0x865265322130))).map Grid.toRows)
private def box12112_17_gram354_run0 : Option (Grid 12) := box12112_17_gram354_run0Rows.map Grid.ofRows
private theorem box12112_17_gram354_run0_eq : (box12112_17_gram353_left.bind (run row12112Orientation.signs 3 0x865265322130)) = box12112_17_gram354_run0 := by decide +kernel

private theorem box12112_17_gram354_run : box12112_17_gram353_left.bind (run row12112Orientation.signs 3 0x865265322130) = box12112_17_gram354_run0 :=
  box12112_17_gram354_run0_eq

private def box12112_17_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram354_run0 0 0 3 6 (-7504690975634) false).map Grid.toRows)
private def box12112_17_gram354_left : Option (Grid 12) := box12112_17_gram354_leftRows.map Grid.ofRows
private theorem box12112_17_gram354_left_eq : splitChild? row12112Orientation.signs box12112_17_gram354_run0 0 0 3 6 (-7504690975634) false = box12112_17_gram354_left := by decide +kernel

private def box12112_17_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram354_run0 0 0 3 6 (-7504690975634) true).map Grid.toRows)
private def box12112_17_gram354_right : Option (Grid 12) := box12112_17_gram354_rightRows.map Grid.ofRows
private theorem box12112_17_gram354_right_eq : splitChild? row12112Orientation.signs box12112_17_gram354_run0 0 0 3 6 (-7504690975634) true = box12112_17_gram354_right := by decide +kernel

private def box12112_17_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram354_left.bind (run row12112Orientation.signs 7 0x5162653253867683726386326132))).map Grid.toRows)
private def box12112_17_gram355_run0 : Option (Grid 12) := box12112_17_gram355_run0Rows.map Grid.ofRows
private theorem box12112_17_gram355_run0_eq : (box12112_17_gram354_left.bind (run row12112Orientation.signs 7 0x5162653253867683726386326132)) = box12112_17_gram355_run0 := by decide +kernel

private theorem box12112_17_gram355_run : box12112_17_gram354_left.bind (run row12112Orientation.signs 7 0x5162653253867683726386326132) = box12112_17_gram355_run0 :=
  box12112_17_gram355_run0_eq

private def box12112_17_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram355_run0 0 0 2 8 (-91901038730147) false).map Grid.toRows)
private def box12112_17_gram355_left : Option (Grid 12) := box12112_17_gram355_leftRows.map Grid.ofRows
private theorem box12112_17_gram355_left_eq : splitChild? row12112Orientation.signs box12112_17_gram355_run0 0 0 2 8 (-91901038730147) false = box12112_17_gram355_left := by decide +kernel

private def box12112_17_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram355_run0 0 0 2 8 (-91901038730147) true).map Grid.toRows)
private def box12112_17_gram355_right : Option (Grid 12) := box12112_17_gram355_rightRows.map Grid.ofRows
private theorem box12112_17_gram355_right_eq : splitChild? row12112Orientation.signs box12112_17_gram355_run0 0 0 2 8 (-91901038730147) true = box12112_17_gram355_right := by decide +kernel

private def box12112_17_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram355_left.bind (run row12112Orientation.signs 32 0x32b8b3875386928686b3b873b263b387b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b372b173b263b372b263b372b2767283))).map Grid.toRows)
private def box12112_17_gram356_run0 : Option (Grid 12) := box12112_17_gram356_run0Rows.map Grid.ofRows
private theorem box12112_17_gram356_run0_eq : (box12112_17_gram355_left.bind (run row12112Orientation.signs 32 0x32b8b3875386928686b3b873b263b387b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b372b173b263b372b263b372b2767283)) = box12112_17_gram356_run0 := by decide +kernel

private def box12112_17_gram356_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram356_run0.bind (run row12112Orientation.signs 11 0x32b8b3875386928686b3b873b263b387b873b832b387))).map Grid.toRows)
private def box12112_17_gram356_run32 : Option (Grid 12) := box12112_17_gram356_run32Rows.map Grid.ofRows
private theorem box12112_17_gram356_run32_eq : (box12112_17_gram356_run0.bind (run row12112Orientation.signs 11 0x32b8b3875386928686b3b873b263b387b873b832b387)) = box12112_17_gram356_run32 := by decide +kernel

private theorem box12112_17_gram356_run : box12112_17_gram355_left.bind (run row12112Orientation.signs 43 0x32b8b3875386928686b3b873b263b387b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b372b173b263b372b263b372b2767283) = box12112_17_gram356_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x32b8b3875386928686b3b873b263b387b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b372b173b263b372b263b372b2767283 box12112_17_gram356_run0_eq (box12112_17_gram356_run32_eq)

private def box12112_17_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram356_run32 0 0 2 3 (42523014929825) false).map Grid.toRows)
private def box12112_17_gram356_left : Option (Grid 12) := box12112_17_gram356_leftRows.map Grid.ofRows
private theorem box12112_17_gram356_left_eq : splitChild? row12112Orientation.signs box12112_17_gram356_run32 0 0 2 3 (42523014929825) false = box12112_17_gram356_left := by decide +kernel

private def box12112_17_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram356_run32 0 0 2 3 (42523014929825) true).map Grid.toRows)
private def box12112_17_gram356_right : Option (Grid 12) := box12112_17_gram356_rightRows.map Grid.ofRows
private theorem box12112_17_gram356_right_eq : splitChild? row12112Orientation.signs box12112_17_gram356_run32 0 0 2 3 (42523014929825) true = box12112_17_gram356_right := by decide +kernel

private def box12112_17_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram356_left.bind (run row12112Orientation.signs 3 0xb873b382b832))).map Grid.toRows)
private def box12112_17_gram357_run0 : Option (Grid 12) := box12112_17_gram357_run0Rows.map Grid.ofRows
private theorem box12112_17_gram357_run0_eq : (box12112_17_gram356_left.bind (run row12112Orientation.signs 3 0xb873b382b832)) = box12112_17_gram357_run0 := by decide +kernel

private theorem box12112_17_gram357_run : box12112_17_gram356_left.bind (run row12112Orientation.signs 3 0xb873b382b832) = box12112_17_gram357_run0 :=
  box12112_17_gram357_run0_eq

def box12112_17_gram357 : Tree 12 := .close 3 0xb873b382b832
private theorem box12112_17_gram357_checked : box12112_17_gram357.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram356_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram357_run (by decide +kernel)

private def box12112_17_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram356_right.bind (run row12112Orientation.signs 8 0xb1a5a194b5639182b132813251322130))).map Grid.toRows)
private def box12112_17_gram358_run0 : Option (Grid 12) := box12112_17_gram358_run0Rows.map Grid.ofRows
private theorem box12112_17_gram358_run0_eq : (box12112_17_gram356_right.bind (run row12112Orientation.signs 8 0xb1a5a194b5639182b132813251322130)) = box12112_17_gram358_run0 := by decide +kernel

private theorem box12112_17_gram358_run : box12112_17_gram356_right.bind (run row12112Orientation.signs 8 0xb1a5a194b5639182b132813251322130) = box12112_17_gram358_run0 :=
  box12112_17_gram358_run0_eq

def box12112_17_gram358 : Tree 12 := .close 8 0xb1a5a194b5639182b132813251322130
private theorem box12112_17_gram358_checked : box12112_17_gram358.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram356_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram358_run (by decide +kernel)

def box12112_17_gram356 : Tree 12 := .split 43 0x32b8b3875386928686b3b873b263b387b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b372b173b263b372b263b372b2767283 2 3 (42523014929825) box12112_17_gram357 box12112_17_gram358
private theorem box12112_17_gram356_checked : box12112_17_gram356.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram355_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram356_run box12112_17_gram356_left_eq box12112_17_gram356_right_eq box12112_17_gram357_checked box12112_17_gram358_checked

private def box12112_17_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram355_right.bind (run row12112Orientation.signs 11 0x32b7b376b276768372838263863263b7328676838632))).map Grid.toRows)
private def box12112_17_gram359_run0 : Option (Grid 12) := box12112_17_gram359_run0Rows.map Grid.ofRows
private theorem box12112_17_gram359_run0_eq : (box12112_17_gram355_right.bind (run row12112Orientation.signs 11 0x32b7b376b276768372838263863263b7328676838632)) = box12112_17_gram359_run0 := by decide +kernel

private theorem box12112_17_gram359_run : box12112_17_gram355_right.bind (run row12112Orientation.signs 11 0x32b7b376b276768372838263863263b7328676838632) = box12112_17_gram359_run0 :=
  box12112_17_gram359_run0_eq

def box12112_17_gram359 : Tree 12 := .close 11 0x32b7b376b276768372838263863263b7328676838632
private theorem box12112_17_gram359_checked : box12112_17_gram359.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram355_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram359_run (by decide +kernel)

def box12112_17_gram355 : Tree 12 := .split 7 0x5162653253867683726386326132 2 8 (-91901038730147) box12112_17_gram356 box12112_17_gram359
private theorem box12112_17_gram355_checked : box12112_17_gram355.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram354_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram355_run box12112_17_gram355_left_eq box12112_17_gram355_right_eq box12112_17_gram356_checked box12112_17_gram359_checked

private def box12112_17_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram354_right.bind (run row12112Orientation.signs 32 0xb1a5b563a1526532b13251322130a2b832b8b3875386a8b5b873b563b2635163b8326532b3875386b873b863b263b387b873b863b387b873b173b863b376768386325162865265326132))).map Grid.toRows)
private def box12112_17_gram360_run0 : Option (Grid 12) := box12112_17_gram360_run0Rows.map Grid.ofRows
private theorem box12112_17_gram360_run0_eq : (box12112_17_gram354_right.bind (run row12112Orientation.signs 32 0xb1a5b563a1526532b13251322130a2b832b8b3875386a8b5b873b563b2635163b8326532b3875386b873b863b263b387b873b863b387b873b173b863b376768386325162865265326132)) = box12112_17_gram360_run0 := by decide +kernel

private def box12112_17_gram360_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram360_run0.bind (run row12112Orientation.signs 5 0xb1a5b563a1526532b132))).map Grid.toRows)
private def box12112_17_gram360_run32 : Option (Grid 12) := box12112_17_gram360_run32Rows.map Grid.ofRows
private theorem box12112_17_gram360_run32_eq : (box12112_17_gram360_run0.bind (run row12112Orientation.signs 5 0xb1a5b563a1526532b132)) = box12112_17_gram360_run32 := by decide +kernel

private theorem box12112_17_gram360_run : box12112_17_gram354_right.bind (run row12112Orientation.signs 37 0xb1a5b563a1526532b13251322130a2b832b8b3875386a8b5b873b563b2635163b8326532b3875386b873b863b263b387b873b863b387b873b173b863b376768386325162865265326132) = box12112_17_gram360_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb1a5b563a1526532b13251322130a2b832b8b3875386a8b5b873b563b2635163b8326532b3875386b873b863b263b387b873b863b387b873b173b863b376768386325162865265326132 box12112_17_gram360_run0_eq (box12112_17_gram360_run32_eq)

def box12112_17_gram360 : Tree 12 := .close 37 0xb1a5b563a1526532b13251322130a2b832b8b3875386a8b5b873b563b2635163b8326532b3875386b873b863b263b387b873b863b387b873b173b863b376768386325162865265326132
private theorem box12112_17_gram360_checked : box12112_17_gram360.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram354_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram360_run (by decide +kernel)

def box12112_17_gram354 : Tree 12 := .split 3 0x865265322130 3 6 (-7504690975634) box12112_17_gram355 box12112_17_gram360
theorem box12112_17_gram354_checked : box12112_17_gram354.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram353_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram354_run box12112_17_gram354_left_eq box12112_17_gram354_right_eq box12112_17_gram355_checked box12112_17_gram360_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
