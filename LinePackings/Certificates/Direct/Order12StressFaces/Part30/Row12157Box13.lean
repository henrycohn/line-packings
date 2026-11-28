module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12157Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12157Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12157 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12157_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12157Pattern row12157Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box12157_13_start : Option (Grid 12) := box12157_13_startRows.map Grid.ofRows
private theorem box12157_13_start_eq : (some (angleStart row12157Pattern row12157Cuts (208590549928640, 208959985835573))) = box12157_13_start := by decide +kernel

private def box12157_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_13_start.bind (run row12157Orientation.signs 32 0x74a693a6b5967296b3869576b276a375a265619486546052321064b9b6a9b5a9b4a964a9a9b697b6b9a695a6b4a695765062605221303210a7b9a6b964b9b6a9a9b697b6b9a697a6b4a664b9b6a9b4a6b296))).map Grid.toRows)
private def box12157_13_gram0_run0 : Option (Grid 12) := box12157_13_gram0_run0Rows.map Grid.ofRows
private theorem box12157_13_gram0_run0_eq : (box12157_13_start.bind (run row12157Orientation.signs 32 0x74a693a6b5967296b3869576b276a375a265619486546052321064b9b6a9b5a9b4a964a9a9b697b6b9a695a6b4a695765062605221303210a7b9a6b964b9b6a9a9b697b6b9a697a6b4a664b9b6a9b4a6b296)) = box12157_13_gram0_run0 := by decide +kernel

private def box12157_13_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_13_gram0_run0.bind (run row12157Orientation.signs 9 0x74a693a6b5967296b3869576b276a375a265))).map Grid.toRows)
private def box12157_13_gram0_run32 : Option (Grid 12) := box12157_13_gram0_run32Rows.map Grid.ofRows
private theorem box12157_13_gram0_run32_eq : (box12157_13_gram0_run0.bind (run row12157Orientation.signs 9 0x74a693a6b5967296b3869576b276a375a265)) = box12157_13_gram0_run32 := by decide +kernel

private theorem box12157_13_gram0_run : box12157_13_start.bind (run row12157Orientation.signs 41 0x74a693a6b5967296b3869576b276a375a265619486546052321064b9b6a9b5a9b4a964a9a9b697b6b9a695a6b4a695765062605221303210a7b9a6b964b9b6a9a9b697b6b9a697a6b4a664b9b6a9b4a6b296) = box12157_13_gram0_run32 :=
  run_from_eq row12157Orientation.signs 32 9 0x74a693a6b5967296b3869576b276a375a265619486546052321064b9b6a9b5a9b4a964a9a9b697b6b9a695a6b4a695765062605221303210a7b9a6b964b9b6a9a9b697b6b9a697a6b4a664b9b6a9b4a6b296 box12157_13_gram0_run0_eq (box12157_13_gram0_run32_eq)

private def box12157_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_13_gram0_run32 0 0 5 11 (-131322138095791) false).map Grid.toRows)
private def box12157_13_gram0_left : Option (Grid 12) := box12157_13_gram0_leftRows.map Grid.ofRows
private theorem box12157_13_gram0_left_eq : splitChild? row12157Orientation.signs box12157_13_gram0_run32 0 0 5 11 (-131322138095791) false = box12157_13_gram0_left := by decide +kernel

private def box12157_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_13_gram0_run32 0 0 5 11 (-131322138095791) true).map Grid.toRows)
private def box12157_13_gram0_right : Option (Grid 12) := box12157_13_gram0_rightRows.map Grid.ofRows
private theorem box12157_13_gram0_right_eq : splitChild? row12157Orientation.signs box12157_13_gram0_run32 0 0 5 11 (-131322138095791) true = box12157_13_gram0_right := by decide +kernel

private def box12157_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_13_gram0_left.bind (run row12157Orientation.signs 1 0xb375))).map Grid.toRows)
private def box12157_13_gram1_run0 : Option (Grid 12) := box12157_13_gram1_run0Rows.map Grid.ofRows
private theorem box12157_13_gram1_run0_eq : (box12157_13_gram0_left.bind (run row12157Orientation.signs 1 0xb375)) = box12157_13_gram1_run0 := by decide +kernel

private theorem box12157_13_gram1_run : box12157_13_gram0_left.bind (run row12157Orientation.signs 1 0xb375) = box12157_13_gram1_run0 :=
  box12157_13_gram1_run0_eq

private def box12157_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_13_gram1_run0 0 0 5 11 (-164257479295167) false).map Grid.toRows)
private def box12157_13_gram1_left : Option (Grid 12) := box12157_13_gram1_leftRows.map Grid.ofRows
private theorem box12157_13_gram1_left_eq : splitChild? row12157Orientation.signs box12157_13_gram1_run0 0 0 5 11 (-164257479295167) false = box12157_13_gram1_left := by decide +kernel

private def box12157_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_13_gram1_run0 0 0 5 11 (-164257479295167) true).map Grid.toRows)
private def box12157_13_gram1_right : Option (Grid 12) := box12157_13_gram1_rightRows.map Grid.ofRows
private theorem box12157_13_gram1_right_eq : splitChild? row12157Orientation.signs box12157_13_gram1_run0 0 0 5 11 (-164257479295167) true = box12157_13_gram1_right := by decide +kernel

private def box12157_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_13_gram1_left.bind (run row12157Orientation.signs 20 0xb9212130321032b8b2a582a5a895a295a8659265b183b1738173213032b895b687b586b5b375b265))).map Grid.toRows)
private def box12157_13_gram2_run0 : Option (Grid 12) := box12157_13_gram2_run0Rows.map Grid.ofRows
private theorem box12157_13_gram2_run0_eq : (box12157_13_gram1_left.bind (run row12157Orientation.signs 20 0xb9212130321032b8b2a582a5a895a295a8659265b183b1738173213032b895b687b586b5b375b265)) = box12157_13_gram2_run0 := by decide +kernel

private theorem box12157_13_gram2_run : box12157_13_gram1_left.bind (run row12157Orientation.signs 20 0xb9212130321032b8b2a582a5a895a295a8659265b183b1738173213032b895b687b586b5b375b265) = box12157_13_gram2_run0 :=
  box12157_13_gram2_run0_eq

def box12157_13_gram2 : Tree 12 := .close 20 0xb9212130321032b8b2a582a5a895a295a8659265b183b1738173213032b895b687b586b5b375b265
private theorem box12157_13_gram2_checked : box12157_13_gram2.checkToFrom row12157Orientation.signs (fun _ => false) box12157_13_gram1_left = true :=
  Tree.checkToFrom_close_eq box12157_13_gram2_run (by decide +kernel)

private def box12157_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_13_gram1_right.bind (run row12157Orientation.signs 4 0x21304276745353b8))).map Grid.toRows)
private def box12157_13_gram3_run0 : Option (Grid 12) := box12157_13_gram3_run0Rows.map Grid.ofRows
private theorem box12157_13_gram3_run0_eq : (box12157_13_gram1_right.bind (run row12157Orientation.signs 4 0x21304276745353b8)) = box12157_13_gram3_run0 := by decide +kernel

private theorem box12157_13_gram3_run : box12157_13_gram1_right.bind (run row12157Orientation.signs 4 0x21304276745353b8) = box12157_13_gram3_run0 :=
  box12157_13_gram3_run0_eq

private def box12157_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_13_gram3_run0 0 0 6 11 (46514590126086) false).map Grid.toRows)
private def box12157_13_gram3_left : Option (Grid 12) := box12157_13_gram3_leftRows.map Grid.ofRows
private theorem box12157_13_gram3_left_eq : splitChild? row12157Orientation.signs box12157_13_gram3_run0 0 0 6 11 (46514590126086) false = box12157_13_gram3_left := by decide +kernel

private def box12157_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_13_gram3_run0 0 0 6 11 (46514590126086) true).map Grid.toRows)
private def box12157_13_gram3_right : Option (Grid 12) := box12157_13_gram3_rightRows.map Grid.ofRows
private theorem box12157_13_gram3_right_eq : splitChild? row12157Orientation.signs box12157_13_gram3_run0 0 0 6 11 (46514590126086) true = box12157_13_gram3_right := by decide +kernel

private def box12157_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_13_gram3_left.bind (run row12157Orientation.signs 21 0x3210213032102130321021304375b183817374b6b29532959385936595bab4a964a963b7a9b687b695b6))).map Grid.toRows)
private def box12157_13_gram4_run0 : Option (Grid 12) := box12157_13_gram4_run0Rows.map Grid.ofRows
private theorem box12157_13_gram4_run0_eq : (box12157_13_gram3_left.bind (run row12157Orientation.signs 21 0x3210213032102130321021304375b183817374b6b29532959385936595bab4a964a963b7a9b687b695b6)) = box12157_13_gram4_run0 := by decide +kernel

private theorem box12157_13_gram4_run : box12157_13_gram3_left.bind (run row12157Orientation.signs 21 0x3210213032102130321021304375b183817374b6b29532959385936595bab4a964a963b7a9b687b695b6) = box12157_13_gram4_run0 :=
  box12157_13_gram4_run0_eq

private def box12157_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_13_gram4_run0 0 0 5 11 (-147789808695479) false).map Grid.toRows)
private def box12157_13_gram4_left : Option (Grid 12) := box12157_13_gram4_leftRows.map Grid.ofRows
private theorem box12157_13_gram4_left_eq : splitChild? row12157Orientation.signs box12157_13_gram4_run0 0 0 5 11 (-147789808695479) false = box12157_13_gram4_left := by decide +kernel

private def box12157_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_13_gram4_run0 0 0 5 11 (-147789808695479) true).map Grid.toRows)
private def box12157_13_gram4_right : Option (Grid 12) := box12157_13_gram4_rightRows.map Grid.ofRows
private theorem box12157_13_gram4_right_eq : splitChild? row12157Orientation.signs box12157_13_gram4_run0 0 0 5 11 (-147789808695479) true = box12157_13_gram4_right := by decide +kernel

private def box12157_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_13_gram4_left.bind (run row12157Orientation.signs 25 0x93212130321032a59385a3659365925391b293626352b13232412130a3b853b832b895b6a2b642b6a286a8b586b5b375b265))).map Grid.toRows)
private def box12157_13_gram5_run0 : Option (Grid 12) := box12157_13_gram5_run0Rows.map Grid.ofRows
private theorem box12157_13_gram5_run0_eq : (box12157_13_gram4_left.bind (run row12157Orientation.signs 25 0x93212130321032a59385a3659365925391b293626352b13232412130a3b853b832b895b6a2b642b6a286a8b586b5b375b265)) = box12157_13_gram5_run0 := by decide +kernel

private theorem box12157_13_gram5_run : box12157_13_gram4_left.bind (run row12157Orientation.signs 25 0x93212130321032a59385a3659365925391b293626352b13232412130a3b853b832b895b6a2b642b6a286a8b586b5b375b265) = box12157_13_gram5_run0 :=
  box12157_13_gram5_run0_eq

def box12157_13_gram5 : Tree 12 := .close 25 0x93212130321032a59385a3659365925391b293626352b13232412130a3b853b832b895b6a2b642b6a286a8b586b5b375b265
private theorem box12157_13_gram5_checked : box12157_13_gram5.checkToFrom row12157Orientation.signs (fun _ => false) box12157_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box12157_13_gram5_run (by decide +kernel)

private def box12157_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_13_gram4_right.bind (run row12157Orientation.signs 21 0x32414321213042b9329842b693b5b265926582653241213095ba86a9329842b6a8b586b593b5b295b265))).map Grid.toRows)
private def box12157_13_gram6_run0 : Option (Grid 12) := box12157_13_gram6_run0Rows.map Grid.ofRows
private theorem box12157_13_gram6_run0_eq : (box12157_13_gram4_right.bind (run row12157Orientation.signs 21 0x32414321213042b9329842b693b5b265926582653241213095ba86a9329842b6a8b586b593b5b295b265)) = box12157_13_gram6_run0 := by decide +kernel

private theorem box12157_13_gram6_run : box12157_13_gram4_right.bind (run row12157Orientation.signs 21 0x32414321213042b9329842b693b5b265926582653241213095ba86a9329842b6a8b586b593b5b295b265) = box12157_13_gram6_run0 :=
  box12157_13_gram6_run0_eq

def box12157_13_gram6 : Tree 12 := .close 21 0x32414321213042b9329842b693b5b265926582653241213095ba86a9329842b6a8b586b593b5b295b265
private theorem box12157_13_gram6_checked : box12157_13_gram6.checkToFrom row12157Orientation.signs (fun _ => false) box12157_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box12157_13_gram6_run (by decide +kernel)

def box12157_13_gram4 : Tree 12 := .split 21 0x3210213032102130321021304375b183817374b6b29532959385936595bab4a964a963b7a9b687b695b6 5 11 (-147789808695479) box12157_13_gram5 box12157_13_gram6
private theorem box12157_13_gram4_checked : box12157_13_gram4.checkToFrom row12157Orientation.signs (fun _ => false) box12157_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box12157_13_gram4_run box12157_13_gram4_left_eq box12157_13_gram4_right_eq box12157_13_gram5_checked box12157_13_gram6_checked

private def box12157_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_13_gram3_right.bind (run row12157Orientation.signs 23 0x3210219797b672b6b9a697a6b2a672a67296b2a532a5a295a365b265a265926595baa6b9a3b7a9b6a7b695b6b9a6))).map Grid.toRows)
private def box12157_13_gram7_run0 : Option (Grid 12) := box12157_13_gram7_run0Rows.map Grid.ofRows
private theorem box12157_13_gram7_run0_eq : (box12157_13_gram3_right.bind (run row12157Orientation.signs 23 0x3210219797b672b6b9a697a6b2a672a67296b2a532a5a295a365b265a265926595baa6b9a3b7a9b6a7b695b6b9a6)) = box12157_13_gram7_run0 := by decide +kernel

private theorem box12157_13_gram7_run : box12157_13_gram3_right.bind (run row12157Orientation.signs 23 0x3210219797b672b6b9a697a6b2a672a67296b2a532a5a295a365b265a265926595baa6b9a3b7a9b6a7b695b6b9a6) = box12157_13_gram7_run0 :=
  box12157_13_gram7_run0_eq

def box12157_13_gram7 : Tree 12 := .close 23 0x3210219797b672b6b9a697a6b2a672a67296b2a532a5a295a365b265a265926595baa6b9a3b7a9b6a7b695b6b9a6
private theorem box12157_13_gram7_checked : box12157_13_gram7.checkToFrom row12157Orientation.signs (fun _ => false) box12157_13_gram3_right = true :=
  Tree.checkToFrom_close_eq box12157_13_gram7_run (by decide +kernel)

def box12157_13_gram3 : Tree 12 := .split 4 0x21304276745353b8 6 11 (46514590126086) box12157_13_gram4 box12157_13_gram7
private theorem box12157_13_gram3_checked : box12157_13_gram3.checkToFrom row12157Orientation.signs (fun _ => false) box12157_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box12157_13_gram3_run box12157_13_gram3_left_eq box12157_13_gram3_right_eq box12157_13_gram4_checked box12157_13_gram7_checked

def box12157_13_gram1 : Tree 12 := .split 1 0xb375 5 11 (-164257479295167) box12157_13_gram2 box12157_13_gram3
private theorem box12157_13_gram1_checked : box12157_13_gram1.checkToFrom row12157Orientation.signs (fun _ => false) box12157_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box12157_13_gram1_run box12157_13_gram1_left_eq box12157_13_gram1_right_eq box12157_13_gram2_checked box12157_13_gram3_checked

private def box12157_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_13_gram0_right.bind (run row12157Orientation.signs 32 0xb632b291b2713241213032107295b164b183b17361b2b182b362324161302130321063a9329842b67596427693b5b2959365b183817374538762213095ba86a9b5a995b83298a8b593b5))).map Grid.toRows)
private def box12157_13_gram8_run0 : Option (Grid 12) := box12157_13_gram8_run0Rows.map Grid.ofRows
private theorem box12157_13_gram8_run0_eq : (box12157_13_gram0_right.bind (run row12157Orientation.signs 32 0xb632b291b2713241213032107295b164b183b17361b2b182b362324161302130321063a9329842b67596427693b5b2959365b183817374538762213095ba86a9b5a995b83298a8b593b5)) = box12157_13_gram8_run0 := by decide +kernel

private def box12157_13_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_13_gram8_run0.bind (run row12157Orientation.signs 5 0xb632b291b27132412130))).map Grid.toRows)
private def box12157_13_gram8_run32 : Option (Grid 12) := box12157_13_gram8_run32Rows.map Grid.ofRows
private theorem box12157_13_gram8_run32_eq : (box12157_13_gram8_run0.bind (run row12157Orientation.signs 5 0xb632b291b27132412130)) = box12157_13_gram8_run32 := by decide +kernel

private theorem box12157_13_gram8_run : box12157_13_gram0_right.bind (run row12157Orientation.signs 37 0xb632b291b2713241213032107295b164b183b17361b2b182b362324161302130321063a9329842b67596427693b5b2959365b183817374538762213095ba86a9b5a995b83298a8b593b5) = box12157_13_gram8_run32 :=
  run_from_eq row12157Orientation.signs 32 5 0xb632b291b2713241213032107295b164b183b17361b2b182b362324161302130321063a9329842b67596427693b5b2959365b183817374538762213095ba86a9b5a995b83298a8b593b5 box12157_13_gram8_run0_eq (box12157_13_gram8_run32_eq)

def box12157_13_gram8 : Tree 12 := .close 37 0xb632b291b2713241213032107295b164b183b17361b2b182b362324161302130321063a9329842b67596427693b5b2959365b183817374538762213095ba86a9b5a995b83298a8b593b5
private theorem box12157_13_gram8_checked : box12157_13_gram8.checkToFrom row12157Orientation.signs (fun _ => false) box12157_13_gram0_right = true :=
  Tree.checkToFrom_close_eq box12157_13_gram8_run (by decide +kernel)

def box12157_13_gram0 : Tree 12 := .split 41 0x74a693a6b5967296b3869576b276a375a265619486546052321064b9b6a9b5a9b4a964a9a9b697b6b9a695a6b4a695765062605221303210a7b9a6b964b9b6a9a9b697b6b9a697a6b4a664b9b6a9b4a6b296 5 11 (-131322138095791) box12157_13_gram1 box12157_13_gram8
private theorem box12157_13_gram0_checked : box12157_13_gram0.checkToFrom row12157Orientation.signs (fun _ => false) box12157_13_start = true :=
  Tree.checkToFrom_split_eq box12157_13_gram0_run box12157_13_gram0_left_eq box12157_13_gram0_right_eq box12157_13_gram1_checked box12157_13_gram8_checked

def box12157_13 : CoherenceTree 12 := .box box12157_13_gram0

theorem box12157_13_checked : box12157_13.withAngles row12157Pattern row12157Orientation.signs row12157Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12157Pattern) (s := row12157Orientation.signs) (cuts := row12157Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box12157_13_gram0)
    box12157_13_start_eq box12157_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
