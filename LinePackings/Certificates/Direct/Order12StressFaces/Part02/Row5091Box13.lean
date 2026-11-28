module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5091Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5091Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5091 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5091_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5091Pattern row5091Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box5091_13_start : Option (Grid 12) := box5091_13_startRows.map Grid.ofRows
private theorem box5091_13_start_eq : (some (angleStart row5091Pattern row5091Cuts (208590549928640, 208959985835573))) = box5091_13_start := by decide +kernel

private def box5091_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_start.bind (run row5091Orientation.signs 8 0x326140317483516365724381213051203210))).map Grid.toRows)
private def box5091_13_gram0_run0 : Option (Grid 12) := box5091_13_gram0_run0Rows.map Grid.ofRows
private theorem box5091_13_gram0_run0_eq : (box5091_13_start.bind (run row5091Orientation.signs 8 0x326140317483516365724381213051203210)) = box5091_13_gram0_run0 := by decide +kernel

private def box5091_13_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram0_run0.bind (run row5091Orientation.signs 1 0x3261))).map Grid.toRows)
private def box5091_13_gram0_run8 : Option (Grid 12) := box5091_13_gram0_run8Rows.map Grid.ofRows
private theorem box5091_13_gram0_run8_eq : (box5091_13_gram0_run0.bind (run row5091Orientation.signs 1 0x3261)) = box5091_13_gram0_run8 := by decide +kernel

private theorem box5091_13_gram0_run : box5091_13_start.bind (run row5091Orientation.signs 9 0x326140317483516365724381213051203210) = box5091_13_gram0_run8 :=
  run_from_eq row5091Orientation.signs 8 1 0x326140317483516365724381213051203210 box5091_13_gram0_run0_eq (box5091_13_gram0_run8_eq)

private def box5091_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_13_gram0_run8 0 0 6 7 (114338017683476) false).map Grid.toRows)
private def box5091_13_gram0_left : Option (Grid 12) := box5091_13_gram0_leftRows.map Grid.ofRows
private theorem box5091_13_gram0_left_eq : splitChild? row5091Orientation.signs box5091_13_gram0_run8 0 0 6 7 (114338017683476) false = box5091_13_gram0_left := by decide +kernel

private def box5091_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_13_gram0_run8 0 0 6 7 (114338017683476) true).map Grid.toRows)
private def box5091_13_gram0_right : Option (Grid 12) := box5091_13_gram0_rightRows.map Grid.ofRows
private theorem box5091_13_gram0_right_eq : splitChild? row5091Orientation.signs box5091_13_gram0_run8 0 0 6 7 (114338017683476) true = box5091_13_gram0_right := by decide +kernel

private def box5091_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram0_left.bind (run row5091Orientation.signs 8 0x32106032426121303210326121303210326121303210326121303210326121303210326121303210))).map Grid.toRows)
private def box5091_13_gram1_run0 : Option (Grid 12) := box5091_13_gram1_run0Rows.map Grid.ofRows
private theorem box5091_13_gram1_run0_eq : (box5091_13_gram0_left.bind (run row5091Orientation.signs 8 0x32106032426121303210326121303210326121303210326121303210326121303210326121303210)) = box5091_13_gram1_run0 := by decide +kernel

private def box5091_13_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram1_run0.bind (run row5091Orientation.signs 8 0x321060324261213032103261213032103261213032103261))).map Grid.toRows)
private def box5091_13_gram1_run8 : Option (Grid 12) := box5091_13_gram1_run8Rows.map Grid.ofRows
private theorem box5091_13_gram1_run8_eq : (box5091_13_gram1_run0.bind (run row5091Orientation.signs 8 0x321060324261213032103261213032103261213032103261)) = box5091_13_gram1_run8 := by decide +kernel

private def box5091_13_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram1_run8.bind (run row5091Orientation.signs 4 0x3210603242612130))).map Grid.toRows)
private def box5091_13_gram1_run16 : Option (Grid 12) := box5091_13_gram1_run16Rows.map Grid.ofRows
private theorem box5091_13_gram1_run16_eq : (box5091_13_gram1_run8.bind (run row5091Orientation.signs 4 0x3210603242612130)) = box5091_13_gram1_run16 := by decide +kernel

private theorem box5091_13_gram1_run : box5091_13_gram0_left.bind (run row5091Orientation.signs 20 0x32106032426121303210326121303210326121303210326121303210326121303210326121303210) = box5091_13_gram1_run16 :=
  run_from_eq row5091Orientation.signs 8 12 0x32106032426121303210326121303210326121303210326121303210326121303210326121303210 box5091_13_gram1_run0_eq (run_from_eq row5091Orientation.signs 8 4 0x321060324261213032103261213032103261213032103261 box5091_13_gram1_run8_eq (box5091_13_gram1_run16_eq))

private def box5091_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_13_gram1_run16 0 0 5 6 (104777512056598) false).map Grid.toRows)
private def box5091_13_gram1_left : Option (Grid 12) := box5091_13_gram1_leftRows.map Grid.ofRows
private theorem box5091_13_gram1_left_eq : splitChild? row5091Orientation.signs box5091_13_gram1_run16 0 0 5 6 (104777512056598) false = box5091_13_gram1_left := by decide +kernel

private def box5091_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_13_gram1_run16 0 0 5 6 (104777512056598) true).map Grid.toRows)
private def box5091_13_gram1_right : Option (Grid 12) := box5091_13_gram1_rightRows.map Grid.ofRows
private theorem box5091_13_gram1_right_eq : splitChild? row5091Orientation.signs box5091_13_gram1_run16 0 0 5 6 (104777512056598) true = box5091_13_gram1_right := by decide +kernel

private theorem box5091_13_gram2_run : box5091_13_gram1_left.bind (run row5091Orientation.signs 0 0x0) = box5091_13_gram1_left :=
  run_from_zero row5091Orientation.signs 0 box5091_13_gram1_left

private def box5091_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_13_gram1_left 0 0 6 7 (73010889912772) false).map Grid.toRows)
private def box5091_13_gram2_left : Option (Grid 12) := box5091_13_gram2_leftRows.map Grid.ofRows
private theorem box5091_13_gram2_left_eq : splitChild? row5091Orientation.signs box5091_13_gram1_left 0 0 6 7 (73010889912772) false = box5091_13_gram2_left := by decide +kernel

private def box5091_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_13_gram1_left 0 0 6 7 (73010889912772) true).map Grid.toRows)
private def box5091_13_gram2_right : Option (Grid 12) := box5091_13_gram2_rightRows.map Grid.ofRows
private theorem box5091_13_gram2_right_eq : splitChild? row5091Orientation.signs box5091_13_gram1_left 0 0 6 7 (73010889912772) true = box5091_13_gram2_right := by decide +kernel

private def box5091_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram2_left.bind (run row5091Orientation.signs 5 0x31203270326070636072))).map Grid.toRows)
private def box5091_13_gram3_run0 : Option (Grid 12) := box5091_13_gram3_run0Rows.map Grid.ofRows
private theorem box5091_13_gram3_run0_eq : (box5091_13_gram2_left.bind (run row5091Orientation.signs 5 0x31203270326070636072)) = box5091_13_gram3_run0 := by decide +kernel

private theorem box5091_13_gram3_run : box5091_13_gram2_left.bind (run row5091Orientation.signs 5 0x31203270326070636072) = box5091_13_gram3_run0 :=
  box5091_13_gram3_run0_eq

def box5091_13_gram3 : Tree 12 := .close 5 0x31203270326070636072
private theorem box5091_13_gram3_checked : box5091_13_gram3.checkToFrom row5091Orientation.signs (fun _ => false) box5091_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box5091_13_gram3_run (by decide +kernel)

private theorem box5091_13_gram4_run : box5091_13_gram2_right.bind (run row5091Orientation.signs 0 0x0) = box5091_13_gram2_right :=
  run_from_zero row5091Orientation.signs 0 box5091_13_gram2_right

private def box5091_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_13_gram2_right 0 0 5 6 (66229902079463) false).map Grid.toRows)
private def box5091_13_gram4_left : Option (Grid 12) := box5091_13_gram4_leftRows.map Grid.ofRows
private theorem box5091_13_gram4_left_eq : splitChild? row5091Orientation.signs box5091_13_gram2_right 0 0 5 6 (66229902079463) false = box5091_13_gram4_left := by decide +kernel

private def box5091_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_13_gram2_right 0 0 5 6 (66229902079463) true).map Grid.toRows)
private def box5091_13_gram4_right : Option (Grid 12) := box5091_13_gram4_rightRows.map Grid.ofRows
private theorem box5091_13_gram4_right_eq : splitChild? row5091Orientation.signs box5091_13_gram2_right 0 0 5 6 (66229902079463) true = box5091_13_gram4_right := by decide +kernel

private theorem box5091_13_gram5_run : box5091_13_gram4_left.bind (run row5091Orientation.signs 0 0x0) = box5091_13_gram4_left :=
  run_from_zero row5091Orientation.signs 0 box5091_13_gram4_left

private def box5091_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_13_gram4_left 0 0 6 7 (93674453798124) false).map Grid.toRows)
private def box5091_13_gram5_left : Option (Grid 12) := box5091_13_gram5_leftRows.map Grid.ofRows
private theorem box5091_13_gram5_left_eq : splitChild? row5091Orientation.signs box5091_13_gram4_left 0 0 6 7 (93674453798124) false = box5091_13_gram5_left := by decide +kernel

private def box5091_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_13_gram4_left 0 0 6 7 (93674453798124) true).map Grid.toRows)
private def box5091_13_gram5_right : Option (Grid 12) := box5091_13_gram5_rightRows.map Grid.ofRows
private theorem box5091_13_gram5_right_eq : splitChild? row5091Orientation.signs box5091_13_gram4_left 0 0 6 7 (93674453798124) true = box5091_13_gram5_right := by decide +kernel

private def box5091_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram5_left.bind (run row5091Orientation.signs 8 0x7162763271326132213032103276213032b7b2767263321032b7b2767263213032b7b376))).map Grid.toRows)
private def box5091_13_gram6_run0 : Option (Grid 12) := box5091_13_gram6_run0Rows.map Grid.ofRows
private theorem box5091_13_gram6_run0_eq : (box5091_13_gram5_left.bind (run row5091Orientation.signs 8 0x7162763271326132213032103276213032b7b2767263321032b7b2767263213032b7b376)) = box5091_13_gram6_run0 := by decide +kernel

private def box5091_13_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram6_run0.bind (run row5091Orientation.signs 8 0x7162763271326132213032103276213032b7b276))).map Grid.toRows)
private def box5091_13_gram6_run8 : Option (Grid 12) := box5091_13_gram6_run8Rows.map Grid.ofRows
private theorem box5091_13_gram6_run8_eq : (box5091_13_gram6_run0.bind (run row5091Orientation.signs 8 0x7162763271326132213032103276213032b7b276)) = box5091_13_gram6_run8 := by decide +kernel

private def box5091_13_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram6_run8.bind (run row5091Orientation.signs 2 0x71627632))).map Grid.toRows)
private def box5091_13_gram6_run16 : Option (Grid 12) := box5091_13_gram6_run16Rows.map Grid.ofRows
private theorem box5091_13_gram6_run16_eq : (box5091_13_gram6_run8.bind (run row5091Orientation.signs 2 0x71627632)) = box5091_13_gram6_run16 := by decide +kernel

private theorem box5091_13_gram6_run : box5091_13_gram5_left.bind (run row5091Orientation.signs 18 0x7162763271326132213032103276213032b7b2767263321032b7b2767263213032b7b376) = box5091_13_gram6_run16 :=
  run_from_eq row5091Orientation.signs 8 10 0x7162763271326132213032103276213032b7b2767263321032b7b2767263213032b7b376 box5091_13_gram6_run0_eq (run_from_eq row5091Orientation.signs 8 2 0x7162763271326132213032103276213032b7b276 box5091_13_gram6_run8_eq (box5091_13_gram6_run16_eq))

def box5091_13_gram6 : Tree 12 := .close 18 0x7162763271326132213032103276213032b7b2767263321032b7b2767263213032b7b376
private theorem box5091_13_gram6_checked : box5091_13_gram6.checkToFrom row5091Orientation.signs (fun _ => false) box5091_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box5091_13_gram6_run (by decide +kernel)

private def box5091_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram5_right.bind (run row5091Orientation.signs 8 0x3210a38787b6213032105063b83221303210213032b7b3768276))).map Grid.toRows)
private def box5091_13_gram7_run0 : Option (Grid 12) := box5091_13_gram7_run0Rows.map Grid.ofRows
private theorem box5091_13_gram7_run0_eq : (box5091_13_gram5_right.bind (run row5091Orientation.signs 8 0x3210a38787b6213032105063b83221303210213032b7b3768276)) = box5091_13_gram7_run0 := by decide +kernel

private def box5091_13_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram7_run0.bind (run row5091Orientation.signs 5 0x3210a38787b621303210))).map Grid.toRows)
private def box5091_13_gram7_run8 : Option (Grid 12) := box5091_13_gram7_run8Rows.map Grid.ofRows
private theorem box5091_13_gram7_run8_eq : (box5091_13_gram7_run0.bind (run row5091Orientation.signs 5 0x3210a38787b621303210)) = box5091_13_gram7_run8 := by decide +kernel

private theorem box5091_13_gram7_run : box5091_13_gram5_right.bind (run row5091Orientation.signs 13 0x3210a38787b6213032105063b83221303210213032b7b3768276) = box5091_13_gram7_run8 :=
  run_from_eq row5091Orientation.signs 8 5 0x3210a38787b6213032105063b83221303210213032b7b3768276 box5091_13_gram7_run0_eq (box5091_13_gram7_run8_eq)

private def box5091_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_13_gram7_run8 0 0 5 6 (46956097090895) false).map Grid.toRows)
private def box5091_13_gram7_left : Option (Grid 12) := box5091_13_gram7_leftRows.map Grid.ofRows
private theorem box5091_13_gram7_left_eq : splitChild? row5091Orientation.signs box5091_13_gram7_run8 0 0 5 6 (46956097090895) false = box5091_13_gram7_left := by decide +kernel

private def box5091_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_13_gram7_run8 0 0 5 6 (46956097090895) true).map Grid.toRows)
private def box5091_13_gram7_right : Option (Grid 12) := box5091_13_gram7_rightRows.map Grid.ofRows
private theorem box5091_13_gram7_right_eq : splitChild? row5091Orientation.signs box5091_13_gram7_run8 0 0 5 6 (46956097090895) true = box5091_13_gram7_right := by decide +kernel

private def box5091_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram7_left.bind (run row5091Orientation.signs 4 0x506353769365b563))).map Grid.toRows)
private def box5091_13_gram8_run0 : Option (Grid 12) := box5091_13_gram8_run0Rows.map Grid.ofRows
private theorem box5091_13_gram8_run0_eq : (box5091_13_gram7_left.bind (run row5091Orientation.signs 4 0x506353769365b563)) = box5091_13_gram8_run0 := by decide +kernel

private theorem box5091_13_gram8_run : box5091_13_gram7_left.bind (run row5091Orientation.signs 4 0x506353769365b563) = box5091_13_gram8_run0 :=
  box5091_13_gram8_run0_eq

private def box5091_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_13_gram8_run0 0 0 6 7 (104006235740800) false).map Grid.toRows)
private def box5091_13_gram8_left : Option (Grid 12) := box5091_13_gram8_leftRows.map Grid.ofRows
private theorem box5091_13_gram8_left_eq : splitChild? row5091Orientation.signs box5091_13_gram8_run0 0 0 6 7 (104006235740800) false = box5091_13_gram8_left := by decide +kernel

private def box5091_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_13_gram8_run0 0 0 6 7 (104006235740800) true).map Grid.toRows)
private def box5091_13_gram8_right : Option (Grid 12) := box5091_13_gram8_rightRows.map Grid.ofRows
private theorem box5091_13_gram8_right_eq : splitChild? row5091Orientation.signs box5091_13_gram8_run0 0 0 6 7 (104006235740800) true = box5091_13_gram8_right := by decide +kernel

private def box5091_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram8_left.bind (run row5091Orientation.signs 4 0x3120327632b7b376))).map Grid.toRows)
private def box5091_13_gram9_run0 : Option (Grid 12) := box5091_13_gram9_run0Rows.map Grid.ofRows
private theorem box5091_13_gram9_run0_eq : (box5091_13_gram8_left.bind (run row5091Orientation.signs 4 0x3120327632b7b376)) = box5091_13_gram9_run0 := by decide +kernel

private theorem box5091_13_gram9_run : box5091_13_gram8_left.bind (run row5091Orientation.signs 4 0x3120327632b7b376) = box5091_13_gram9_run0 :=
  box5091_13_gram9_run0_eq

def box5091_13_gram9 : Tree 12 := .close 4 0x3120327632b7b376
private theorem box5091_13_gram9_checked : box5091_13_gram9.checkToFrom row5091Orientation.signs (fun _ => false) box5091_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box5091_13_gram9_run (by decide +kernel)

private def box5091_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram8_right.bind (run row5091Orientation.signs 8 0x53212130321051b991849853816261528532b13251322130321093ba53b783b6b2763276b56372638253b8322130512093b753b732b785a6b876b5768576b376b276a675))).map Grid.toRows)
private def box5091_13_gram10_run0 : Option (Grid 12) := box5091_13_gram10_run0Rows.map Grid.ofRows
private theorem box5091_13_gram10_run0_eq : (box5091_13_gram8_right.bind (run row5091Orientation.signs 8 0x53212130321051b991849853816261528532b13251322130321093ba53b783b6b2763276b56372638253b8322130512093b753b732b785a6b876b5768576b376b276a675)) = box5091_13_gram10_run0 := by decide +kernel

private def box5091_13_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram10_run0.bind (run row5091Orientation.signs 8 0x53212130321051b991849853816261528532b13251322130321093ba53b783b6b2763276b56372638253b8322130512093b753b7))).map Grid.toRows)
private def box5091_13_gram10_run8 : Option (Grid 12) := box5091_13_gram10_run8Rows.map Grid.ofRows
private theorem box5091_13_gram10_run8_eq : (box5091_13_gram10_run0.bind (run row5091Orientation.signs 8 0x53212130321051b991849853816261528532b13251322130321093ba53b783b6b2763276b56372638253b8322130512093b753b7)) = box5091_13_gram10_run8 := by decide +kernel

private def box5091_13_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram10_run8.bind (run row5091Orientation.signs 8 0x53212130321051b991849853816261528532b13251322130321093ba53b783b6b2763276))).map Grid.toRows)
private def box5091_13_gram10_run16 : Option (Grid 12) := box5091_13_gram10_run16Rows.map Grid.ofRows
private theorem box5091_13_gram10_run16_eq : (box5091_13_gram10_run8.bind (run row5091Orientation.signs 8 0x53212130321051b991849853816261528532b13251322130321093ba53b783b6b2763276)) = box5091_13_gram10_run16 := by decide +kernel

private def box5091_13_gram10_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram10_run16.bind (run row5091Orientation.signs 8 0x53212130321051b991849853816261528532b132))).map Grid.toRows)
private def box5091_13_gram10_run24 : Option (Grid 12) := box5091_13_gram10_run24Rows.map Grid.ofRows
private theorem box5091_13_gram10_run24_eq : (box5091_13_gram10_run16.bind (run row5091Orientation.signs 8 0x53212130321051b991849853816261528532b132)) = box5091_13_gram10_run24 := by decide +kernel

private def box5091_13_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram10_run24.bind (run row5091Orientation.signs 2 0x53212130))).map Grid.toRows)
private def box5091_13_gram10_run32 : Option (Grid 12) := box5091_13_gram10_run32Rows.map Grid.ofRows
private theorem box5091_13_gram10_run32_eq : (box5091_13_gram10_run24.bind (run row5091Orientation.signs 2 0x53212130)) = box5091_13_gram10_run32 := by decide +kernel

private theorem box5091_13_gram10_run : box5091_13_gram8_right.bind (run row5091Orientation.signs 34 0x53212130321051b991849853816261528532b13251322130321093ba53b783b6b2763276b56372638253b8322130512093b753b732b785a6b876b5768576b376b276a675) = box5091_13_gram10_run32 :=
  run_from_eq row5091Orientation.signs 8 26 0x53212130321051b991849853816261528532b13251322130321093ba53b783b6b2763276b56372638253b8322130512093b753b732b785a6b876b5768576b376b276a675 box5091_13_gram10_run0_eq (run_from_eq row5091Orientation.signs 8 18 0x53212130321051b991849853816261528532b13251322130321093ba53b783b6b2763276b56372638253b8322130512093b753b7 box5091_13_gram10_run8_eq (run_from_eq row5091Orientation.signs 8 10 0x53212130321051b991849853816261528532b13251322130321093ba53b783b6b2763276 box5091_13_gram10_run16_eq (run_from_eq row5091Orientation.signs 8 2 0x53212130321051b991849853816261528532b132 box5091_13_gram10_run24_eq (box5091_13_gram10_run32_eq))))

def box5091_13_gram10 : Tree 12 := .close 34 0x53212130321051b991849853816261528532b13251322130321093ba53b783b6b2763276b56372638253b8322130512093b753b732b785a6b876b5768576b376b276a675
private theorem box5091_13_gram10_checked : box5091_13_gram10.checkToFrom row5091Orientation.signs (fun _ => false) box5091_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box5091_13_gram10_run (by decide +kernel)

def box5091_13_gram8 : Tree 12 := .split 4 0x506353769365b563 6 7 (104006235740800) box5091_13_gram9 box5091_13_gram10
private theorem box5091_13_gram8_checked : box5091_13_gram8.checkToFrom row5091Orientation.signs (fun _ => false) box5091_13_gram7_left = true :=
  Tree.checkToFrom_split_eq box5091_13_gram8_run box5091_13_gram8_left_eq box5091_13_gram8_right_eq box5091_13_gram9_checked box5091_13_gram10_checked

private def box5091_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram7_right.bind (run row5091Orientation.signs 8 0xa075a065a0737063506360535062a05260325376a675a37553625062))).map Grid.toRows)
private def box5091_13_gram11_run0 : Option (Grid 12) := box5091_13_gram11_run0Rows.map Grid.ofRows
private theorem box5091_13_gram11_run0_eq : (box5091_13_gram7_right.bind (run row5091Orientation.signs 8 0xa075a065a0737063506360535062a05260325376a675a37553625062)) = box5091_13_gram11_run0 := by decide +kernel

private def box5091_13_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram11_run0.bind (run row5091Orientation.signs 6 0xa075a065a073706350636053))).map Grid.toRows)
private def box5091_13_gram11_run8 : Option (Grid 12) := box5091_13_gram11_run8Rows.map Grid.ofRows
private theorem box5091_13_gram11_run8_eq : (box5091_13_gram11_run0.bind (run row5091Orientation.signs 6 0xa075a065a073706350636053)) = box5091_13_gram11_run8 := by decide +kernel

private theorem box5091_13_gram11_run : box5091_13_gram7_right.bind (run row5091Orientation.signs 14 0xa075a065a0737063506360535062a05260325376a675a37553625062) = box5091_13_gram11_run8 :=
  run_from_eq row5091Orientation.signs 8 6 0xa075a065a0737063506360535062a05260325376a675a37553625062 box5091_13_gram11_run0_eq (box5091_13_gram11_run8_eq)

def box5091_13_gram11 : Tree 12 := .close 14 0xa075a065a0737063506360535062a05260325376a675a37553625062
private theorem box5091_13_gram11_checked : box5091_13_gram11.checkToFrom row5091Orientation.signs (fun _ => false) box5091_13_gram7_right = true :=
  Tree.checkToFrom_close_eq box5091_13_gram11_run (by decide +kernel)

def box5091_13_gram7 : Tree 12 := .split 13 0x3210a38787b6213032105063b83221303210213032b7b3768276 5 6 (46956097090895) box5091_13_gram8 box5091_13_gram11
private theorem box5091_13_gram7_checked : box5091_13_gram7.checkToFrom row5091Orientation.signs (fun _ => false) box5091_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box5091_13_gram7_run box5091_13_gram7_left_eq box5091_13_gram7_right_eq box5091_13_gram8_checked box5091_13_gram11_checked

def box5091_13_gram5 : Tree 12 := .split 0 0x0 6 7 (93674453798124) box5091_13_gram6 box5091_13_gram7
private theorem box5091_13_gram5_checked : box5091_13_gram5.checkToFrom row5091Orientation.signs (fun _ => false) box5091_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box5091_13_gram5_run box5091_13_gram5_left_eq box5091_13_gram5_right_eq box5091_13_gram6_checked box5091_13_gram7_checked

private def box5091_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram4_right.bind (run row5091Orientation.signs 2 0x42515162))).map Grid.toRows)
private def box5091_13_gram12_run0 : Option (Grid 12) := box5091_13_gram12_run0Rows.map Grid.ofRows
private theorem box5091_13_gram12_run0_eq : (box5091_13_gram4_right.bind (run row5091Orientation.signs 2 0x42515162)) = box5091_13_gram12_run0 := by decide +kernel

private theorem box5091_13_gram12_run : box5091_13_gram4_right.bind (run row5091Orientation.signs 2 0x42515162) = box5091_13_gram12_run0 :=
  box5091_13_gram12_run0_eq

private def box5091_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_13_gram12_run0 0 0 6 7 (93674453798124) false).map Grid.toRows)
private def box5091_13_gram12_left : Option (Grid 12) := box5091_13_gram12_leftRows.map Grid.ofRows
private theorem box5091_13_gram12_left_eq : splitChild? row5091Orientation.signs box5091_13_gram12_run0 0 0 6 7 (93674453798124) false = box5091_13_gram12_left := by decide +kernel

private def box5091_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_13_gram12_run0 0 0 6 7 (93674453798124) true).map Grid.toRows)
private def box5091_13_gram12_right : Option (Grid 12) := box5091_13_gram12_rightRows.map Grid.ofRows
private theorem box5091_13_gram12_right_eq : splitChild? row5091Orientation.signs box5091_13_gram12_run0 0 0 6 7 (93674453798124) true = box5091_13_gram12_right := by decide +kernel

private def box5091_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram12_left.bind (run row5091Orientation.signs 8 0x5341432121304210321032b7b27672635162403143216130213032b7b3766072))).map Grid.toRows)
private def box5091_13_gram13_run0 : Option (Grid 12) := box5091_13_gram13_run0Rows.map Grid.ofRows
private theorem box5091_13_gram13_run0_eq : (box5091_13_gram12_left.bind (run row5091Orientation.signs 8 0x5341432121304210321032b7b27672635162403143216130213032b7b3766072)) = box5091_13_gram13_run0 := by decide +kernel

private def box5091_13_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram13_run0.bind (run row5091Orientation.signs 8 0x5341432121304210321032b7b2767263))).map Grid.toRows)
private def box5091_13_gram13_run8 : Option (Grid 12) := box5091_13_gram13_run8Rows.map Grid.ofRows
private theorem box5091_13_gram13_run8_eq : (box5091_13_gram13_run0.bind (run row5091Orientation.signs 8 0x5341432121304210321032b7b2767263)) = box5091_13_gram13_run8 := by decide +kernel

private theorem box5091_13_gram13_run : box5091_13_gram12_left.bind (run row5091Orientation.signs 16 0x5341432121304210321032b7b27672635162403143216130213032b7b3766072) = box5091_13_gram13_run8 :=
  run_from_eq row5091Orientation.signs 8 8 0x5341432121304210321032b7b27672635162403143216130213032b7b3766072 box5091_13_gram13_run0_eq (box5091_13_gram13_run8_eq)

def box5091_13_gram13 : Tree 12 := .close 16 0x5341432121304210321032b7b27672635162403143216130213032b7b3766072
private theorem box5091_13_gram13_checked : box5091_13_gram13.checkToFrom row5091Orientation.signs (fun _ => false) box5091_13_gram12_left = true :=
  Tree.checkToFrom_close_eq box5091_13_gram13_run (by decide +kernel)

private def box5091_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram12_right.bind (run row5091Orientation.signs 8 0xa375a3b2534143213210a387a2655162213032b7b376a675))).map Grid.toRows)
private def box5091_13_gram14_run0 : Option (Grid 12) := box5091_13_gram14_run0Rows.map Grid.ofRows
private theorem box5091_13_gram14_run0_eq : (box5091_13_gram12_right.bind (run row5091Orientation.signs 8 0xa375a3b2534143213210a387a2655162213032b7b376a675)) = box5091_13_gram14_run0 := by decide +kernel

private def box5091_13_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram14_run0.bind (run row5091Orientation.signs 4 0xa375a3b253414321))).map Grid.toRows)
private def box5091_13_gram14_run8 : Option (Grid 12) := box5091_13_gram14_run8Rows.map Grid.ofRows
private theorem box5091_13_gram14_run8_eq : (box5091_13_gram14_run0.bind (run row5091Orientation.signs 4 0xa375a3b253414321)) = box5091_13_gram14_run8 := by decide +kernel

private theorem box5091_13_gram14_run : box5091_13_gram12_right.bind (run row5091Orientation.signs 12 0xa375a3b2534143213210a387a2655162213032b7b376a675) = box5091_13_gram14_run8 :=
  run_from_eq row5091Orientation.signs 8 4 0xa375a3b2534143213210a387a2655162213032b7b376a675 box5091_13_gram14_run0_eq (box5091_13_gram14_run8_eq)

def box5091_13_gram14 : Tree 12 := .close 12 0xa375a3b2534143213210a387a2655162213032b7b376a675
private theorem box5091_13_gram14_checked : box5091_13_gram14.checkToFrom row5091Orientation.signs (fun _ => false) box5091_13_gram12_right = true :=
  Tree.checkToFrom_close_eq box5091_13_gram14_run (by decide +kernel)

def box5091_13_gram12 : Tree 12 := .split 2 0x42515162 6 7 (93674453798124) box5091_13_gram13 box5091_13_gram14
private theorem box5091_13_gram12_checked : box5091_13_gram12.checkToFrom row5091Orientation.signs (fun _ => false) box5091_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box5091_13_gram12_run box5091_13_gram12_left_eq box5091_13_gram12_right_eq box5091_13_gram13_checked box5091_13_gram14_checked

def box5091_13_gram4 : Tree 12 := .split 0 0x0 5 6 (66229902079463) box5091_13_gram5 box5091_13_gram12
private theorem box5091_13_gram4_checked : box5091_13_gram4.checkToFrom row5091Orientation.signs (fun _ => false) box5091_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box5091_13_gram4_run box5091_13_gram4_left_eq box5091_13_gram4_right_eq box5091_13_gram5_checked box5091_13_gram12_checked

def box5091_13_gram2 : Tree 12 := .split 0 0x0 6 7 (73010889912772) box5091_13_gram3 box5091_13_gram4
private theorem box5091_13_gram2_checked : box5091_13_gram2.checkToFrom row5091Orientation.signs (fun _ => false) box5091_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box5091_13_gram2_run box5091_13_gram2_left_eq box5091_13_gram2_right_eq box5091_13_gram3_checked box5091_13_gram4_checked

private def box5091_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram1_right.bind (run row5091Orientation.signs 6 0x504140314350541051625062))).map Grid.toRows)
private def box5091_13_gram15_run0 : Option (Grid 12) := box5091_13_gram15_run0Rows.map Grid.ofRows
private theorem box5091_13_gram15_run0_eq : (box5091_13_gram1_right.bind (run row5091Orientation.signs 6 0x504140314350541051625062)) = box5091_13_gram15_run0 := by decide +kernel

private theorem box5091_13_gram15_run : box5091_13_gram1_right.bind (run row5091Orientation.signs 6 0x504140314350541051625062) = box5091_13_gram15_run0 :=
  box5091_13_gram15_run0_eq

def box5091_13_gram15 : Tree 12 := .close 6 0x504140314350541051625062
private theorem box5091_13_gram15_checked : box5091_13_gram15.checkToFrom row5091Orientation.signs (fun _ => false) box5091_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box5091_13_gram15_run (by decide +kernel)

def box5091_13_gram1 : Tree 12 := .split 20 0x32106032426121303210326121303210326121303210326121303210326121303210326121303210 5 6 (104777512056598) box5091_13_gram2 box5091_13_gram15
private theorem box5091_13_gram1_checked : box5091_13_gram1.checkToFrom row5091Orientation.signs (fun _ => false) box5091_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box5091_13_gram1_run box5091_13_gram1_left_eq box5091_13_gram1_right_eq box5091_13_gram2_checked box5091_13_gram15_checked

private def box5091_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram0_right.bind (run row5091Orientation.signs 8 0x32106032213032103261213032103261213032103261213032103261213085a765728762326121303210))).map Grid.toRows)
private def box5091_13_gram16_run0 : Option (Grid 12) := box5091_13_gram16_run0Rows.map Grid.ofRows
private theorem box5091_13_gram16_run0_eq : (box5091_13_gram0_right.bind (run row5091Orientation.signs 8 0x32106032213032103261213032103261213032103261213032103261213085a765728762326121303210)) = box5091_13_gram16_run0 := by decide +kernel

private def box5091_13_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram16_run0.bind (run row5091Orientation.signs 8 0x3210603221303210326121303210326121303210326121303210))).map Grid.toRows)
private def box5091_13_gram16_run8 : Option (Grid 12) := box5091_13_gram16_run8Rows.map Grid.ofRows
private theorem box5091_13_gram16_run8_eq : (box5091_13_gram16_run0.bind (run row5091Orientation.signs 8 0x3210603221303210326121303210326121303210326121303210)) = box5091_13_gram16_run8 := by decide +kernel

private def box5091_13_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram16_run8.bind (run row5091Orientation.signs 5 0x32106032213032103261))).map Grid.toRows)
private def box5091_13_gram16_run16 : Option (Grid 12) := box5091_13_gram16_run16Rows.map Grid.ofRows
private theorem box5091_13_gram16_run16_eq : (box5091_13_gram16_run8.bind (run row5091Orientation.signs 5 0x32106032213032103261)) = box5091_13_gram16_run16 := by decide +kernel

private theorem box5091_13_gram16_run : box5091_13_gram0_right.bind (run row5091Orientation.signs 21 0x32106032213032103261213032103261213032103261213032103261213085a765728762326121303210) = box5091_13_gram16_run16 :=
  run_from_eq row5091Orientation.signs 8 13 0x32106032213032103261213032103261213032103261213032103261213085a765728762326121303210 box5091_13_gram16_run0_eq (run_from_eq row5091Orientation.signs 8 5 0x3210603221303210326121303210326121303210326121303210 box5091_13_gram16_run8_eq (box5091_13_gram16_run16_eq))

private def box5091_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_13_gram16_run16 0 0 5 6 (80019559138825) false).map Grid.toRows)
private def box5091_13_gram16_left : Option (Grid 12) := box5091_13_gram16_leftRows.map Grid.ofRows
private theorem box5091_13_gram16_left_eq : splitChild? row5091Orientation.signs box5091_13_gram16_run16 0 0 5 6 (80019559138825) false = box5091_13_gram16_left := by decide +kernel

private def box5091_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_13_gram16_run16 0 0 5 6 (80019559138825) true).map Grid.toRows)
private def box5091_13_gram16_right : Option (Grid 12) := box5091_13_gram16_rightRows.map Grid.ofRows
private theorem box5091_13_gram16_right_eq : splitChild? row5091Orientation.signs box5091_13_gram16_run16 0 0 5 6 (80019559138825) true = box5091_13_gram16_right := by decide +kernel

private def box5091_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram16_left.bind (run row5091Orientation.signs 3 0x706376a5a675))).map Grid.toRows)
private def box5091_13_gram17_run0 : Option (Grid 12) := box5091_13_gram17_run0Rows.map Grid.ofRows
private theorem box5091_13_gram17_run0_eq : (box5091_13_gram16_left.bind (run row5091Orientation.signs 3 0x706376a5a675)) = box5091_13_gram17_run0 := by decide +kernel

private theorem box5091_13_gram17_run : box5091_13_gram16_left.bind (run row5091Orientation.signs 3 0x706376a5a675) = box5091_13_gram17_run0 :=
  box5091_13_gram17_run0_eq

private def box5091_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_13_gram17_run0 0 0 5 6 (53850925620576) false).map Grid.toRows)
private def box5091_13_gram17_left : Option (Grid 12) := box5091_13_gram17_leftRows.map Grid.ofRows
private theorem box5091_13_gram17_left_eq : splitChild? row5091Orientation.signs box5091_13_gram17_run0 0 0 5 6 (53850925620576) false = box5091_13_gram17_left := by decide +kernel

private def box5091_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_13_gram17_run0 0 0 5 6 (53850925620576) true).map Grid.toRows)
private def box5091_13_gram17_right : Option (Grid 12) := box5091_13_gram17_rightRows.map Grid.ofRows
private theorem box5091_13_gram17_right_eq : splitChild? row5091Orientation.signs box5091_13_gram17_run0 0 0 5 6 (53850925620576) true = box5091_13_gram17_right := by decide +kernel

private def box5091_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram17_left.bind (run row5091Orientation.signs 5 0xa483a36576a5a6759365))).map Grid.toRows)
private def box5091_13_gram18_run0 : Option (Grid 12) := box5091_13_gram18_run0Rows.map Grid.ofRows
private theorem box5091_13_gram18_run0_eq : (box5091_13_gram17_left.bind (run row5091Orientation.signs 5 0xa483a36576a5a6759365)) = box5091_13_gram18_run0 := by decide +kernel

private theorem box5091_13_gram18_run : box5091_13_gram17_left.bind (run row5091Orientation.signs 5 0xa483a36576a5a6759365) = box5091_13_gram18_run0 :=
  box5091_13_gram18_run0_eq

private def box5091_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_13_gram18_run0 0 0 6 7 (135212105737178) false).map Grid.toRows)
private def box5091_13_gram18_left : Option (Grid 12) := box5091_13_gram18_leftRows.map Grid.ofRows
private theorem box5091_13_gram18_left_eq : splitChild? row5091Orientation.signs box5091_13_gram18_run0 0 0 6 7 (135212105737178) false = box5091_13_gram18_left := by decide +kernel

private def box5091_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_13_gram18_run0 0 0 6 7 (135212105737178) true).map Grid.toRows)
private def box5091_13_gram18_right : Option (Grid 12) := box5091_13_gram18_rightRows.map Grid.ofRows
private theorem box5091_13_gram18_right_eq : splitChild? row5091Orientation.signs box5091_13_gram18_run0 0 0 6 7 (135212105737178) true = box5091_13_gram18_right := by decide +kernel

private def box5091_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram18_left.bind (run row5091Orientation.signs 8 0xb5a3a2b3a38787b6b286b83285a787b6b286b832b876b3768276))).map Grid.toRows)
private def box5091_13_gram19_run0 : Option (Grid 12) := box5091_13_gram19_run0Rows.map Grid.ofRows
private theorem box5091_13_gram19_run0_eq : (box5091_13_gram18_left.bind (run row5091Orientation.signs 8 0xb5a3a2b3a38787b6b286b83285a787b6b286b832b876b3768276)) = box5091_13_gram19_run0 := by decide +kernel

private def box5091_13_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram19_run0.bind (run row5091Orientation.signs 5 0xb5a3a2b3a38787b6b286))).map Grid.toRows)
private def box5091_13_gram19_run8 : Option (Grid 12) := box5091_13_gram19_run8Rows.map Grid.ofRows
private theorem box5091_13_gram19_run8_eq : (box5091_13_gram19_run0.bind (run row5091Orientation.signs 5 0xb5a3a2b3a38787b6b286)) = box5091_13_gram19_run8 := by decide +kernel

private theorem box5091_13_gram19_run : box5091_13_gram18_left.bind (run row5091Orientation.signs 13 0xb5a3a2b3a38787b6b286b83285a787b6b286b832b876b3768276) = box5091_13_gram19_run8 :=
  run_from_eq row5091Orientation.signs 8 5 0xb5a3a2b3a38787b6b286b83285a787b6b286b832b876b3768276 box5091_13_gram19_run0_eq (box5091_13_gram19_run8_eq)

private def box5091_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_13_gram19_run8 0 0 5 6 (40766608861452) false).map Grid.toRows)
private def box5091_13_gram19_left : Option (Grid 12) := box5091_13_gram19_leftRows.map Grid.ofRows
private theorem box5091_13_gram19_left_eq : splitChild? row5091Orientation.signs box5091_13_gram19_run8 0 0 5 6 (40766608861452) false = box5091_13_gram19_left := by decide +kernel

private def box5091_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_13_gram19_run8 0 0 5 6 (40766608861452) true).map Grid.toRows)
private def box5091_13_gram19_right : Option (Grid 12) := box5091_13_gram19_rightRows.map Grid.ofRows
private theorem box5091_13_gram19_right_eq : splitChild? row5091Orientation.signs box5091_13_gram19_run8 0 0 5 6 (40766608861452) true = box5091_13_gram19_right := by decide +kernel

private def box5091_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram19_left.bind (run row5091Orientation.signs 8 0x8162b8323210b286827672a55063a253213032104253b8322130a265326553b7b576a6759365))).map Grid.toRows)
private def box5091_13_gram20_run0 : Option (Grid 12) := box5091_13_gram20_run0Rows.map Grid.ofRows
private theorem box5091_13_gram20_run0_eq : (box5091_13_gram19_left.bind (run row5091Orientation.signs 8 0x8162b8323210b286827672a55063a253213032104253b8322130a265326553b7b576a6759365)) = box5091_13_gram20_run0 := by decide +kernel

private def box5091_13_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram20_run0.bind (run row5091Orientation.signs 8 0x8162b8323210b286827672a55063a253213032104253))).map Grid.toRows)
private def box5091_13_gram20_run8 : Option (Grid 12) := box5091_13_gram20_run8Rows.map Grid.ofRows
private theorem box5091_13_gram20_run8_eq : (box5091_13_gram20_run0.bind (run row5091Orientation.signs 8 0x8162b8323210b286827672a55063a253213032104253)) = box5091_13_gram20_run8 := by decide +kernel

private def box5091_13_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram20_run8.bind (run row5091Orientation.signs 3 0x8162b8323210))).map Grid.toRows)
private def box5091_13_gram20_run16 : Option (Grid 12) := box5091_13_gram20_run16Rows.map Grid.ofRows
private theorem box5091_13_gram20_run16_eq : (box5091_13_gram20_run8.bind (run row5091Orientation.signs 3 0x8162b8323210)) = box5091_13_gram20_run16 := by decide +kernel

private theorem box5091_13_gram20_run : box5091_13_gram19_left.bind (run row5091Orientation.signs 19 0x8162b8323210b286827672a55063a253213032104253b8322130a265326553b7b576a6759365) = box5091_13_gram20_run16 :=
  run_from_eq row5091Orientation.signs 8 11 0x8162b8323210b286827672a55063a253213032104253b8322130a265326553b7b576a6759365 box5091_13_gram20_run0_eq (run_from_eq row5091Orientation.signs 8 3 0x8162b8323210b286827672a55063a253213032104253 box5091_13_gram20_run8_eq (box5091_13_gram20_run16_eq))

private def box5091_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_13_gram20_run16 0 0 6 7 (124775061710327) false).map Grid.toRows)
private def box5091_13_gram20_left : Option (Grid 12) := box5091_13_gram20_leftRows.map Grid.ofRows
private theorem box5091_13_gram20_left_eq : splitChild? row5091Orientation.signs box5091_13_gram20_run16 0 0 6 7 (124775061710327) false = box5091_13_gram20_left := by decide +kernel

private def box5091_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_13_gram20_run16 0 0 6 7 (124775061710327) true).map Grid.toRows)
private def box5091_13_gram20_right : Option (Grid 12) := box5091_13_gram20_rightRows.map Grid.ofRows
private theorem box5091_13_gram20_right_eq : splitChild? row5091Orientation.signs box5091_13_gram20_run16 0 0 6 7 (124775061710327) true = box5091_13_gram20_right := by decide +kernel

private def box5091_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram20_left.bind (run row5091Orientation.signs 8 0x51b99184b56398535362816261528532b13251322130321053b732b783b6b286b56382536153b83285325132213093ba93b753b732b783b685a6b286b876b576b3768276a6755120))).map Grid.toRows)
private def box5091_13_gram21_run0 : Option (Grid 12) := box5091_13_gram21_run0Rows.map Grid.ofRows
private theorem box5091_13_gram21_run0_eq : (box5091_13_gram20_left.bind (run row5091Orientation.signs 8 0x51b99184b56398535362816261528532b13251322130321053b732b783b6b286b56382536153b83285325132213093ba93b753b732b783b685a6b286b876b576b3768276a6755120)) = box5091_13_gram21_run0 := by decide +kernel

private def box5091_13_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram21_run0.bind (run row5091Orientation.signs 8 0x51b99184b56398535362816261528532b13251322130321053b732b783b6b286b56382536153b83285325132213093ba93b753b732b783b6))).map Grid.toRows)
private def box5091_13_gram21_run8 : Option (Grid 12) := box5091_13_gram21_run8Rows.map Grid.ofRows
private theorem box5091_13_gram21_run8_eq : (box5091_13_gram21_run0.bind (run row5091Orientation.signs 8 0x51b99184b56398535362816261528532b13251322130321053b732b783b6b286b56382536153b83285325132213093ba93b753b732b783b6)) = box5091_13_gram21_run8 := by decide +kernel

private def box5091_13_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram21_run8.bind (run row5091Orientation.signs 8 0x51b99184b56398535362816261528532b13251322130321053b732b783b6b286b56382536153b832))).map Grid.toRows)
private def box5091_13_gram21_run16 : Option (Grid 12) := box5091_13_gram21_run16Rows.map Grid.ofRows
private theorem box5091_13_gram21_run16_eq : (box5091_13_gram21_run8.bind (run row5091Orientation.signs 8 0x51b99184b56398535362816261528532b13251322130321053b732b783b6b286b56382536153b832)) = box5091_13_gram21_run16 := by decide +kernel

private def box5091_13_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram21_run16.bind (run row5091Orientation.signs 8 0x51b99184b56398535362816261528532b132513221303210))).map Grid.toRows)
private def box5091_13_gram21_run24 : Option (Grid 12) := box5091_13_gram21_run24Rows.map Grid.ofRows
private theorem box5091_13_gram21_run24_eq : (box5091_13_gram21_run16.bind (run row5091Orientation.signs 8 0x51b99184b56398535362816261528532b132513221303210)) = box5091_13_gram21_run24 := by decide +kernel

private def box5091_13_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram21_run24.bind (run row5091Orientation.signs 4 0x51b99184b5639853))).map Grid.toRows)
private def box5091_13_gram21_run32 : Option (Grid 12) := box5091_13_gram21_run32Rows.map Grid.ofRows
private theorem box5091_13_gram21_run32_eq : (box5091_13_gram21_run24.bind (run row5091Orientation.signs 4 0x51b99184b5639853)) = box5091_13_gram21_run32 := by decide +kernel

private theorem box5091_13_gram21_run : box5091_13_gram20_left.bind (run row5091Orientation.signs 36 0x51b99184b56398535362816261528532b13251322130321053b732b783b6b286b56382536153b83285325132213093ba93b753b732b783b685a6b286b876b576b3768276a6755120) = box5091_13_gram21_run32 :=
  run_from_eq row5091Orientation.signs 8 28 0x51b99184b56398535362816261528532b13251322130321053b732b783b6b286b56382536153b83285325132213093ba93b753b732b783b685a6b286b876b576b3768276a6755120 box5091_13_gram21_run0_eq (run_from_eq row5091Orientation.signs 8 20 0x51b99184b56398535362816261528532b13251322130321053b732b783b6b286b56382536153b83285325132213093ba93b753b732b783b6 box5091_13_gram21_run8_eq (run_from_eq row5091Orientation.signs 8 12 0x51b99184b56398535362816261528532b13251322130321053b732b783b6b286b56382536153b832 box5091_13_gram21_run16_eq (run_from_eq row5091Orientation.signs 8 4 0x51b99184b56398535362816261528532b132513221303210 box5091_13_gram21_run24_eq (box5091_13_gram21_run32_eq))))

def box5091_13_gram21 : Tree 12 := .close 36 0x51b99184b56398535362816261528532b13251322130321053b732b783b6b286b56382536153b83285325132213093ba93b753b732b783b685a6b286b876b576b3768276a6755120
private theorem box5091_13_gram21_checked : box5091_13_gram21.checkToFrom row5091Orientation.signs (fun _ => false) box5091_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box5091_13_gram21_run (by decide +kernel)

private def box5091_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram20_right.bind (run row5091Orientation.signs 8 0x83424351825142513251854181302130321054b951b94287328783b6b87672a591848074b483748370639853a253825381438372817280726052b83287328532b13271325132603250324031432142702130321032b7a3874287b286827687a572a58365a26574837063a253b832853260324031213093ba93b753b7a38787b683b632b6b286b876b5768576b3768276a6757465438171305120))).map Grid.toRows)
private def box5091_13_gram22_run0 : Option (Grid 12) := box5091_13_gram22_run0Rows.map Grid.ofRows
private theorem box5091_13_gram22_run0_eq : (box5091_13_gram20_right.bind (run row5091Orientation.signs 8 0x83424351825142513251854181302130321054b951b94287328783b6b87672a591848074b483748370639853a253825381438372817280726052b83287328532b13271325132603250324031432142702130321032b7a3874287b286827687a572a58365a26574837063a253b832853260324031213093ba93b753b7a38787b683b632b6b286b876b5768576b3768276a6757465438171305120)) = box5091_13_gram22_run0 := by decide +kernel

private def box5091_13_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram22_run0.bind (run row5091Orientation.signs 8 0x83424351825142513251854181302130321054b951b94287328783b6b87672a591848074b483748370639853a253825381438372817280726052b83287328532b13271325132603250324031432142702130321032b7a3874287b286827687a572a58365a26574837063a253b832853260324031213093ba93b753b7a38787b683b632b6b286b876b576))).map Grid.toRows)
private def box5091_13_gram22_run8 : Option (Grid 12) := box5091_13_gram22_run8Rows.map Grid.ofRows
private theorem box5091_13_gram22_run8_eq : (box5091_13_gram22_run0.bind (run row5091Orientation.signs 8 0x83424351825142513251854181302130321054b951b94287328783b6b87672a591848074b483748370639853a253825381438372817280726052b83287328532b13271325132603250324031432142702130321032b7a3874287b286827687a572a58365a26574837063a253b832853260324031213093ba93b753b7a38787b683b632b6b286b876b576)) = box5091_13_gram22_run8 := by decide +kernel

private def box5091_13_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram22_run8.bind (run row5091Orientation.signs 8 0x83424351825142513251854181302130321054b951b94287328783b6b87672a591848074b483748370639853a253825381438372817280726052b83287328532b13271325132603250324031432142702130321032b7a3874287b286827687a572a58365a26574837063a253b832853260324031213093ba93b7))).map Grid.toRows)
private def box5091_13_gram22_run16 : Option (Grid 12) := box5091_13_gram22_run16Rows.map Grid.ofRows
private theorem box5091_13_gram22_run16_eq : (box5091_13_gram22_run8.bind (run row5091Orientation.signs 8 0x83424351825142513251854181302130321054b951b94287328783b6b87672a591848074b483748370639853a253825381438372817280726052b83287328532b13271325132603250324031432142702130321032b7a3874287b286827687a572a58365a26574837063a253b832853260324031213093ba93b7)) = box5091_13_gram22_run16 := by decide +kernel

private def box5091_13_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram22_run16.bind (run row5091Orientation.signs 8 0x83424351825142513251854181302130321054b951b94287328783b6b87672a591848074b483748370639853a253825381438372817280726052b83287328532b13271325132603250324031432142702130321032b7a3874287b286827687a572a58365a26574837063))).map Grid.toRows)
private def box5091_13_gram22_run24 : Option (Grid 12) := box5091_13_gram22_run24Rows.map Grid.ofRows
private theorem box5091_13_gram22_run24_eq : (box5091_13_gram22_run16.bind (run row5091Orientation.signs 8 0x83424351825142513251854181302130321054b951b94287328783b6b87672a591848074b483748370639853a253825381438372817280726052b83287328532b13271325132603250324031432142702130321032b7a3874287b286827687a572a58365a26574837063)) = box5091_13_gram22_run24 := by decide +kernel

private def box5091_13_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram22_run24.bind (run row5091Orientation.signs 8 0x83424351825142513251854181302130321054b951b94287328783b6b87672a591848074b483748370639853a253825381438372817280726052b83287328532b13271325132603250324031432142702130321032b7a3874287))).map Grid.toRows)
private def box5091_13_gram22_run32 : Option (Grid 12) := box5091_13_gram22_run32Rows.map Grid.ofRows
private theorem box5091_13_gram22_run32_eq : (box5091_13_gram22_run24.bind (run row5091Orientation.signs 8 0x83424351825142513251854181302130321054b951b94287328783b6b87672a591848074b483748370639853a253825381438372817280726052b83287328532b13271325132603250324031432142702130321032b7a3874287)) = box5091_13_gram22_run32 := by decide +kernel

private def box5091_13_gram22_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram22_run32.bind (run row5091Orientation.signs 8 0x83424351825142513251854181302130321054b951b94287328783b6b87672a591848074b483748370639853a253825381438372817280726052b83287328532b1327132513260325032))).map Grid.toRows)
private def box5091_13_gram22_run40 : Option (Grid 12) := box5091_13_gram22_run40Rows.map Grid.ofRows
private theorem box5091_13_gram22_run40_eq : (box5091_13_gram22_run32.bind (run row5091Orientation.signs 8 0x83424351825142513251854181302130321054b951b94287328783b6b87672a591848074b483748370639853a253825381438372817280726052b83287328532b1327132513260325032)) = box5091_13_gram22_run40 := by decide +kernel

private def box5091_13_gram22_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram22_run40.bind (run row5091Orientation.signs 8 0x83424351825142513251854181302130321054b951b94287328783b6b87672a591848074b483748370639853a253825381438372817280726052))).map Grid.toRows)
private def box5091_13_gram22_run48 : Option (Grid 12) := box5091_13_gram22_run48Rows.map Grid.ofRows
private theorem box5091_13_gram22_run48_eq : (box5091_13_gram22_run40.bind (run row5091Orientation.signs 8 0x83424351825142513251854181302130321054b951b94287328783b6b87672a591848074b483748370639853a253825381438372817280726052)) = box5091_13_gram22_run48 := by decide +kernel

private def box5091_13_gram22_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram22_run48.bind (run row5091Orientation.signs 8 0x83424351825142513251854181302130321054b951b94287328783b6b87672a591848074b48374837063))).map Grid.toRows)
private def box5091_13_gram22_run56 : Option (Grid 12) := box5091_13_gram22_run56Rows.map Grid.ofRows
private theorem box5091_13_gram22_run56_eq : (box5091_13_gram22_run48.bind (run row5091Orientation.signs 8 0x83424351825142513251854181302130321054b951b94287328783b6b87672a591848074b48374837063)) = box5091_13_gram22_run56 := by decide +kernel

private def box5091_13_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram22_run56.bind (run row5091Orientation.signs 8 0x83424351825142513251854181302130321054b951b942873287))).map Grid.toRows)
private def box5091_13_gram22_run64 : Option (Grid 12) := box5091_13_gram22_run64Rows.map Grid.ofRows
private theorem box5091_13_gram22_run64_eq : (box5091_13_gram22_run56.bind (run row5091Orientation.signs 8 0x83424351825142513251854181302130321054b951b942873287)) = box5091_13_gram22_run64 := by decide +kernel

private def box5091_13_gram22_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram22_run64.bind (run row5091Orientation.signs 5 0x83424351825142513251))).map Grid.toRows)
private def box5091_13_gram22_run72 : Option (Grid 12) := box5091_13_gram22_run72Rows.map Grid.ofRows
private theorem box5091_13_gram22_run72_eq : (box5091_13_gram22_run64.bind (run row5091Orientation.signs 5 0x83424351825142513251)) = box5091_13_gram22_run72 := by decide +kernel

private theorem box5091_13_gram22_run : box5091_13_gram20_right.bind (run row5091Orientation.signs 77 0x83424351825142513251854181302130321054b951b94287328783b6b87672a591848074b483748370639853a253825381438372817280726052b83287328532b13271325132603250324031432142702130321032b7a3874287b286827687a572a58365a26574837063a253b832853260324031213093ba93b753b7a38787b683b632b6b286b876b5768576b3768276a6757465438171305120) = box5091_13_gram22_run72 :=
  run_from_eq row5091Orientation.signs 8 69 0x83424351825142513251854181302130321054b951b94287328783b6b87672a591848074b483748370639853a253825381438372817280726052b83287328532b13271325132603250324031432142702130321032b7a3874287b286827687a572a58365a26574837063a253b832853260324031213093ba93b753b7a38787b683b632b6b286b876b5768576b3768276a6757465438171305120 box5091_13_gram22_run0_eq (run_from_eq row5091Orientation.signs 8 61 0x83424351825142513251854181302130321054b951b94287328783b6b87672a591848074b483748370639853a253825381438372817280726052b83287328532b13271325132603250324031432142702130321032b7a3874287b286827687a572a58365a26574837063a253b832853260324031213093ba93b753b7a38787b683b632b6b286b876b576 box5091_13_gram22_run8_eq (run_from_eq row5091Orientation.signs 8 53 0x83424351825142513251854181302130321054b951b94287328783b6b87672a591848074b483748370639853a253825381438372817280726052b83287328532b13271325132603250324031432142702130321032b7a3874287b286827687a572a58365a26574837063a253b832853260324031213093ba93b7 box5091_13_gram22_run16_eq (run_from_eq row5091Orientation.signs 8 45 0x83424351825142513251854181302130321054b951b94287328783b6b87672a591848074b483748370639853a253825381438372817280726052b83287328532b13271325132603250324031432142702130321032b7a3874287b286827687a572a58365a26574837063 box5091_13_gram22_run24_eq (run_from_eq row5091Orientation.signs 8 37 0x83424351825142513251854181302130321054b951b94287328783b6b87672a591848074b483748370639853a253825381438372817280726052b83287328532b13271325132603250324031432142702130321032b7a3874287 box5091_13_gram22_run32_eq (run_from_eq row5091Orientation.signs 8 29 0x83424351825142513251854181302130321054b951b94287328783b6b87672a591848074b483748370639853a253825381438372817280726052b83287328532b1327132513260325032 box5091_13_gram22_run40_eq (run_from_eq row5091Orientation.signs 8 21 0x83424351825142513251854181302130321054b951b94287328783b6b87672a591848074b483748370639853a253825381438372817280726052 box5091_13_gram22_run48_eq (run_from_eq row5091Orientation.signs 8 13 0x83424351825142513251854181302130321054b951b94287328783b6b87672a591848074b48374837063 box5091_13_gram22_run56_eq (run_from_eq row5091Orientation.signs 8 5 0x83424351825142513251854181302130321054b951b942873287 box5091_13_gram22_run64_eq (box5091_13_gram22_run72_eq)))))))))

def box5091_13_gram22 : Tree 12 := .close 77 0x83424351825142513251854181302130321054b951b94287328783b6b87672a591848074b483748370639853a253825381438372817280726052b83287328532b13271325132603250324031432142702130321032b7a3874287b286827687a572a58365a26574837063a253b832853260324031213093ba93b753b7a38787b683b632b6b286b876b5768576b3768276a6757465438171305120
private theorem box5091_13_gram22_checked : box5091_13_gram22.checkToFrom row5091Orientation.signs (fun _ => false) box5091_13_gram20_right = true :=
  Tree.checkToFrom_close_eq box5091_13_gram22_run (by decide +kernel)

def box5091_13_gram20 : Tree 12 := .split 19 0x8162b8323210b286827672a55063a253213032104253b8322130a265326553b7b576a6759365 6 7 (124775061710327) box5091_13_gram21 box5091_13_gram22
private theorem box5091_13_gram20_checked : box5091_13_gram20.checkToFrom row5091Orientation.signs (fun _ => false) box5091_13_gram19_left = true :=
  Tree.checkToFrom_split_eq box5091_13_gram20_run box5091_13_gram20_left_eq box5091_13_gram20_right_eq box5091_13_gram21_checked box5091_13_gram22_checked

private def box5091_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram19_right.bind (run row5091Orientation.signs 8 0x53a6a375a3b2536253b7a387b57632a5a6758765a2655362))).map Grid.toRows)
private def box5091_13_gram23_run0 : Option (Grid 12) := box5091_13_gram23_run0Rows.map Grid.ofRows
private theorem box5091_13_gram23_run0_eq : (box5091_13_gram19_right.bind (run row5091Orientation.signs 8 0x53a6a375a3b2536253b7a387b57632a5a6758765a2655362)) = box5091_13_gram23_run0 := by decide +kernel

private def box5091_13_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram23_run0.bind (run row5091Orientation.signs 4 0x53a6a375a3b25362))).map Grid.toRows)
private def box5091_13_gram23_run8 : Option (Grid 12) := box5091_13_gram23_run8Rows.map Grid.ofRows
private theorem box5091_13_gram23_run8_eq : (box5091_13_gram23_run0.bind (run row5091Orientation.signs 4 0x53a6a375a3b25362)) = box5091_13_gram23_run8 := by decide +kernel

private theorem box5091_13_gram23_run : box5091_13_gram19_right.bind (run row5091Orientation.signs 12 0x53a6a375a3b2536253b7a387b57632a5a6758765a2655362) = box5091_13_gram23_run8 :=
  run_from_eq row5091Orientation.signs 8 4 0x53a6a375a3b2536253b7a387b57632a5a6758765a2655362 box5091_13_gram23_run0_eq (box5091_13_gram23_run8_eq)

def box5091_13_gram23 : Tree 12 := .close 12 0x53a6a375a3b2536253b7a387b57632a5a6758765a2655362
private theorem box5091_13_gram23_checked : box5091_13_gram23.checkToFrom row5091Orientation.signs (fun _ => false) box5091_13_gram19_right = true :=
  Tree.checkToFrom_close_eq box5091_13_gram23_run (by decide +kernel)

def box5091_13_gram19 : Tree 12 := .split 13 0xb5a3a2b3a38787b6b286b83285a787b6b286b832b876b3768276 5 6 (40766608861452) box5091_13_gram20 box5091_13_gram23
private theorem box5091_13_gram19_checked : box5091_13_gram19.checkToFrom row5091Orientation.signs (fun _ => false) box5091_13_gram18_left = true :=
  Tree.checkToFrom_split_eq box5091_13_gram19_run box5091_13_gram19_left_eq box5091_13_gram19_right_eq box5091_13_gram20_checked box5091_13_gram23_checked

private def box5091_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram18_right.bind (run row5091Orientation.signs 8 0x4095908550945493548390834083984380438372807250628732853260324031432142702130321093ba53a7a387428732b6b28687a572a5a9757465a365a2b39783b8324031432142702130321093ba85a753a76487a387428783b632b6b28687a57465a365a265b8329021213042a893b785a732b6b8768576b376a2768276a675976570638762))).map Grid.toRows)
private def box5091_13_gram24_run0 : Option (Grid 12) := box5091_13_gram24_run0Rows.map Grid.ofRows
private theorem box5091_13_gram24_run0_eq : (box5091_13_gram18_right.bind (run row5091Orientation.signs 8 0x4095908550945493548390834083984380438372807250628732853260324031432142702130321093ba53a7a387428732b6b28687a572a5a9757465a365a2b39783b8324031432142702130321093ba85a753a76487a387428783b632b6b28687a57465a365a265b8329021213042a893b785a732b6b8768576b376a2768276a675976570638762)) = box5091_13_gram24_run0 := by decide +kernel

private def box5091_13_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram24_run0.bind (run row5091Orientation.signs 8 0x4095908550945493548390834083984380438372807250628732853260324031432142702130321093ba53a7a387428732b6b28687a572a5a9757465a365a2b39783b8324031432142702130321093ba85a753a76487a387428783b632b6b28687a57465a365a265b8329021213042a893b785a732b6b876))).map Grid.toRows)
private def box5091_13_gram24_run8 : Option (Grid 12) := box5091_13_gram24_run8Rows.map Grid.ofRows
private theorem box5091_13_gram24_run8_eq : (box5091_13_gram24_run0.bind (run row5091Orientation.signs 8 0x4095908550945493548390834083984380438372807250628732853260324031432142702130321093ba53a7a387428732b6b28687a572a5a9757465a365a2b39783b8324031432142702130321093ba85a753a76487a387428783b632b6b28687a57465a365a265b8329021213042a893b785a732b6b876)) = box5091_13_gram24_run8 := by decide +kernel

private def box5091_13_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram24_run8.bind (run row5091Orientation.signs 8 0x4095908550945493548390834083984380438372807250628732853260324031432142702130321093ba53a7a387428732b6b28687a572a5a9757465a365a2b39783b8324031432142702130321093ba85a753a76487a387428783b632b6b28687a57465a365a265))).map Grid.toRows)
private def box5091_13_gram24_run16 : Option (Grid 12) := box5091_13_gram24_run16Rows.map Grid.ofRows
private theorem box5091_13_gram24_run16_eq : (box5091_13_gram24_run8.bind (run row5091Orientation.signs 8 0x4095908550945493548390834083984380438372807250628732853260324031432142702130321093ba53a7a387428732b6b28687a572a5a9757465a365a2b39783b8324031432142702130321093ba85a753a76487a387428783b632b6b28687a57465a365a265)) = box5091_13_gram24_run16 := by decide +kernel

private def box5091_13_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram24_run16.bind (run row5091Orientation.signs 8 0x4095908550945493548390834083984380438372807250628732853260324031432142702130321093ba53a7a387428732b6b28687a572a5a9757465a365a2b39783b8324031432142702130321093ba85a753a76487a387))).map Grid.toRows)
private def box5091_13_gram24_run24 : Option (Grid 12) := box5091_13_gram24_run24Rows.map Grid.ofRows
private theorem box5091_13_gram24_run24_eq : (box5091_13_gram24_run16.bind (run row5091Orientation.signs 8 0x4095908550945493548390834083984380438372807250628732853260324031432142702130321093ba53a7a387428732b6b28687a572a5a9757465a365a2b39783b8324031432142702130321093ba85a753a76487a387)) = box5091_13_gram24_run24 := by decide +kernel

private def box5091_13_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram24_run24.bind (run row5091Orientation.signs 8 0x4095908550945493548390834083984380438372807250628732853260324031432142702130321093ba53a7a387428732b6b28687a572a5a9757465a365a2b39783b83240314321))).map Grid.toRows)
private def box5091_13_gram24_run32 : Option (Grid 12) := box5091_13_gram24_run32Rows.map Grid.ofRows
private theorem box5091_13_gram24_run32_eq : (box5091_13_gram24_run24.bind (run row5091Orientation.signs 8 0x4095908550945493548390834083984380438372807250628732853260324031432142702130321093ba53a7a387428732b6b28687a572a5a9757465a365a2b39783b83240314321)) = box5091_13_gram24_run32 := by decide +kernel

private def box5091_13_gram24_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram24_run32.bind (run row5091Orientation.signs 8 0x4095908550945493548390834083984380438372807250628732853260324031432142702130321093ba53a7a387428732b6b28687a572a5))).map Grid.toRows)
private def box5091_13_gram24_run40 : Option (Grid 12) := box5091_13_gram24_run40Rows.map Grid.ofRows
private theorem box5091_13_gram24_run40_eq : (box5091_13_gram24_run32.bind (run row5091Orientation.signs 8 0x4095908550945493548390834083984380438372807250628732853260324031432142702130321093ba53a7a387428732b6b28687a572a5)) = box5091_13_gram24_run40 := by decide +kernel

private def box5091_13_gram24_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram24_run40.bind (run row5091Orientation.signs 8 0x40959085509454935483908340839843804383728072506287328532603240314321427021303210))).map Grid.toRows)
private def box5091_13_gram24_run48 : Option (Grid 12) := box5091_13_gram24_run48Rows.map Grid.ofRows
private theorem box5091_13_gram24_run48_eq : (box5091_13_gram24_run40.bind (run row5091Orientation.signs 8 0x40959085509454935483908340839843804383728072506287328532603240314321427021303210)) = box5091_13_gram24_run48 := by decide +kernel

private def box5091_13_gram24_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram24_run48.bind (run row5091Orientation.signs 8 0x409590855094549354839083408398438043837280725062))).map Grid.toRows)
private def box5091_13_gram24_run56 : Option (Grid 12) := box5091_13_gram24_run56Rows.map Grid.ofRows
private theorem box5091_13_gram24_run56_eq : (box5091_13_gram24_run48.bind (run row5091Orientation.signs 8 0x409590855094549354839083408398438043837280725062)) = box5091_13_gram24_run56 := by decide +kernel

private def box5091_13_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram24_run56.bind (run row5091Orientation.signs 4 0x4095908550945493))).map Grid.toRows)
private def box5091_13_gram24_run64 : Option (Grid 12) := box5091_13_gram24_run64Rows.map Grid.ofRows
private theorem box5091_13_gram24_run64_eq : (box5091_13_gram24_run56.bind (run row5091Orientation.signs 4 0x4095908550945493)) = box5091_13_gram24_run64 := by decide +kernel

private theorem box5091_13_gram24_run : box5091_13_gram18_right.bind (run row5091Orientation.signs 68 0x4095908550945493548390834083984380438372807250628732853260324031432142702130321093ba53a7a387428732b6b28687a572a5a9757465a365a2b39783b8324031432142702130321093ba85a753a76487a387428783b632b6b28687a57465a365a265b8329021213042a893b785a732b6b8768576b376a2768276a675976570638762) = box5091_13_gram24_run64 :=
  run_from_eq row5091Orientation.signs 8 60 0x4095908550945493548390834083984380438372807250628732853260324031432142702130321093ba53a7a387428732b6b28687a572a5a9757465a365a2b39783b8324031432142702130321093ba85a753a76487a387428783b632b6b28687a57465a365a265b8329021213042a893b785a732b6b8768576b376a2768276a675976570638762 box5091_13_gram24_run0_eq (run_from_eq row5091Orientation.signs 8 52 0x4095908550945493548390834083984380438372807250628732853260324031432142702130321093ba53a7a387428732b6b28687a572a5a9757465a365a2b39783b8324031432142702130321093ba85a753a76487a387428783b632b6b28687a57465a365a265b8329021213042a893b785a732b6b876 box5091_13_gram24_run8_eq (run_from_eq row5091Orientation.signs 8 44 0x4095908550945493548390834083984380438372807250628732853260324031432142702130321093ba53a7a387428732b6b28687a572a5a9757465a365a2b39783b8324031432142702130321093ba85a753a76487a387428783b632b6b28687a57465a365a265 box5091_13_gram24_run16_eq (run_from_eq row5091Orientation.signs 8 36 0x4095908550945493548390834083984380438372807250628732853260324031432142702130321093ba53a7a387428732b6b28687a572a5a9757465a365a2b39783b8324031432142702130321093ba85a753a76487a387 box5091_13_gram24_run24_eq (run_from_eq row5091Orientation.signs 8 28 0x4095908550945493548390834083984380438372807250628732853260324031432142702130321093ba53a7a387428732b6b28687a572a5a9757465a365a2b39783b83240314321 box5091_13_gram24_run32_eq (run_from_eq row5091Orientation.signs 8 20 0x4095908550945493548390834083984380438372807250628732853260324031432142702130321093ba53a7a387428732b6b28687a572a5 box5091_13_gram24_run40_eq (run_from_eq row5091Orientation.signs 8 12 0x40959085509454935483908340839843804383728072506287328532603240314321427021303210 box5091_13_gram24_run48_eq (run_from_eq row5091Orientation.signs 8 4 0x409590855094549354839083408398438043837280725062 box5091_13_gram24_run56_eq (box5091_13_gram24_run64_eq))))))))

def box5091_13_gram24 : Tree 12 := .close 68 0x4095908550945493548390834083984380438372807250628732853260324031432142702130321093ba53a7a387428732b6b28687a572a5a9757465a365a2b39783b8324031432142702130321093ba85a753a76487a387428783b632b6b28687a57465a365a265b8329021213042a893b785a732b6b8768576b376a2768276a675976570638762
private theorem box5091_13_gram24_checked : box5091_13_gram24.checkToFrom row5091Orientation.signs (fun _ => false) box5091_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box5091_13_gram24_run (by decide +kernel)

def box5091_13_gram18 : Tree 12 := .split 5 0xa483a36576a5a6759365 6 7 (135212105737178) box5091_13_gram19 box5091_13_gram24
private theorem box5091_13_gram18_checked : box5091_13_gram18.checkToFrom row5091Orientation.signs (fun _ => false) box5091_13_gram17_left = true :=
  Tree.checkToFrom_split_eq box5091_13_gram18_run box5091_13_gram18_left_eq box5091_13_gram18_right_eq box5091_13_gram19_checked box5091_13_gram24_checked

private def box5091_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram17_right.bind (run row5091Orientation.signs 8 0xa075a073706350626052603232ba50a7a38787a5a075a265a073a06285a7a3878576b37676a5a6758765a2655062))).map Grid.toRows)
private def box5091_13_gram25_run0 : Option (Grid 12) := box5091_13_gram25_run0Rows.map Grid.ofRows
private theorem box5091_13_gram25_run0_eq : (box5091_13_gram17_right.bind (run row5091Orientation.signs 8 0xa075a073706350626052603232ba50a7a38787a5a075a265a073a06285a7a3878576b37676a5a6758765a2655062)) = box5091_13_gram25_run0 := by decide +kernel

private def box5091_13_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram25_run0.bind (run row5091Orientation.signs 8 0xa075a073706350626052603232ba50a7a38787a5a075a265a073a06285a7))).map Grid.toRows)
private def box5091_13_gram25_run8 : Option (Grid 12) := box5091_13_gram25_run8Rows.map Grid.ofRows
private theorem box5091_13_gram25_run8_eq : (box5091_13_gram25_run0.bind (run row5091Orientation.signs 8 0xa075a073706350626052603232ba50a7a38787a5a075a265a073a06285a7)) = box5091_13_gram25_run8 := by decide +kernel

private def box5091_13_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram25_run8.bind (run row5091Orientation.signs 7 0xa075a073706350626052603232ba))).map Grid.toRows)
private def box5091_13_gram25_run16 : Option (Grid 12) := box5091_13_gram25_run16Rows.map Grid.ofRows
private theorem box5091_13_gram25_run16_eq : (box5091_13_gram25_run8.bind (run row5091Orientation.signs 7 0xa075a073706350626052603232ba)) = box5091_13_gram25_run16 := by decide +kernel

private theorem box5091_13_gram25_run : box5091_13_gram17_right.bind (run row5091Orientation.signs 23 0xa075a073706350626052603232ba50a7a38787a5a075a265a073a06285a7a3878576b37676a5a6758765a2655062) = box5091_13_gram25_run16 :=
  run_from_eq row5091Orientation.signs 8 15 0xa075a073706350626052603232ba50a7a38787a5a075a265a073a06285a7a3878576b37676a5a6758765a2655062 box5091_13_gram25_run0_eq (run_from_eq row5091Orientation.signs 8 7 0xa075a073706350626052603232ba50a7a38787a5a075a265a073a06285a7 box5091_13_gram25_run8_eq (box5091_13_gram25_run16_eq))

def box5091_13_gram25 : Tree 12 := .close 23 0xa075a073706350626052603232ba50a7a38787a5a075a265a073a06285a7a3878576b37676a5a6758765a2655062
private theorem box5091_13_gram25_checked : box5091_13_gram25.checkToFrom row5091Orientation.signs (fun _ => false) box5091_13_gram17_right = true :=
  Tree.checkToFrom_close_eq box5091_13_gram25_run (by decide +kernel)

def box5091_13_gram17 : Tree 12 := .split 3 0x706376a5a675 5 6 (53850925620576) box5091_13_gram18 box5091_13_gram25
private theorem box5091_13_gram17_checked : box5091_13_gram17.checkToFrom row5091Orientation.signs (fun _ => false) box5091_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box5091_13_gram17_run box5091_13_gram17_left_eq box5091_13_gram17_right_eq box5091_13_gram18_checked box5091_13_gram25_checked

private def box5091_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_13_gram16_right.bind (run row5091Orientation.signs 3 0x85a785768765))).map Grid.toRows)
private def box5091_13_gram26_run0 : Option (Grid 12) := box5091_13_gram26_run0Rows.map Grid.ofRows
private theorem box5091_13_gram26_run0_eq : (box5091_13_gram16_right.bind (run row5091Orientation.signs 3 0x85a785768765)) = box5091_13_gram26_run0 := by decide +kernel

private theorem box5091_13_gram26_run : box5091_13_gram16_right.bind (run row5091Orientation.signs 3 0x85a785768765) = box5091_13_gram26_run0 :=
  box5091_13_gram26_run0_eq

def box5091_13_gram26 : Tree 12 := .close 3 0x85a785768765
private theorem box5091_13_gram26_checked : box5091_13_gram26.checkToFrom row5091Orientation.signs (fun _ => false) box5091_13_gram16_right = true :=
  Tree.checkToFrom_close_eq box5091_13_gram26_run (by decide +kernel)

def box5091_13_gram16 : Tree 12 := .split 21 0x32106032213032103261213032103261213032103261213032103261213085a765728762326121303210 5 6 (80019559138825) box5091_13_gram17 box5091_13_gram26
private theorem box5091_13_gram16_checked : box5091_13_gram16.checkToFrom row5091Orientation.signs (fun _ => false) box5091_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box5091_13_gram16_run box5091_13_gram16_left_eq box5091_13_gram16_right_eq box5091_13_gram17_checked box5091_13_gram26_checked

def box5091_13_gram0 : Tree 12 := .split 9 0x326140317483516365724381213051203210 6 7 (114338017683476) box5091_13_gram1 box5091_13_gram16
private theorem box5091_13_gram0_checked : box5091_13_gram0.checkToFrom row5091Orientation.signs (fun _ => false) box5091_13_start = true :=
  Tree.checkToFrom_split_eq box5091_13_gram0_run box5091_13_gram0_left_eq box5091_13_gram0_right_eq box5091_13_gram1_checked box5091_13_gram16_checked

def box5091_13 : CoherenceTree 12 := .box box5091_13_gram0

theorem box5091_13_checked : box5091_13.withAngles row5091Pattern row5091Orientation.signs row5091Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5091Pattern) (s := row5091Orientation.signs) (cuts := row5091Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box5091_13_gram0)
    box5091_13_start_eq box5091_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
