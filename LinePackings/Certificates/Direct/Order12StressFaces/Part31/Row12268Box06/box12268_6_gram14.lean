module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box06.Bounds

/-! # Gram checks for row 12268 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12268_6_gram14_run : box12268_6_gram2_right.bind (run row12268Orientation.signs 0 0x0) = box12268_6_gram2_right :=
  run_from_zero row12268Orientation.signs 0 box12268_6_gram2_right

private def box12268_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_6_gram2_right 0 0 6 8 (-66641564686245) false).map Grid.toRows)
private def box12268_6_gram14_left : Option (Grid 12) := box12268_6_gram14_leftRows.map Grid.ofRows
private theorem box12268_6_gram14_left_eq : splitChild? row12268Orientation.signs box12268_6_gram2_right 0 0 6 8 (-66641564686245) false = box12268_6_gram14_left := by decide +kernel

private def box12268_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_6_gram2_right 0 0 6 8 (-66641564686245) true).map Grid.toRows)
private def box12268_6_gram14_right : Option (Grid 12) := box12268_6_gram14_rightRows.map Grid.ofRows
private theorem box12268_6_gram14_right_eq : splitChild? row12268Orientation.signs box12268_6_gram2_right 0 0 6 8 (-66641564686245) true = box12268_6_gram14_right := by decide +kernel

private theorem box12268_6_gram15_run : box12268_6_gram14_left.bind (run row12268Orientation.signs 0 0x0) = box12268_6_gram14_left :=
  run_from_zero row12268Orientation.signs 0 box12268_6_gram14_left

private def box12268_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_6_gram14_left 0 0 6 11 (-66641564686245) false).map Grid.toRows)
private def box12268_6_gram15_left : Option (Grid 12) := box12268_6_gram15_leftRows.map Grid.ofRows
private theorem box12268_6_gram15_left_eq : splitChild? row12268Orientation.signs box12268_6_gram14_left 0 0 6 11 (-66641564686245) false = box12268_6_gram15_left := by decide +kernel

private def box12268_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_6_gram14_left 0 0 6 11 (-66641564686245) true).map Grid.toRows)
private def box12268_6_gram15_right : Option (Grid 12) := box12268_6_gram15_rightRows.map Grid.ofRows
private theorem box12268_6_gram15_right_eq : splitChild? row12268Orientation.signs box12268_6_gram14_left 0 0 6 11 (-66641564686245) true = box12268_6_gram15_right := by decide +kernel

private def box12268_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_6_gram15_left.bind (run row12268Orientation.signs 2 0xa7b6b386))).map Grid.toRows)
private def box12268_6_gram16_run0 : Option (Grid 12) := box12268_6_gram16_run0Rows.map Grid.ofRows
private theorem box12268_6_gram16_run0_eq : (box12268_6_gram15_left.bind (run row12268Orientation.signs 2 0xa7b6b386)) = box12268_6_gram16_run0 := by decide +kernel

private theorem box12268_6_gram16_run : box12268_6_gram15_left.bind (run row12268Orientation.signs 2 0xa7b6b386) = box12268_6_gram16_run0 :=
  box12268_6_gram16_run0_eq

private def box12268_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_6_gram16_run0 0 0 6 8 (-89930292986378) false).map Grid.toRows)
private def box12268_6_gram16_left : Option (Grid 12) := box12268_6_gram16_leftRows.map Grid.ofRows
private theorem box12268_6_gram16_left_eq : splitChild? row12268Orientation.signs box12268_6_gram16_run0 0 0 6 8 (-89930292986378) false = box12268_6_gram16_left := by decide +kernel

private def box12268_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_6_gram16_run0 0 0 6 8 (-89930292986378) true).map Grid.toRows)
private def box12268_6_gram16_right : Option (Grid 12) := box12268_6_gram16_rightRows.map Grid.ofRows
private theorem box12268_6_gram16_right_eq : splitChild? row12268Orientation.signs box12268_6_gram16_run0 0 0 6 8 (-89930292986378) true = box12268_6_gram16_right := by decide +kernel

private def box12268_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_6_gram16_left.bind (run row12268Orientation.signs 32 0xa1b7b19791a4b183a183a9b2b1a281a2a132a3212130321032b8928682b5b285a194a9b291b22130321032b8928682b5b285213032b882b5b285b183b1738173a3b782b687a6b386))).map Grid.toRows)
private def box12268_6_gram17_run0 : Option (Grid 12) := box12268_6_gram17_run0Rows.map Grid.ofRows
private theorem box12268_6_gram17_run0_eq : (box12268_6_gram16_left.bind (run row12268Orientation.signs 32 0xa1b7b19791a4b183a183a9b2b1a281a2a132a3212130321032b8928682b5b285a194a9b291b22130321032b8928682b5b285213032b882b5b285b183b1738173a3b782b687a6b386)) = box12268_6_gram17_run0 := by decide +kernel

private def box12268_6_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_6_gram17_run0.bind (run row12268Orientation.signs 4 0xa1b7b19791a4b183))).map Grid.toRows)
private def box12268_6_gram17_run32 : Option (Grid 12) := box12268_6_gram17_run32Rows.map Grid.ofRows
private theorem box12268_6_gram17_run32_eq : (box12268_6_gram17_run0.bind (run row12268Orientation.signs 4 0xa1b7b19791a4b183)) = box12268_6_gram17_run32 := by decide +kernel

private theorem box12268_6_gram17_run : box12268_6_gram16_left.bind (run row12268Orientation.signs 36 0xa1b7b19791a4b183a183a9b2b1a281a2a132a3212130321032b8928682b5b285a194a9b291b22130321032b8928682b5b285213032b882b5b285b183b1738173a3b782b687a6b386) = box12268_6_gram17_run32 :=
  run_from_eq row12268Orientation.signs 32 4 0xa1b7b19791a4b183a183a9b2b1a281a2a132a3212130321032b8928682b5b285a194a9b291b22130321032b8928682b5b285213032b882b5b285b183b1738173a3b782b687a6b386 box12268_6_gram17_run0_eq (box12268_6_gram17_run32_eq)

def box12268_6_gram17 : Tree 12 := .close 36 0xa1b7b19791a4b183a183a9b2b1a281a2a132a3212130321032b8928682b5b285a194a9b291b22130321032b8928682b5b285213032b882b5b285b183b1738173a3b782b687a6b386
private theorem box12268_6_gram17_checked : box12268_6_gram17.checkToFrom row12268Orientation.signs (fun _ => false) box12268_6_gram16_left = true :=
  Tree.checkToFrom_close_eq box12268_6_gram17_run (by decide +kernel)

private def box12268_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_6_gram16_right.bind (run row12268Orientation.signs 6 0xb296928682b5b296a3869286))).map Grid.toRows)
private def box12268_6_gram18_run0 : Option (Grid 12) := box12268_6_gram18_run0Rows.map Grid.ofRows
private theorem box12268_6_gram18_run0_eq : (box12268_6_gram16_right.bind (run row12268Orientation.signs 6 0xb296928682b5b296a3869286)) = box12268_6_gram18_run0 := by decide +kernel

private theorem box12268_6_gram18_run : box12268_6_gram16_right.bind (run row12268Orientation.signs 6 0xb296928682b5b296a3869286) = box12268_6_gram18_run0 :=
  box12268_6_gram18_run0_eq

private def box12268_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_6_gram18_run0 0 0 6 11 (-89930292986378) false).map Grid.toRows)
private def box12268_6_gram18_left : Option (Grid 12) := box12268_6_gram18_leftRows.map Grid.ofRows
private theorem box12268_6_gram18_left_eq : splitChild? row12268Orientation.signs box12268_6_gram18_run0 0 0 6 11 (-89930292986378) false = box12268_6_gram18_left := by decide +kernel

private def box12268_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_6_gram18_run0 0 0 6 11 (-89930292986378) true).map Grid.toRows)
private def box12268_6_gram18_right : Option (Grid 12) := box12268_6_gram18_rightRows.map Grid.ofRows
private theorem box12268_6_gram18_right_eq : splitChild? row12268Orientation.signs box12268_6_gram18_run0 0 0 6 11 (-89930292986378) true = box12268_6_gram18_right := by decide +kernel

private def box12268_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_6_gram18_left.bind (run row12268Orientation.signs 32 0xb1a7b19797a6b1a6a986b186a17691a461a4a194b183a9b291b2b1a281a2a13261322130321032b8928682b5b285a194a9b291b2213032b8928682b5b285b183b1738173617364b9a3b763b7a7b687b692b682b6b38682b5))).map Grid.toRows)
private def box12268_6_gram19_run0 : Option (Grid 12) := box12268_6_gram19_run0Rows.map Grid.ofRows
private theorem box12268_6_gram19_run0_eq : (box12268_6_gram18_left.bind (run row12268Orientation.signs 32 0xb1a7b19797a6b1a6a986b186a17691a461a4a194b183a9b291b2b1a281a2a13261322130321032b8928682b5b285a194a9b291b2213032b8928682b5b285b183b1738173617364b9a3b763b7a7b687b692b682b6b38682b5)) = box12268_6_gram19_run0 := by decide +kernel

private def box12268_6_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_6_gram19_run0.bind (run row12268Orientation.signs 12 0xb1a7b19797a6b1a6a986b186a17691a461a4a194b183a9b2))).map Grid.toRows)
private def box12268_6_gram19_run32 : Option (Grid 12) := box12268_6_gram19_run32Rows.map Grid.ofRows
private theorem box12268_6_gram19_run32_eq : (box12268_6_gram19_run0.bind (run row12268Orientation.signs 12 0xb1a7b19797a6b1a6a986b186a17691a461a4a194b183a9b2)) = box12268_6_gram19_run32 := by decide +kernel

private theorem box12268_6_gram19_run : box12268_6_gram18_left.bind (run row12268Orientation.signs 44 0xb1a7b19797a6b1a6a986b186a17691a461a4a194b183a9b291b2b1a281a2a13261322130321032b8928682b5b285a194a9b291b2213032b8928682b5b285b183b1738173617364b9a3b763b7a7b687b692b682b6b38682b5) = box12268_6_gram19_run32 :=
  run_from_eq row12268Orientation.signs 32 12 0xb1a7b19797a6b1a6a986b186a17691a461a4a194b183a9b291b2b1a281a2a13261322130321032b8928682b5b285a194a9b291b2213032b8928682b5b285b183b1738173617364b9a3b763b7a7b687b692b682b6b38682b5 box12268_6_gram19_run0_eq (box12268_6_gram19_run32_eq)

def box12268_6_gram19 : Tree 12 := .close 44 0xb1a7b19797a6b1a6a986b186a17691a461a4a194b183a9b291b2b1a281a2a13261322130321032b8928682b5b285a194a9b291b2213032b8928682b5b285b183b1738173617364b9a3b763b7a7b687b692b682b6b38682b5
private theorem box12268_6_gram19_checked : box12268_6_gram19.checkToFrom row12268Orientation.signs (fun _ => false) box12268_6_gram18_left = true :=
  Tree.checkToFrom_close_eq box12268_6_gram19_run (by decide +kernel)

private def box12268_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_6_gram18_right.bind (run row12268Orientation.signs 4 0xa9b7a3b7a7b672b6))).map Grid.toRows)
private def box12268_6_gram20_run0 : Option (Grid 12) := box12268_6_gram20_run0Rows.map Grid.ofRows
private theorem box12268_6_gram20_run0_eq : (box12268_6_gram18_right.bind (run row12268Orientation.signs 4 0xa9b7a3b7a7b672b6)) = box12268_6_gram20_run0 := by decide +kernel

private theorem box12268_6_gram20_run : box12268_6_gram18_right.bind (run row12268Orientation.signs 4 0xa9b7a3b7a7b672b6) = box12268_6_gram20_run0 :=
  box12268_6_gram20_run0_eq

private def box12268_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_6_gram20_run0 0 0 6 8 (-78285928836312) false).map Grid.toRows)
private def box12268_6_gram20_left : Option (Grid 12) := box12268_6_gram20_leftRows.map Grid.ofRows
private theorem box12268_6_gram20_left_eq : splitChild? row12268Orientation.signs box12268_6_gram20_run0 0 0 6 8 (-78285928836312) false = box12268_6_gram20_left := by decide +kernel

private def box12268_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_6_gram20_run0 0 0 6 8 (-78285928836312) true).map Grid.toRows)
private def box12268_6_gram20_right : Option (Grid 12) := box12268_6_gram20_rightRows.map Grid.ofRows
private theorem box12268_6_gram20_right_eq : splitChild? row12268Orientation.signs box12268_6_gram20_run0 0 0 6 8 (-78285928836312) true = box12268_6_gram20_right := by decide +kernel

private def box12268_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_6_gram20_left.bind (run row12268Orientation.signs 28 0x97212130321032a82197826591a46532a1322130321032a821977296a9869286826591a465b8a3b763b7a9b6a8b697a6b986a986b386a386))).map Grid.toRows)
private def box12268_6_gram21_run0 : Option (Grid 12) := box12268_6_gram21_run0Rows.map Grid.ofRows
private theorem box12268_6_gram21_run0_eq : (box12268_6_gram20_left.bind (run row12268Orientation.signs 28 0x97212130321032a82197826591a46532a1322130321032a821977296a9869286826591a465b8a3b763b7a9b6a8b697a6b986a986b386a386)) = box12268_6_gram21_run0 := by decide +kernel

private theorem box12268_6_gram21_run : box12268_6_gram20_left.bind (run row12268Orientation.signs 28 0x97212130321032a82197826591a46532a1322130321032a821977296a9869286826591a465b8a3b763b7a9b6a8b697a6b986a986b386a386) = box12268_6_gram21_run0 :=
  box12268_6_gram21_run0_eq

def box12268_6_gram21 : Tree 12 := .close 28 0x97212130321032a82197826591a46532a1322130321032a821977296a9869286826591a465b8a3b763b7a9b6a8b697a6b986a986b386a386
private theorem box12268_6_gram21_checked : box12268_6_gram21.checkToFrom row12268Orientation.signs (fun _ => false) box12268_6_gram20_left = true :=
  Tree.checkToFrom_close_eq box12268_6_gram21_run (by decide +kernel)

private def box12268_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_6_gram20_right.bind (run row12268Orientation.signs 19 0xa19491a29172a1322130321032a821977296a9869286826591a4a19465b8a8b697a6a986a386))).map Grid.toRows)
private def box12268_6_gram22_run0 : Option (Grid 12) := box12268_6_gram22_run0Rows.map Grid.ofRows
private theorem box12268_6_gram22_run0_eq : (box12268_6_gram20_right.bind (run row12268Orientation.signs 19 0xa19491a29172a1322130321032a821977296a9869286826591a4a19465b8a8b697a6a986a386)) = box12268_6_gram22_run0 := by decide +kernel

private theorem box12268_6_gram22_run : box12268_6_gram20_right.bind (run row12268Orientation.signs 19 0xa19491a29172a1322130321032a821977296a9869286826591a4a19465b8a8b697a6a986a386) = box12268_6_gram22_run0 :=
  box12268_6_gram22_run0_eq

def box12268_6_gram22 : Tree 12 := .close 19 0xa19491a29172a1322130321032a821977296a9869286826591a4a19465b8a8b697a6a986a386
private theorem box12268_6_gram22_checked : box12268_6_gram22.checkToFrom row12268Orientation.signs (fun _ => false) box12268_6_gram20_right = true :=
  Tree.checkToFrom_close_eq box12268_6_gram22_run (by decide +kernel)

def box12268_6_gram20 : Tree 12 := .split 4 0xa9b7a3b7a7b672b6 6 8 (-78285928836312) box12268_6_gram21 box12268_6_gram22
private theorem box12268_6_gram20_checked : box12268_6_gram20.checkToFrom row12268Orientation.signs (fun _ => false) box12268_6_gram18_right = true :=
  Tree.checkToFrom_split_eq box12268_6_gram20_run box12268_6_gram20_left_eq box12268_6_gram20_right_eq box12268_6_gram21_checked box12268_6_gram22_checked

def box12268_6_gram18 : Tree 12 := .split 6 0xb296928682b5b296a3869286 6 11 (-89930292986378) box12268_6_gram19 box12268_6_gram20
private theorem box12268_6_gram18_checked : box12268_6_gram18.checkToFrom row12268Orientation.signs (fun _ => false) box12268_6_gram16_right = true :=
  Tree.checkToFrom_split_eq box12268_6_gram18_run box12268_6_gram18_left_eq box12268_6_gram18_right_eq box12268_6_gram19_checked box12268_6_gram20_checked

def box12268_6_gram16 : Tree 12 := .split 2 0xa7b6b386 6 8 (-89930292986378) box12268_6_gram17 box12268_6_gram18
private theorem box12268_6_gram16_checked : box12268_6_gram16.checkToFrom row12268Orientation.signs (fun _ => false) box12268_6_gram15_left = true :=
  Tree.checkToFrom_split_eq box12268_6_gram16_run box12268_6_gram16_left_eq box12268_6_gram16_right_eq box12268_6_gram17_checked box12268_6_gram18_checked

private def box12268_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_6_gram15_right.bind (run row12268Orientation.signs 32 0x321032a82197a2b692b682b5b28591a482a3927121303210a3b7a1972197a9b6a8b6a7b692b672b697a67296928682b5b2a591a4a1838173a3b7b6a7a9b6a8b6a7b687b6a5b697a6b386b6a7a9b6a7b665b8b6a7a7b6a9b7b6a7a7b6))).map Grid.toRows)
private def box12268_6_gram23_run0 : Option (Grid 12) := box12268_6_gram23_run0Rows.map Grid.ofRows
private theorem box12268_6_gram23_run0_eq : (box12268_6_gram15_right.bind (run row12268Orientation.signs 32 0x321032a82197a2b692b682b5b28591a482a3927121303210a3b7a1972197a9b6a8b6a7b692b672b697a67296928682b5b2a591a4a1838173a3b7b6a7a9b6a8b6a7b687b6a5b697a6b386b6a7a9b6a7b665b8b6a7a7b6a9b7b6a7a7b6)) = box12268_6_gram23_run0 := by decide +kernel

private def box12268_6_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_6_gram23_run0.bind (run row12268Orientation.signs 14 0x321032a82197a2b692b682b5b28591a482a3927121303210a3b7a197))).map Grid.toRows)
private def box12268_6_gram23_run32 : Option (Grid 12) := box12268_6_gram23_run32Rows.map Grid.ofRows
private theorem box12268_6_gram23_run32_eq : (box12268_6_gram23_run0.bind (run row12268Orientation.signs 14 0x321032a82197a2b692b682b5b28591a482a3927121303210a3b7a197)) = box12268_6_gram23_run32 := by decide +kernel

private theorem box12268_6_gram23_run : box12268_6_gram15_right.bind (run row12268Orientation.signs 46 0x321032a82197a2b692b682b5b28591a482a3927121303210a3b7a1972197a9b6a8b6a7b692b672b697a67296928682b5b2a591a4a1838173a3b7b6a7a9b6a8b6a7b687b6a5b697a6b386b6a7a9b6a7b665b8b6a7a7b6a9b7b6a7a7b6) = box12268_6_gram23_run32 :=
  run_from_eq row12268Orientation.signs 32 14 0x321032a82197a2b692b682b5b28591a482a3927121303210a3b7a1972197a9b6a8b6a7b692b672b697a67296928682b5b2a591a4a1838173a3b7b6a7a9b6a8b6a7b687b6a5b697a6b386b6a7a9b6a7b665b8b6a7a7b6a9b7b6a7a7b6 box12268_6_gram23_run0_eq (box12268_6_gram23_run32_eq)

def box12268_6_gram23 : Tree 12 := .close 46 0x321032a82197a2b692b682b5b28591a482a3927121303210a3b7a1972197a9b6a8b6a7b692b672b697a67296928682b5b2a591a4a1838173a3b7b6a7a9b6a8b6a7b687b6a5b697a6b386b6a7a9b6a7b665b8b6a7a7b6a9b7b6a7a7b6
private theorem box12268_6_gram23_checked : box12268_6_gram23.checkToFrom row12268Orientation.signs (fun _ => false) box12268_6_gram15_right = true :=
  Tree.checkToFrom_close_eq box12268_6_gram23_run (by decide +kernel)

def box12268_6_gram15 : Tree 12 := .split 0 0x0 6 11 (-66641564686245) box12268_6_gram16 box12268_6_gram23
private theorem box12268_6_gram15_checked : box12268_6_gram15.checkToFrom row12268Orientation.signs (fun _ => false) box12268_6_gram14_left = true :=
  Tree.checkToFrom_split_eq box12268_6_gram15_run box12268_6_gram15_left_eq box12268_6_gram15_right_eq box12268_6_gram16_checked box12268_6_gram23_checked

private theorem box12268_6_gram24_run : box12268_6_gram14_right.bind (run row12268Orientation.signs 0 0x0) = box12268_6_gram14_right :=
  run_from_zero row12268Orientation.signs 0 box12268_6_gram14_right

private def box12268_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_6_gram14_right 0 0 6 11 (-66641564686245) false).map Grid.toRows)
private def box12268_6_gram24_left : Option (Grid 12) := box12268_6_gram24_leftRows.map Grid.ofRows
private theorem box12268_6_gram24_left_eq : splitChild? row12268Orientation.signs box12268_6_gram14_right 0 0 6 11 (-66641564686245) false = box12268_6_gram24_left := by decide +kernel

private def box12268_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_6_gram14_right 0 0 6 11 (-66641564686245) true).map Grid.toRows)
private def box12268_6_gram24_right : Option (Grid 12) := box12268_6_gram24_rightRows.map Grid.ofRows
private theorem box12268_6_gram24_right_eq : splitChild? row12268Orientation.signs box12268_6_gram14_right 0 0 6 11 (-66641564686245) true = box12268_6_gram24_right := by decide +kernel

private theorem box12268_6_gram25_run : box12268_6_gram24_left.bind (run row12268Orientation.signs 0 0x0) = box12268_6_gram24_left :=
  run_from_zero row12268Orientation.signs 0 box12268_6_gram24_left

private def box12268_6_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_6_gram24_left 0 0 6 8 (-43352836386112) false).map Grid.toRows)
private def box12268_6_gram25_left : Option (Grid 12) := box12268_6_gram25_leftRows.map Grid.ofRows
private theorem box12268_6_gram25_left_eq : splitChild? row12268Orientation.signs box12268_6_gram24_left 0 0 6 8 (-43352836386112) false = box12268_6_gram25_left := by decide +kernel

private def box12268_6_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_6_gram24_left 0 0 6 8 (-43352836386112) true).map Grid.toRows)
private def box12268_6_gram25_right : Option (Grid 12) := box12268_6_gram25_rightRows.map Grid.ofRows
private theorem box12268_6_gram25_right_eq : splitChild? row12268Orientation.signs box12268_6_gram24_left 0 0 6 8 (-43352836386112) true = box12268_6_gram25_right := by decide +kernel

private theorem box12268_6_gram26_run : box12268_6_gram25_left.bind (run row12268Orientation.signs 0 0x0) = box12268_6_gram25_left :=
  run_from_zero row12268Orientation.signs 0 box12268_6_gram25_left

private def box12268_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_6_gram25_left 0 0 6 11 (-89930292986378) false).map Grid.toRows)
private def box12268_6_gram26_left : Option (Grid 12) := box12268_6_gram26_leftRows.map Grid.ofRows
private theorem box12268_6_gram26_left_eq : splitChild? row12268Orientation.signs box12268_6_gram25_left 0 0 6 11 (-89930292986378) false = box12268_6_gram26_left := by decide +kernel

private def box12268_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_6_gram25_left 0 0 6 11 (-89930292986378) true).map Grid.toRows)
private def box12268_6_gram26_right : Option (Grid 12) := box12268_6_gram26_rightRows.map Grid.ofRows
private theorem box12268_6_gram26_right_eq : splitChild? row12268Orientation.signs box12268_6_gram25_left 0 0 6 11 (-89930292986378) true = box12268_6_gram26_right := by decide +kernel

private def box12268_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_6_gram26_left.bind (run row12268Orientation.signs 4 0x63b7a7b672b6b386))).map Grid.toRows)
private def box12268_6_gram27_run0 : Option (Grid 12) := box12268_6_gram27_run0Rows.map Grid.ofRows
private theorem box12268_6_gram27_run0_eq : (box12268_6_gram26_left.bind (run row12268Orientation.signs 4 0x63b7a7b672b6b386)) = box12268_6_gram27_run0 := by decide +kernel

private theorem box12268_6_gram27_run : box12268_6_gram26_left.bind (run row12268Orientation.signs 4 0x63b7a7b672b6b386) = box12268_6_gram27_run0 :=
  box12268_6_gram27_run0_eq

private def box12268_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_6_gram27_run0 0 0 6 8 (-54997200536179) false).map Grid.toRows)
private def box12268_6_gram27_left : Option (Grid 12) := box12268_6_gram27_leftRows.map Grid.ofRows
private theorem box12268_6_gram27_left_eq : splitChild? row12268Orientation.signs box12268_6_gram27_run0 0 0 6 8 (-54997200536179) false = box12268_6_gram27_left := by decide +kernel

private def box12268_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_6_gram27_run0 0 0 6 8 (-54997200536179) true).map Grid.toRows)
private def box12268_6_gram27_right : Option (Grid 12) := box12268_6_gram27_rightRows.map Grid.ofRows
private theorem box12268_6_gram27_right_eq : splitChild? row12268Orientation.signs box12268_6_gram27_run0 0 0 6 8 (-54997200536179) true = box12268_6_gram27_right := by decide +kernel

private def box12268_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_6_gram27_left.bind (run row12268Orientation.signs 18 0xa194917374a69386937591a453b897a6a9869586b386617364b965b8a9b763b7b986b386))).map Grid.toRows)
private def box12268_6_gram28_run0 : Option (Grid 12) := box12268_6_gram28_run0Rows.map Grid.ofRows
private theorem box12268_6_gram28_run0_eq : (box12268_6_gram27_left.bind (run row12268Orientation.signs 18 0xa194917374a69386937591a453b897a6a9869586b386617364b965b8a9b763b7b986b386)) = box12268_6_gram28_run0 := by decide +kernel

private theorem box12268_6_gram28_run : box12268_6_gram27_left.bind (run row12268Orientation.signs 18 0xa194917374a69386937591a453b897a6a9869586b386617364b965b8a9b763b7b986b386) = box12268_6_gram28_run0 :=
  box12268_6_gram28_run0_eq

private def box12268_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_6_gram28_run0 0 0 6 11 (-101574657136445) false).map Grid.toRows)
private def box12268_6_gram28_left : Option (Grid 12) := box12268_6_gram28_leftRows.map Grid.ofRows
private theorem box12268_6_gram28_left_eq : splitChild? row12268Orientation.signs box12268_6_gram28_run0 0 0 6 11 (-101574657136445) false = box12268_6_gram28_left := by decide +kernel

private def box12268_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_6_gram28_run0 0 0 6 11 (-101574657136445) true).map Grid.toRows)
private def box12268_6_gram28_right : Option (Grid 12) := box12268_6_gram28_rightRows.map Grid.ofRows
private theorem box12268_6_gram28_right_eq : splitChild? row12268Orientation.signs box12268_6_gram28_run0 0 0 6 11 (-101574657136445) true = box12268_6_gram28_right := by decide +kernel

private def box12268_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_6_gram28_left.bind (run row12268Orientation.signs 8 0x9174918374a981a7a9b6a7b687b6b986))).map Grid.toRows)
private def box12268_6_gram29_run0 : Option (Grid 12) := box12268_6_gram29_run0Rows.map Grid.ofRows
private theorem box12268_6_gram29_run0_eq : (box12268_6_gram28_left.bind (run row12268Orientation.signs 8 0x9174918374a981a7a9b6a7b687b6b986)) = box12268_6_gram29_run0 := by decide +kernel

private theorem box12268_6_gram29_run : box12268_6_gram28_left.bind (run row12268Orientation.signs 8 0x9174918374a981a7a9b6a7b687b6b986) = box12268_6_gram29_run0 :=
  box12268_6_gram29_run0_eq

def box12268_6_gram29 : Tree 12 := .close 8 0x9174918374a981a7a9b6a7b687b6b986
private theorem box12268_6_gram29_checked : box12268_6_gram29.checkToFrom row12268Orientation.signs (fun _ => false) box12268_6_gram28_left = true :=
  Tree.checkToFrom_close_eq box12268_6_gram29_run (by decide +kernel)

private def box12268_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_6_gram28_right.bind (run row12268Orientation.signs 20 0x81b781a7b19797a6b1a671a6a17691a461a4a1949183817364a9a197a187a9b6a8b6a7b687b6b986))).map Grid.toRows)
private def box12268_6_gram30_run0 : Option (Grid 12) := box12268_6_gram30_run0Rows.map Grid.ofRows
private theorem box12268_6_gram30_run0_eq : (box12268_6_gram28_right.bind (run row12268Orientation.signs 20 0x81b781a7b19797a6b1a671a6a17691a461a4a1949183817364a9a197a187a9b6a8b6a7b687b6b986)) = box12268_6_gram30_run0 := by decide +kernel

private theorem box12268_6_gram30_run : box12268_6_gram28_right.bind (run row12268Orientation.signs 20 0x81b781a7b19797a6b1a671a6a17691a461a4a1949183817364a9a197a187a9b6a8b6a7b687b6b986) = box12268_6_gram30_run0 :=
  box12268_6_gram30_run0_eq

def box12268_6_gram30 : Tree 12 := .close 20 0x81b781a7b19797a6b1a671a6a17691a461a4a1949183817364a9a197a187a9b6a8b6a7b687b6b986
private theorem box12268_6_gram30_checked : box12268_6_gram30.checkToFrom row12268Orientation.signs (fun _ => false) box12268_6_gram28_right = true :=
  Tree.checkToFrom_close_eq box12268_6_gram30_run (by decide +kernel)

def box12268_6_gram28 : Tree 12 := .split 18 0xa194917374a69386937591a453b897a6a9869586b386617364b965b8a9b763b7b986b386 6 11 (-101574657136445) box12268_6_gram29 box12268_6_gram30
private theorem box12268_6_gram28_checked : box12268_6_gram28.checkToFrom row12268Orientation.signs (fun _ => false) box12268_6_gram27_left = true :=
  Tree.checkToFrom_split_eq box12268_6_gram28_run box12268_6_gram28_left_eq box12268_6_gram28_right_eq box12268_6_gram29_checked box12268_6_gram30_checked

private def box12268_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_6_gram27_right.bind (run row12268Orientation.signs 32 0x217661a4a19491b26152a13272912130321064a9b1975197219797a67296a986b1a491a451a2a1322130a9b6a5869586b286a28692863286826564b965b8a9b7a3b7a8b6b986a986b386a386))).map Grid.toRows)
private def box12268_6_gram31_run0 : Option (Grid 12) := box12268_6_gram31_run0Rows.map Grid.ofRows
private theorem box12268_6_gram31_run0_eq : (box12268_6_gram27_right.bind (run row12268Orientation.signs 32 0x217661a4a19491b26152a13272912130321064a9b1975197219797a67296a986b1a491a451a2a1322130a9b6a5869586b286a28692863286826564b965b8a9b7a3b7a8b6b986a986b386a386)) = box12268_6_gram31_run0 := by decide +kernel

private def box12268_6_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_6_gram31_run0.bind (run row12268Orientation.signs 6 0x217661a4a19491b26152a132))).map Grid.toRows)
private def box12268_6_gram31_run32 : Option (Grid 12) := box12268_6_gram31_run32Rows.map Grid.ofRows
private theorem box12268_6_gram31_run32_eq : (box12268_6_gram31_run0.bind (run row12268Orientation.signs 6 0x217661a4a19491b26152a132)) = box12268_6_gram31_run32 := by decide +kernel

private theorem box12268_6_gram31_run : box12268_6_gram27_right.bind (run row12268Orientation.signs 38 0x217661a4a19491b26152a13272912130321064a9b1975197219797a67296a986b1a491a451a2a1322130a9b6a5869586b286a28692863286826564b965b8a9b7a3b7a8b6b986a986b386a386) = box12268_6_gram31_run32 :=
  run_from_eq row12268Orientation.signs 32 6 0x217661a4a19491b26152a13272912130321064a9b1975197219797a67296a986b1a491a451a2a1322130a9b6a5869586b286a28692863286826564b965b8a9b7a3b7a8b6b986a986b386a386 box12268_6_gram31_run0_eq (box12268_6_gram31_run32_eq)

def box12268_6_gram31 : Tree 12 := .close 38 0x217661a4a19491b26152a13272912130321064a9b1975197219797a67296a986b1a491a451a2a1322130a9b6a5869586b286a28692863286826564b965b8a9b7a3b7a8b6b986a986b386a386
private theorem box12268_6_gram31_checked : box12268_6_gram31.checkToFrom row12268Orientation.signs (fun _ => false) box12268_6_gram27_right = true :=
  Tree.checkToFrom_close_eq box12268_6_gram31_run (by decide +kernel)

def box12268_6_gram27 : Tree 12 := .split 4 0x63b7a7b672b6b386 6 8 (-54997200536179) box12268_6_gram28 box12268_6_gram31
private theorem box12268_6_gram27_checked : box12268_6_gram27.checkToFrom row12268Orientation.signs (fun _ => false) box12268_6_gram26_left = true :=
  Tree.checkToFrom_split_eq box12268_6_gram27_run box12268_6_gram27_left_eq box12268_6_gram27_right_eq box12268_6_gram28_checked box12268_6_gram31_checked

private def box12268_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_6_gram26_right.bind (run row12268Orientation.signs 3 0x65b8a7b672b6))).map Grid.toRows)
private def box12268_6_gram32_run0 : Option (Grid 12) := box12268_6_gram32_run0Rows.map Grid.ofRows
private theorem box12268_6_gram32_run0_eq : (box12268_6_gram26_right.bind (run row12268Orientation.signs 3 0x65b8a7b672b6)) = box12268_6_gram32_run0 := by decide +kernel

private theorem box12268_6_gram32_run : box12268_6_gram26_right.bind (run row12268Orientation.signs 3 0x65b8a7b672b6) = box12268_6_gram32_run0 :=
  box12268_6_gram32_run0_eq

private def box12268_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_6_gram32_run0 0 0 6 8 (-54997200536179) false).map Grid.toRows)
private def box12268_6_gram32_left : Option (Grid 12) := box12268_6_gram32_leftRows.map Grid.ofRows
private theorem box12268_6_gram32_left_eq : splitChild? row12268Orientation.signs box12268_6_gram32_run0 0 0 6 8 (-54997200536179) false = box12268_6_gram32_left := by decide +kernel

private def box12268_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_6_gram32_run0 0 0 6 8 (-54997200536179) true).map Grid.toRows)
private def box12268_6_gram32_right : Option (Grid 12) := box12268_6_gram32_rightRows.map Grid.ofRows
private theorem box12268_6_gram32_right_eq : splitChild? row12268Orientation.signs box12268_6_gram32_run0 0 0 6 8 (-54997200536179) true = box12268_6_gram32_right := by decide +kernel

private def box12268_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_6_gram32_left.bind (run row12268Orientation.signs 26 0xa3212130321021977296a37591a4a1949172213032a897a6a5967296a9869586a2869286826565b8a9b7a3b7a8b6b986b386a386))).map Grid.toRows)
private def box12268_6_gram33_run0 : Option (Grid 12) := box12268_6_gram33_run0Rows.map Grid.ofRows
private theorem box12268_6_gram33_run0_eq : (box12268_6_gram32_left.bind (run row12268Orientation.signs 26 0xa3212130321021977296a37591a4a1949172213032a897a6a5967296a9869586a2869286826565b8a9b7a3b7a8b6b986b386a386)) = box12268_6_gram33_run0 := by decide +kernel

private theorem box12268_6_gram33_run : box12268_6_gram32_left.bind (run row12268Orientation.signs 26 0xa3212130321021977296a37591a4a1949172213032a897a6a5967296a9869586a2869286826565b8a9b7a3b7a8b6b986b386a386) = box12268_6_gram33_run0 :=
  box12268_6_gram33_run0_eq

def box12268_6_gram33 : Tree 12 := .close 26 0xa3212130321021977296a37591a4a1949172213032a897a6a5967296a9869586a2869286826565b8a9b7a3b7a8b6b986b386a386
private theorem box12268_6_gram33_checked : box12268_6_gram33.checkToFrom row12268Orientation.signs (fun _ => false) box12268_6_gram32_left = true :=
  Tree.checkToFrom_close_eq box12268_6_gram33_run (by decide +kernel)

private def box12268_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_6_gram32_right.bind (run row12268Orientation.signs 22 0xa194a18391a281a2a3213210a1949172213032a8a9b6a2869286a375826565b8a9b7a3b7a8b6b986a986a586))).map Grid.toRows)
private def box12268_6_gram34_run0 : Option (Grid 12) := box12268_6_gram34_run0Rows.map Grid.ofRows
private theorem box12268_6_gram34_run0_eq : (box12268_6_gram32_right.bind (run row12268Orientation.signs 22 0xa194a18391a281a2a3213210a1949172213032a8a9b6a2869286a375826565b8a9b7a3b7a8b6b986a986a586)) = box12268_6_gram34_run0 := by decide +kernel

private theorem box12268_6_gram34_run : box12268_6_gram32_right.bind (run row12268Orientation.signs 22 0xa194a18391a281a2a3213210a1949172213032a8a9b6a2869286a375826565b8a9b7a3b7a8b6b986a986a586) = box12268_6_gram34_run0 :=
  box12268_6_gram34_run0_eq

def box12268_6_gram34 : Tree 12 := .close 22 0xa194a18391a281a2a3213210a1949172213032a8a9b6a2869286a375826565b8a9b7a3b7a8b6b986a986a586
private theorem box12268_6_gram34_checked : box12268_6_gram34.checkToFrom row12268Orientation.signs (fun _ => false) box12268_6_gram32_right = true :=
  Tree.checkToFrom_close_eq box12268_6_gram34_run (by decide +kernel)

def box12268_6_gram32 : Tree 12 := .split 3 0x65b8a7b672b6 6 8 (-54997200536179) box12268_6_gram33 box12268_6_gram34
private theorem box12268_6_gram32_checked : box12268_6_gram32.checkToFrom row12268Orientation.signs (fun _ => false) box12268_6_gram26_right = true :=
  Tree.checkToFrom_split_eq box12268_6_gram32_run box12268_6_gram32_left_eq box12268_6_gram32_right_eq box12268_6_gram33_checked box12268_6_gram34_checked

def box12268_6_gram26 : Tree 12 := .split 0 0x0 6 11 (-89930292986378) box12268_6_gram27 box12268_6_gram32
private theorem box12268_6_gram26_checked : box12268_6_gram26.checkToFrom row12268Orientation.signs (fun _ => false) box12268_6_gram25_left = true :=
  Tree.checkToFrom_split_eq box12268_6_gram26_run box12268_6_gram26_left_eq box12268_6_gram26_right_eq box12268_6_gram27_checked box12268_6_gram32_checked

private theorem box12268_6_gram35_run : box12268_6_gram25_right.bind (run row12268Orientation.signs 0 0x0) = box12268_6_gram25_right :=
  run_from_zero row12268Orientation.signs 0 box12268_6_gram25_right

private def box12268_6_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_6_gram25_right 0 0 6 11 (-89930292986378) false).map Grid.toRows)
private def box12268_6_gram35_left : Option (Grid 12) := box12268_6_gram35_leftRows.map Grid.ofRows
private theorem box12268_6_gram35_left_eq : splitChild? row12268Orientation.signs box12268_6_gram25_right 0 0 6 11 (-89930292986378) false = box12268_6_gram35_left := by decide +kernel

private def box12268_6_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_6_gram25_right 0 0 6 11 (-89930292986378) true).map Grid.toRows)
private def box12268_6_gram35_right : Option (Grid 12) := box12268_6_gram35_rightRows.map Grid.ofRows
private theorem box12268_6_gram35_right_eq : splitChild? row12268Orientation.signs box12268_6_gram25_right 0 0 6 11 (-89930292986378) true = box12268_6_gram35_right := by decide +kernel

private def box12268_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_6_gram35_left.bind (run row12268Orientation.signs 3 0x65b8a7b672b6))).map Grid.toRows)
private def box12268_6_gram36_run0 : Option (Grid 12) := box12268_6_gram36_run0Rows.map Grid.ofRows
private theorem box12268_6_gram36_run0_eq : (box12268_6_gram35_left.bind (run row12268Orientation.signs 3 0x65b8a7b672b6)) = box12268_6_gram36_run0 := by decide +kernel

private theorem box12268_6_gram36_run : box12268_6_gram35_left.bind (run row12268Orientation.signs 3 0x65b8a7b672b6) = box12268_6_gram36_run0 :=
  box12268_6_gram36_run0_eq

private def box12268_6_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_6_gram36_run0 0 0 6 8 (-31708472236045) false).map Grid.toRows)
private def box12268_6_gram36_left : Option (Grid 12) := box12268_6_gram36_leftRows.map Grid.ofRows
private theorem box12268_6_gram36_left_eq : splitChild? row12268Orientation.signs box12268_6_gram36_run0 0 0 6 8 (-31708472236045) false = box12268_6_gram36_left := by decide +kernel

private def box12268_6_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_6_gram36_run0 0 0 6 8 (-31708472236045) true).map Grid.toRows)
private def box12268_6_gram36_right : Option (Grid 12) := box12268_6_gram36_rightRows.map Grid.ofRows
private theorem box12268_6_gram36_right_eq : splitChild? row12268Orientation.signs box12268_6_gram36_run0 0 0 6 8 (-31708472236045) true = box12268_6_gram36_right := by decide +kernel

private def box12268_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_6_gram36_left.bind (run row12268Orientation.signs 32 0x653263203210219691a4619491b2b1926052a13292717261a32121303210b1972196508691a4a194619491b2a132613021303210b19791a491b2a13221303210b197b1a491a491b2b1a2a13221303210608260522130a3b7b386b286a286928632865086826564b965b8a9b763b7a8b6b986b386a386))).map Grid.toRows)
private def box12268_6_gram37_run0 : Option (Grid 12) := box12268_6_gram37_run0Rows.map Grid.ofRows
private theorem box12268_6_gram37_run0_eq : (box12268_6_gram36_left.bind (run row12268Orientation.signs 32 0x653263203210219691a4619491b2b1926052a13292717261a32121303210b1972196508691a4a194619491b2a132613021303210b19791a491b2a13221303210b197b1a491a491b2b1a2a13221303210608260522130a3b7b386b286a286928632865086826564b965b8a9b763b7a8b6b986b386a386)) = box12268_6_gram37_run0 := by decide +kernel

private def box12268_6_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_6_gram37_run0.bind (run row12268Orientation.signs 27 0x653263203210219691a4619491b2b1926052a13292717261a32121303210b1972196508691a4a194619491b2a132613021303210b197))).map Grid.toRows)
private def box12268_6_gram37_run32 : Option (Grid 12) := box12268_6_gram37_run32Rows.map Grid.ofRows
private theorem box12268_6_gram37_run32_eq : (box12268_6_gram37_run0.bind (run row12268Orientation.signs 27 0x653263203210219691a4619491b2b1926052a13292717261a32121303210b1972196508691a4a194619491b2a132613021303210b197)) = box12268_6_gram37_run32 := by decide +kernel

private theorem box12268_6_gram37_run : box12268_6_gram36_left.bind (run row12268Orientation.signs 59 0x653263203210219691a4619491b2b1926052a13292717261a32121303210b1972196508691a4a194619491b2a132613021303210b19791a491b2a13221303210b197b1a491a491b2b1a2a13221303210608260522130a3b7b386b286a286928632865086826564b965b8a9b763b7a8b6b986b386a386) = box12268_6_gram37_run32 :=
  run_from_eq row12268Orientation.signs 32 27 0x653263203210219691a4619491b2b1926052a13292717261a32121303210b1972196508691a4a194619491b2a132613021303210b19791a491b2a13221303210b197b1a491a491b2b1a2a13221303210608260522130a3b7b386b286a286928632865086826564b965b8a9b763b7a8b6b986b386a386 box12268_6_gram37_run0_eq (box12268_6_gram37_run32_eq)

def box12268_6_gram37 : Tree 12 := .close 59 0x653263203210219691a4619491b2b1926052a13292717261a32121303210b1972196508691a4a194619491b2a132613021303210b19791a491b2a13221303210b197b1a491a491b2b1a2a13221303210608260522130a3b7b386b286a286928632865086826564b965b8a9b763b7a8b6b986b386a386
private theorem box12268_6_gram37_checked : box12268_6_gram37.checkToFrom row12268Orientation.signs (fun _ => false) box12268_6_gram36_left = true :=
  Tree.checkToFrom_close_eq box12268_6_gram37_run (by decide +kernel)

private def box12268_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_6_gram36_right.bind (run row12268Orientation.signs 21 0x2130b1203286b086a086b0a2a0826082a05263b7a986a586b386a386a28650868265605265b8a8b65086))).map Grid.toRows)
private def box12268_6_gram38_run0 : Option (Grid 12) := box12268_6_gram38_run0Rows.map Grid.ofRows
private theorem box12268_6_gram38_run0_eq : (box12268_6_gram36_right.bind (run row12268Orientation.signs 21 0x2130b1203286b086a086b0a2a0826082a05263b7a986a586b386a386a28650868265605265b8a8b65086)) = box12268_6_gram38_run0 := by decide +kernel

private theorem box12268_6_gram38_run : box12268_6_gram36_right.bind (run row12268Orientation.signs 21 0x2130b1203286b086a086b0a2a0826082a05263b7a986a586b386a386a28650868265605265b8a8b65086) = box12268_6_gram38_run0 :=
  box12268_6_gram38_run0_eq

private def box12268_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_6_gram38_run0 0 0 6 11 (-101574657136445) false).map Grid.toRows)
private def box12268_6_gram38_left : Option (Grid 12) := box12268_6_gram38_leftRows.map Grid.ofRows
private theorem box12268_6_gram38_left_eq : splitChild? row12268Orientation.signs box12268_6_gram38_run0 0 0 6 11 (-101574657136445) false = box12268_6_gram38_left := by decide +kernel

private def box12268_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_6_gram38_run0 0 0 6 11 (-101574657136445) true).map Grid.toRows)
private def box12268_6_gram38_right : Option (Grid 12) := box12268_6_gram38_rightRows.map Grid.ofRows
private theorem box12268_6_gram38_right_eq : splitChild? row12268Orientation.signs box12268_6_gram38_run0 0 0 6 11 (-101574657136445) true = box12268_6_gram38_right := by decide +kernel

private def box12268_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_6_gram38_left.bind (run row12268Orientation.signs 30 0x321021b932a8b1989286826591a481a2a132a3212130321065b832a8a9b7a3b7b197a197b387a8b6a7b697b687b6b986b386b28691a42130a1203210))).map Grid.toRows)
private def box12268_6_gram39_run0 : Option (Grid 12) := box12268_6_gram39_run0Rows.map Grid.ofRows
private theorem box12268_6_gram39_run0_eq : (box12268_6_gram38_left.bind (run row12268Orientation.signs 30 0x321021b932a8b1989286826591a481a2a132a3212130321065b832a8a9b7a3b7b197a197b387a8b6a7b697b687b6b986b386b28691a42130a1203210)) = box12268_6_gram39_run0 := by decide +kernel

private theorem box12268_6_gram39_run : box12268_6_gram38_left.bind (run row12268Orientation.signs 30 0x321021b932a8b1989286826591a481a2a132a3212130321065b832a8a9b7a3b7b197a197b387a8b6a7b697b687b6b986b386b28691a42130a1203210) = box12268_6_gram39_run0 :=
  box12268_6_gram39_run0_eq

def box12268_6_gram39 : Tree 12 := .close 30 0x321021b932a8b1989286826591a481a2a132a3212130321065b832a8a9b7a3b7b197a197b387a8b6a7b697b687b6b986b386b28691a42130a1203210
private theorem box12268_6_gram39_checked : box12268_6_gram39.checkToFrom row12268Orientation.signs (fun _ => false) box12268_6_gram38_left = true :=
  Tree.checkToFrom_close_eq box12268_6_gram39_run (by decide +kernel)

private def box12268_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_6_gram38_right.bind (run row12268Orientation.signs 24 0x21969286826591a461a4a194a132a32161302130321064a965b832a8a3b7b387a9b6a8b6a7b687b6b9862130a1203210))).map Grid.toRows)
private def box12268_6_gram40_run0 : Option (Grid 12) := box12268_6_gram40_run0Rows.map Grid.ofRows
private theorem box12268_6_gram40_run0_eq : (box12268_6_gram38_right.bind (run row12268Orientation.signs 24 0x21969286826591a461a4a194a132a32161302130321064a965b832a8a3b7b387a9b6a8b6a7b687b6b9862130a1203210)) = box12268_6_gram40_run0 := by decide +kernel

private theorem box12268_6_gram40_run : box12268_6_gram38_right.bind (run row12268Orientation.signs 24 0x21969286826591a461a4a194a132a32161302130321064a965b832a8a3b7b387a9b6a8b6a7b687b6b9862130a1203210) = box12268_6_gram40_run0 :=
  box12268_6_gram40_run0_eq

def box12268_6_gram40 : Tree 12 := .close 24 0x21969286826591a461a4a194a132a32161302130321064a965b832a8a3b7b387a9b6a8b6a7b687b6b9862130a1203210
private theorem box12268_6_gram40_checked : box12268_6_gram40.checkToFrom row12268Orientation.signs (fun _ => false) box12268_6_gram38_right = true :=
  Tree.checkToFrom_close_eq box12268_6_gram40_run (by decide +kernel)

def box12268_6_gram38 : Tree 12 := .split 21 0x2130b1203286b086a086b0a2a0826082a05263b7a986a586b386a386a28650868265605265b8a8b65086 6 11 (-101574657136445) box12268_6_gram39 box12268_6_gram40
private theorem box12268_6_gram38_checked : box12268_6_gram38.checkToFrom row12268Orientation.signs (fun _ => false) box12268_6_gram36_right = true :=
  Tree.checkToFrom_split_eq box12268_6_gram38_run box12268_6_gram38_left_eq box12268_6_gram38_right_eq box12268_6_gram39_checked box12268_6_gram40_checked

def box12268_6_gram36 : Tree 12 := .split 3 0x65b8a7b672b6 6 8 (-31708472236045) box12268_6_gram37 box12268_6_gram38
private theorem box12268_6_gram36_checked : box12268_6_gram36.checkToFrom row12268Orientation.signs (fun _ => false) box12268_6_gram35_left = true :=
  Tree.checkToFrom_split_eq box12268_6_gram36_run box12268_6_gram36_left_eq box12268_6_gram36_right_eq box12268_6_gram37_checked box12268_6_gram38_checked

private def box12268_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_6_gram35_right.bind (run row12268Orientation.signs 7 0xa375a586826565b8a9b7a3b7a7b6))).map Grid.toRows)
private def box12268_6_gram41_run0 : Option (Grid 12) := box12268_6_gram41_run0Rows.map Grid.ofRows
private theorem box12268_6_gram41_run0_eq : (box12268_6_gram35_right.bind (run row12268Orientation.signs 7 0xa375a586826565b8a9b7a3b7a7b6)) = box12268_6_gram41_run0 := by decide +kernel

private theorem box12268_6_gram41_run : box12268_6_gram35_right.bind (run row12268Orientation.signs 7 0xa375a586826565b8a9b7a3b7a7b6) = box12268_6_gram41_run0 :=
  box12268_6_gram41_run0_eq

private def box12268_6_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_6_gram41_run0 0 0 6 8 (-31708472236045) false).map Grid.toRows)
private def box12268_6_gram41_left : Option (Grid 12) := box12268_6_gram41_leftRows.map Grid.ofRows
private theorem box12268_6_gram41_left_eq : splitChild? row12268Orientation.signs box12268_6_gram41_run0 0 0 6 8 (-31708472236045) false = box12268_6_gram41_left := by decide +kernel

private def box12268_6_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_6_gram41_run0 0 0 6 8 (-31708472236045) true).map Grid.toRows)
private def box12268_6_gram41_right : Option (Grid 12) := box12268_6_gram41_rightRows.map Grid.ofRows
private theorem box12268_6_gram41_right_eq : splitChild? row12268Orientation.signs box12268_6_gram41_run0 0 0 6 8 (-31708472236045) true = box12268_6_gram41_right := by decide +kernel

private def box12268_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_6_gram41_left.bind (run row12268Orientation.signs 32 0xa2102196a08691a461a4a19491a261826082a142a13242a061302130321032a84296a2869286a086a076a375826560826052213064b965b832a863b7a8b6a986a586b386a2868265))).map Grid.toRows)
private def box12268_6_gram42_run0 : Option (Grid 12) := box12268_6_gram42_run0Rows.map Grid.ofRows
private theorem box12268_6_gram42_run0_eq : (box12268_6_gram41_left.bind (run row12268Orientation.signs 32 0xa2102196a08691a461a4a19491a261826082a142a13242a061302130321032a84296a2869286a086a076a375826560826052213064b965b832a863b7a8b6a986a586b386a2868265)) = box12268_6_gram42_run0 := by decide +kernel

private def box12268_6_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_6_gram42_run0.bind (run row12268Orientation.signs 4 0xa2102196a08691a4))).map Grid.toRows)
private def box12268_6_gram42_run32 : Option (Grid 12) := box12268_6_gram42_run32Rows.map Grid.ofRows
private theorem box12268_6_gram42_run32_eq : (box12268_6_gram42_run0.bind (run row12268Orientation.signs 4 0xa2102196a08691a4)) = box12268_6_gram42_run32 := by decide +kernel

private theorem box12268_6_gram42_run : box12268_6_gram41_left.bind (run row12268Orientation.signs 36 0xa2102196a08691a461a4a19491a261826082a142a13242a061302130321032a84296a2869286a086a076a375826560826052213064b965b832a863b7a8b6a986a586b386a2868265) = box12268_6_gram42_run32 :=
  run_from_eq row12268Orientation.signs 32 4 0xa2102196a08691a461a4a19491a261826082a142a13242a061302130321032a84296a2869286a086a076a375826560826052213064b965b832a863b7a8b6a986a586b386a2868265 box12268_6_gram42_run0_eq (box12268_6_gram42_run32_eq)

def box12268_6_gram42 : Tree 12 := .close 36 0xa2102196a08691a461a4a19491a261826082a142a13242a061302130321032a84296a2869286a086a076a375826560826052213064b965b832a863b7a8b6a986a586b386a2868265
private theorem box12268_6_gram42_checked : box12268_6_gram42.checkToFrom row12268Orientation.signs (fun _ => false) box12268_6_gram41_left = true :=
  Tree.checkToFrom_close_eq box12268_6_gram42_run (by decide +kernel)

private def box12268_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_6_gram41_right.bind (run row12268Orientation.signs 30 0xa17661a4a19491a26182a14242a02130a1206120321032a84296a2869286a0868265a0526052213064a965b832a8a9b6a8b6b986a986a28650866082))).map Grid.toRows)
private def box12268_6_gram43_run0 : Option (Grid 12) := box12268_6_gram43_run0Rows.map Grid.ofRows
private theorem box12268_6_gram43_run0_eq : (box12268_6_gram41_right.bind (run row12268Orientation.signs 30 0xa17661a4a19491a26182a14242a02130a1206120321032a84296a2869286a0868265a0526052213064a965b832a8a9b6a8b6b986a986a28650866082)) = box12268_6_gram43_run0 := by decide +kernel

private theorem box12268_6_gram43_run : box12268_6_gram41_right.bind (run row12268Orientation.signs 30 0xa17661a4a19491a26182a14242a02130a1206120321032a84296a2869286a0868265a0526052213064a965b832a8a9b6a8b6b986a986a28650866082) = box12268_6_gram43_run0 :=
  box12268_6_gram43_run0_eq

def box12268_6_gram43 : Tree 12 := .close 30 0xa17661a4a19491a26182a14242a02130a1206120321032a84296a2869286a0868265a0526052213064a965b832a8a9b6a8b6b986a986a28650866082
private theorem box12268_6_gram43_checked : box12268_6_gram43.checkToFrom row12268Orientation.signs (fun _ => false) box12268_6_gram41_right = true :=
  Tree.checkToFrom_close_eq box12268_6_gram43_run (by decide +kernel)

def box12268_6_gram41 : Tree 12 := .split 7 0xa375a586826565b8a9b7a3b7a7b6 6 8 (-31708472236045) box12268_6_gram42 box12268_6_gram43
private theorem box12268_6_gram41_checked : box12268_6_gram41.checkToFrom row12268Orientation.signs (fun _ => false) box12268_6_gram35_right = true :=
  Tree.checkToFrom_split_eq box12268_6_gram41_run box12268_6_gram41_left_eq box12268_6_gram41_right_eq box12268_6_gram42_checked box12268_6_gram43_checked

def box12268_6_gram35 : Tree 12 := .split 0 0x0 6 11 (-89930292986378) box12268_6_gram36 box12268_6_gram41
private theorem box12268_6_gram35_checked : box12268_6_gram35.checkToFrom row12268Orientation.signs (fun _ => false) box12268_6_gram25_right = true :=
  Tree.checkToFrom_split_eq box12268_6_gram35_run box12268_6_gram35_left_eq box12268_6_gram35_right_eq box12268_6_gram36_checked box12268_6_gram41_checked

def box12268_6_gram25 : Tree 12 := .split 0 0x0 6 8 (-43352836386112) box12268_6_gram26 box12268_6_gram35
private theorem box12268_6_gram25_checked : box12268_6_gram25.checkToFrom row12268Orientation.signs (fun _ => false) box12268_6_gram24_left = true :=
  Tree.checkToFrom_split_eq box12268_6_gram25_run box12268_6_gram25_left_eq box12268_6_gram25_right_eq box12268_6_gram26_checked box12268_6_gram35_checked

private def box12268_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_6_gram24_right.bind (run row12268Orientation.signs 32 0x637263527291927197212130321032a82197a8b672b697a6b296a296826591a492712130321032a8b6a765a7a197a9b6a8b6a7b697a6a375826591742130321074ba74a932a8b6a765a7a9b6a8b6a7b6a5b672b697a674a6a375826591a4213064a932a8b6a765a7a9b6a7b6a3758265b6a765a7a7b6a5b6b6a765a7a7b6b6a7a7b665b8a9b7b6a7a7b6))).map Grid.toRows)
private def box12268_6_gram44_run0 : Option (Grid 12) := box12268_6_gram44_run0Rows.map Grid.ofRows
private theorem box12268_6_gram44_run0_eq : (box12268_6_gram24_right.bind (run row12268Orientation.signs 32 0x637263527291927197212130321032a82197a8b672b697a6b296a296826591a492712130321032a8b6a765a7a197a9b6a8b6a7b697a6a375826591742130321074ba74a932a8b6a765a7a9b6a8b6a7b6a5b672b697a674a6a375826591a4213064a932a8b6a765a7a9b6a7b6a3758265b6a765a7a7b6a5b6b6a765a7a7b6b6a7a7b665b8a9b7b6a7a7b6)) = box12268_6_gram44_run0 := by decide +kernel

private def box12268_6_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_6_gram44_run0.bind (run row12268Orientation.signs 32 0x637263527291927197212130321032a82197a8b672b697a6b296a296826591a492712130321032a8b6a765a7a197a9b6a8b6a7b697a6a375826591742130321074ba74a932a8b6a765a7))).map Grid.toRows)
private def box12268_6_gram44_run32 : Option (Grid 12) := box12268_6_gram44_run32Rows.map Grid.ofRows
private theorem box12268_6_gram44_run32_eq : (box12268_6_gram44_run0.bind (run row12268Orientation.signs 32 0x637263527291927197212130321032a82197a8b672b697a6b296a296826591a492712130321032a8b6a765a7a197a9b6a8b6a7b697a6a375826591742130321074ba74a932a8b6a765a7)) = box12268_6_gram44_run32 := by decide +kernel

private def box12268_6_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_6_gram44_run32.bind (run row12268Orientation.signs 5 0x63726352729192719721))).map Grid.toRows)
private def box12268_6_gram44_run64 : Option (Grid 12) := box12268_6_gram44_run64Rows.map Grid.ofRows
private theorem box12268_6_gram44_run64_eq : (box12268_6_gram44_run32.bind (run row12268Orientation.signs 5 0x63726352729192719721)) = box12268_6_gram44_run64 := by decide +kernel

private theorem box12268_6_gram44_run : box12268_6_gram24_right.bind (run row12268Orientation.signs 69 0x637263527291927197212130321032a82197a8b672b697a6b296a296826591a492712130321032a8b6a765a7a197a9b6a8b6a7b697a6a375826591742130321074ba74a932a8b6a765a7a9b6a8b6a7b6a5b672b697a674a6a375826591a4213064a932a8b6a765a7a9b6a7b6a3758265b6a765a7a7b6a5b6b6a765a7a7b6b6a7a7b665b8a9b7b6a7a7b6) = box12268_6_gram44_run64 :=
  run_from_eq row12268Orientation.signs 32 37 0x637263527291927197212130321032a82197a8b672b697a6b296a296826591a492712130321032a8b6a765a7a197a9b6a8b6a7b697a6a375826591742130321074ba74a932a8b6a765a7a9b6a8b6a7b6a5b672b697a674a6a375826591a4213064a932a8b6a765a7a9b6a7b6a3758265b6a765a7a7b6a5b6b6a765a7a7b6b6a7a7b665b8a9b7b6a7a7b6 box12268_6_gram44_run0_eq (run_from_eq row12268Orientation.signs 32 5 0x637263527291927197212130321032a82197a8b672b697a6b296a296826591a492712130321032a8b6a765a7a197a9b6a8b6a7b697a6a375826591742130321074ba74a932a8b6a765a7 box12268_6_gram44_run32_eq (box12268_6_gram44_run64_eq))

def box12268_6_gram44 : Tree 12 := .close 69 0x637263527291927197212130321032a82197a8b672b697a6b296a296826591a492712130321032a8b6a765a7a197a9b6a8b6a7b697a6a375826591742130321074ba74a932a8b6a765a7a9b6a8b6a7b6a5b672b697a674a6a375826591a4213064a932a8b6a765a7a9b6a7b6a3758265b6a765a7a7b6a5b6b6a765a7a7b6b6a7a7b665b8a9b7b6a7a7b6
private theorem box12268_6_gram44_checked : box12268_6_gram44.checkToFrom row12268Orientation.signs (fun _ => false) box12268_6_gram24_right = true :=
  Tree.checkToFrom_close_eq box12268_6_gram44_run (by decide +kernel)

def box12268_6_gram24 : Tree 12 := .split 0 0x0 6 11 (-66641564686245) box12268_6_gram25 box12268_6_gram44
private theorem box12268_6_gram24_checked : box12268_6_gram24.checkToFrom row12268Orientation.signs (fun _ => false) box12268_6_gram14_right = true :=
  Tree.checkToFrom_split_eq box12268_6_gram24_run box12268_6_gram24_left_eq box12268_6_gram24_right_eq box12268_6_gram25_checked box12268_6_gram44_checked

def box12268_6_gram14 : Tree 12 := .split 0 0x0 6 8 (-66641564686245) box12268_6_gram15 box12268_6_gram24
theorem box12268_6_gram14_checked : box12268_6_gram14.checkToFrom row12268Orientation.signs (fun _ => false) box12268_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box12268_6_gram14_run box12268_6_gram14_left_eq box12268_6_gram14_right_eq box12268_6_gram15_checked box12268_6_gram24_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
