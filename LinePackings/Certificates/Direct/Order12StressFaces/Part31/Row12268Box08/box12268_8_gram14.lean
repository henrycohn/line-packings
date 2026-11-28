module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box08.Bounds

/-! # Gram checks for row 12268 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12268_8_gram14_run : box12268_8_gram2_right.bind (run row12268Orientation.signs 0 0x0) = box12268_8_gram2_right :=
  run_from_zero row12268Orientation.signs 0 box12268_8_gram2_right

private def box12268_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_8_gram2_right 0 0 6 8 (-68451477373796) false).map Grid.toRows)
private def box12268_8_gram14_left : Option (Grid 12) := box12268_8_gram14_leftRows.map Grid.ofRows
private theorem box12268_8_gram14_left_eq : splitChild? row12268Orientation.signs box12268_8_gram2_right 0 0 6 8 (-68451477373796) false = box12268_8_gram14_left := by decide +kernel

private def box12268_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_8_gram2_right 0 0 6 8 (-68451477373796) true).map Grid.toRows)
private def box12268_8_gram14_right : Option (Grid 12) := box12268_8_gram14_rightRows.map Grid.ofRows
private theorem box12268_8_gram14_right_eq : splitChild? row12268Orientation.signs box12268_8_gram2_right 0 0 6 8 (-68451477373796) true = box12268_8_gram14_right := by decide +kernel

private theorem box12268_8_gram15_run : box12268_8_gram14_left.bind (run row12268Orientation.signs 0 0x0) = box12268_8_gram14_left :=
  run_from_zero row12268Orientation.signs 0 box12268_8_gram14_left

private def box12268_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_8_gram14_left 0 0 6 11 (-68451477373796) false).map Grid.toRows)
private def box12268_8_gram15_left : Option (Grid 12) := box12268_8_gram15_leftRows.map Grid.ofRows
private theorem box12268_8_gram15_left_eq : splitChild? row12268Orientation.signs box12268_8_gram14_left 0 0 6 11 (-68451477373796) false = box12268_8_gram15_left := by decide +kernel

private def box12268_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_8_gram14_left 0 0 6 11 (-68451477373796) true).map Grid.toRows)
private def box12268_8_gram15_right : Option (Grid 12) := box12268_8_gram15_rightRows.map Grid.ofRows
private theorem box12268_8_gram15_right_eq : splitChild? row12268Orientation.signs box12268_8_gram14_left 0 0 6 11 (-68451477373796) true = box12268_8_gram15_right := by decide +kernel

private def box12268_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_8_gram15_left.bind (run row12268Orientation.signs 2 0xa7b6b386))).map Grid.toRows)
private def box12268_8_gram16_run0 : Option (Grid 12) := box12268_8_gram16_run0Rows.map Grid.ofRows
private theorem box12268_8_gram16_run0_eq : (box12268_8_gram15_left.bind (run row12268Orientation.signs 2 0xa7b6b386)) = box12268_8_gram16_run0 := by decide +kernel

private theorem box12268_8_gram16_run : box12268_8_gram15_left.bind (run row12268Orientation.signs 2 0xa7b6b386) = box12268_8_gram16_run0 :=
  box12268_8_gram16_run0_eq

private def box12268_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_8_gram16_run0 0 0 6 8 (-91561698861648) false).map Grid.toRows)
private def box12268_8_gram16_left : Option (Grid 12) := box12268_8_gram16_leftRows.map Grid.ofRows
private theorem box12268_8_gram16_left_eq : splitChild? row12268Orientation.signs box12268_8_gram16_run0 0 0 6 8 (-91561698861648) false = box12268_8_gram16_left := by decide +kernel

private def box12268_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_8_gram16_run0 0 0 6 8 (-91561698861648) true).map Grid.toRows)
private def box12268_8_gram16_right : Option (Grid 12) := box12268_8_gram16_rightRows.map Grid.ofRows
private theorem box12268_8_gram16_right_eq : splitChild? row12268Orientation.signs box12268_8_gram16_run0 0 0 6 8 (-91561698861648) true = box12268_8_gram16_right := by decide +kernel

private def box12268_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_8_gram16_left.bind (run row12268Orientation.signs 27 0x91a4a183a9b291b2b1a281a2a132a3212130321032b882b5b285a194a9b291b2213032b8928682b5b285b1838173a3b782b687a6b386))).map Grid.toRows)
private def box12268_8_gram17_run0 : Option (Grid 12) := box12268_8_gram17_run0Rows.map Grid.ofRows
private theorem box12268_8_gram17_run0_eq : (box12268_8_gram16_left.bind (run row12268Orientation.signs 27 0x91a4a183a9b291b2b1a281a2a132a3212130321032b882b5b285a194a9b291b2213032b8928682b5b285b1838173a3b782b687a6b386)) = box12268_8_gram17_run0 := by decide +kernel

private theorem box12268_8_gram17_run : box12268_8_gram16_left.bind (run row12268Orientation.signs 27 0x91a4a183a9b291b2b1a281a2a132a3212130321032b882b5b285a194a9b291b2213032b8928682b5b285b1838173a3b782b687a6b386) = box12268_8_gram17_run0 :=
  box12268_8_gram17_run0_eq

def box12268_8_gram17 : Tree 12 := .close 27 0x91a4a183a9b291b2b1a281a2a132a3212130321032b882b5b285a194a9b291b2213032b8928682b5b285b1838173a3b782b687a6b386
private theorem box12268_8_gram17_checked : box12268_8_gram17.checkToFrom row12268Orientation.signs (fun _ => false) box12268_8_gram16_left = true :=
  Tree.checkToFrom_close_eq box12268_8_gram17_run (by decide +kernel)

private def box12268_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_8_gram16_right.bind (run row12268Orientation.signs 2 0xb2969286))).map Grid.toRows)
private def box12268_8_gram18_run0 : Option (Grid 12) := box12268_8_gram18_run0Rows.map Grid.ofRows
private theorem box12268_8_gram18_run0_eq : (box12268_8_gram16_right.bind (run row12268Orientation.signs 2 0xb2969286)) = box12268_8_gram18_run0 := by decide +kernel

private theorem box12268_8_gram18_run : box12268_8_gram16_right.bind (run row12268Orientation.signs 2 0xb2969286) = box12268_8_gram18_run0 :=
  box12268_8_gram18_run0_eq

private def box12268_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_8_gram18_run0 0 0 6 11 (-91561698861648) false).map Grid.toRows)
private def box12268_8_gram18_left : Option (Grid 12) := box12268_8_gram18_leftRows.map Grid.ofRows
private theorem box12268_8_gram18_left_eq : splitChild? row12268Orientation.signs box12268_8_gram18_run0 0 0 6 11 (-91561698861648) false = box12268_8_gram18_left := by decide +kernel

private def box12268_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_8_gram18_run0 0 0 6 11 (-91561698861648) true).map Grid.toRows)
private def box12268_8_gram18_right : Option (Grid 12) := box12268_8_gram18_rightRows.map Grid.ofRows
private theorem box12268_8_gram18_right_eq : splitChild? row12268Orientation.signs box12268_8_gram18_run0 0 0 6 11 (-91561698861648) true = box12268_8_gram18_right := by decide +kernel

private def box12268_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_8_gram18_left.bind (run row12268Orientation.signs 31 0xa194a183a9b291b2b1a281a2a132a3212130321032b882b5b285a194a9b291b2213032b8928682b5b285b1838173a3b7a9b6a7b687b692b682b6b38682b5))).map Grid.toRows)
private def box12268_8_gram19_run0 : Option (Grid 12) := box12268_8_gram19_run0Rows.map Grid.ofRows
private theorem box12268_8_gram19_run0_eq : (box12268_8_gram18_left.bind (run row12268Orientation.signs 31 0xa194a183a9b291b2b1a281a2a132a3212130321032b882b5b285a194a9b291b2213032b8928682b5b285b1838173a3b7a9b6a7b687b692b682b6b38682b5)) = box12268_8_gram19_run0 := by decide +kernel

private theorem box12268_8_gram19_run : box12268_8_gram18_left.bind (run row12268Orientation.signs 31 0xa194a183a9b291b2b1a281a2a132a3212130321032b882b5b285a194a9b291b2213032b8928682b5b285b1838173a3b7a9b6a7b687b692b682b6b38682b5) = box12268_8_gram19_run0 :=
  box12268_8_gram19_run0_eq

def box12268_8_gram19 : Tree 12 := .close 31 0xa194a183a9b291b2b1a281a2a132a3212130321032b882b5b285a194a9b291b2213032b8928682b5b285b1838173a3b7a9b6a7b687b692b682b6b38682b5
private theorem box12268_8_gram19_checked : box12268_8_gram19.checkToFrom row12268Orientation.signs (fun _ => false) box12268_8_gram18_left = true :=
  Tree.checkToFrom_close_eq box12268_8_gram19_run (by decide +kernel)

private def box12268_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_8_gram18_right.bind (run row12268Orientation.signs 13 0x82b5b296928682b5b296928682b5a9b7a3b7a8b6a7b692b672b6))).map Grid.toRows)
private def box12268_8_gram20_run0 : Option (Grid 12) := box12268_8_gram20_run0Rows.map Grid.ofRows
private theorem box12268_8_gram20_run0_eq : (box12268_8_gram18_right.bind (run row12268Orientation.signs 13 0x82b5b296928682b5b296928682b5a9b7a3b7a8b6a7b692b672b6)) = box12268_8_gram20_run0 := by decide +kernel

private theorem box12268_8_gram20_run : box12268_8_gram18_right.bind (run row12268Orientation.signs 13 0x82b5b296928682b5b296928682b5a9b7a3b7a8b6a7b692b672b6) = box12268_8_gram20_run0 :=
  box12268_8_gram20_run0_eq

private def box12268_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_8_gram20_run0 0 0 6 8 (-80006588117722) false).map Grid.toRows)
private def box12268_8_gram20_left : Option (Grid 12) := box12268_8_gram20_leftRows.map Grid.ofRows
private theorem box12268_8_gram20_left_eq : splitChild? row12268Orientation.signs box12268_8_gram20_run0 0 0 6 8 (-80006588117722) false = box12268_8_gram20_left := by decide +kernel

private def box12268_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_8_gram20_run0 0 0 6 8 (-80006588117722) true).map Grid.toRows)
private def box12268_8_gram20_right : Option (Grid 12) := box12268_8_gram20_rightRows.map Grid.ofRows
private theorem box12268_8_gram20_right_eq : splitChild? row12268Orientation.signs box12268_8_gram20_run0 0 0 6 8 (-80006588117722) true = box12268_8_gram20_right := by decide +kernel

private def box12268_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_8_gram20_left.bind (run row12268Orientation.signs 32 0x97212130321032a8219772b6928682b5b28591a482a39172a1322130321032a821977296928682b5b29591a42130321021977296a9869586928682b5b28591a465b8a3b7a9b6a8b682b697a6b986a986b386a386))).map Grid.toRows)
private def box12268_8_gram21_run0 : Option (Grid 12) := box12268_8_gram21_run0Rows.map Grid.ofRows
private theorem box12268_8_gram21_run0_eq : (box12268_8_gram20_left.bind (run row12268Orientation.signs 32 0x97212130321032a8219772b6928682b5b28591a482a39172a1322130321032a821977296928682b5b29591a42130321021977296a9869586928682b5b28591a465b8a3b7a9b6a8b682b697a6b986a986b386a386)) = box12268_8_gram21_run0 := by decide +kernel

private def box12268_8_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_8_gram21_run0.bind (run row12268Orientation.signs 10 0x97212130321032a8219772b6928682b5b28591a4))).map Grid.toRows)
private def box12268_8_gram21_run32 : Option (Grid 12) := box12268_8_gram21_run32Rows.map Grid.ofRows
private theorem box12268_8_gram21_run32_eq : (box12268_8_gram21_run0.bind (run row12268Orientation.signs 10 0x97212130321032a8219772b6928682b5b28591a4)) = box12268_8_gram21_run32 := by decide +kernel

private theorem box12268_8_gram21_run : box12268_8_gram20_left.bind (run row12268Orientation.signs 42 0x97212130321032a8219772b6928682b5b28591a482a39172a1322130321032a821977296928682b5b29591a42130321021977296a9869586928682b5b28591a465b8a3b7a9b6a8b682b697a6b986a986b386a386) = box12268_8_gram21_run32 :=
  run_from_eq row12268Orientation.signs 32 10 0x97212130321032a8219772b6928682b5b28591a482a39172a1322130321032a821977296928682b5b29591a42130321021977296a9869586928682b5b28591a465b8a3b7a9b6a8b682b697a6b986a986b386a386 box12268_8_gram21_run0_eq (box12268_8_gram21_run32_eq)

def box12268_8_gram21 : Tree 12 := .close 42 0x97212130321032a8219772b6928682b5b28591a482a39172a1322130321032a821977296928682b5b29591a42130321021977296a9869586928682b5b28591a465b8a3b7a9b6a8b682b697a6b986a986b386a386
private theorem box12268_8_gram21_checked : box12268_8_gram21.checkToFrom row12268Orientation.signs (fun _ => false) box12268_8_gram20_left = true :=
  Tree.checkToFrom_close_eq box12268_8_gram21_run (by decide +kernel)

private def box12268_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_8_gram20_right.bind (run row12268Orientation.signs 22 0x972121303210219791a4a132213032102197729691a4213032a897a6a9869286826565b8a9b7a8b6b986a386))).map Grid.toRows)
private def box12268_8_gram22_run0 : Option (Grid 12) := box12268_8_gram22_run0Rows.map Grid.ofRows
private theorem box12268_8_gram22_run0_eq : (box12268_8_gram20_right.bind (run row12268Orientation.signs 22 0x972121303210219791a4a132213032102197729691a4213032a897a6a9869286826565b8a9b7a8b6b986a386)) = box12268_8_gram22_run0 := by decide +kernel

private theorem box12268_8_gram22_run : box12268_8_gram20_right.bind (run row12268Orientation.signs 22 0x972121303210219791a4a132213032102197729691a4213032a897a6a9869286826565b8a9b7a8b6b986a386) = box12268_8_gram22_run0 :=
  box12268_8_gram22_run0_eq

def box12268_8_gram22 : Tree 12 := .close 22 0x972121303210219791a4a132213032102197729691a4213032a897a6a9869286826565b8a9b7a8b6b986a386
private theorem box12268_8_gram22_checked : box12268_8_gram22.checkToFrom row12268Orientation.signs (fun _ => false) box12268_8_gram20_right = true :=
  Tree.checkToFrom_close_eq box12268_8_gram22_run (by decide +kernel)

def box12268_8_gram20 : Tree 12 := .split 13 0x82b5b296928682b5b296928682b5a9b7a3b7a8b6a7b692b672b6 6 8 (-80006588117722) box12268_8_gram21 box12268_8_gram22
private theorem box12268_8_gram20_checked : box12268_8_gram20.checkToFrom row12268Orientation.signs (fun _ => false) box12268_8_gram18_right = true :=
  Tree.checkToFrom_split_eq box12268_8_gram20_run box12268_8_gram20_left_eq box12268_8_gram20_right_eq box12268_8_gram21_checked box12268_8_gram22_checked

def box12268_8_gram18 : Tree 12 := .split 2 0xb2969286 6 11 (-91561698861648) box12268_8_gram19 box12268_8_gram20
private theorem box12268_8_gram18_checked : box12268_8_gram18.checkToFrom row12268Orientation.signs (fun _ => false) box12268_8_gram16_right = true :=
  Tree.checkToFrom_split_eq box12268_8_gram18_run box12268_8_gram18_left_eq box12268_8_gram18_right_eq box12268_8_gram19_checked box12268_8_gram20_checked

def box12268_8_gram16 : Tree 12 := .split 2 0xa7b6b386 6 8 (-91561698861648) box12268_8_gram17 box12268_8_gram18
private theorem box12268_8_gram16_checked : box12268_8_gram16.checkToFrom row12268Orientation.signs (fun _ => false) box12268_8_gram15_left = true :=
  Tree.checkToFrom_split_eq box12268_8_gram16_run box12268_8_gram16_left_eq box12268_8_gram16_right_eq box12268_8_gram17_checked box12268_8_gram18_checked

private def box12268_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_8_gram15_right.bind (run row12268Orientation.signs 32 0x321032a8a3b72197a8b6a7b692b672b697a6a2967296928682b5b28591a482a3927121303210b6a7a1972197928682b5b2a591a4a1838173a3b7a9b6a8b6a7b687b6a5b692b672b697a67296b3869286b6a7a9b6a7b6b6a765a7a7b6a9b7b6a7a7b6))).map Grid.toRows)
private def box12268_8_gram23_run0 : Option (Grid 12) := box12268_8_gram23_run0Rows.map Grid.ofRows
private theorem box12268_8_gram23_run0_eq : (box12268_8_gram15_right.bind (run row12268Orientation.signs 32 0x321032a8a3b72197a8b6a7b692b672b697a6a2967296928682b5b28591a482a3927121303210b6a7a1972197928682b5b2a591a4a1838173a3b7a9b6a8b6a7b687b6a5b692b672b697a67296b3869286b6a7a9b6a7b6b6a765a7a7b6a9b7b6a7a7b6)) = box12268_8_gram23_run0 := by decide +kernel

private def box12268_8_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_8_gram23_run0.bind (run row12268Orientation.signs 17 0x321032a8a3b72197a8b6a7b692b672b697a6a2967296928682b5b28591a482a39271))).map Grid.toRows)
private def box12268_8_gram23_run32 : Option (Grid 12) := box12268_8_gram23_run32Rows.map Grid.ofRows
private theorem box12268_8_gram23_run32_eq : (box12268_8_gram23_run0.bind (run row12268Orientation.signs 17 0x321032a8a3b72197a8b6a7b692b672b697a6a2967296928682b5b28591a482a39271)) = box12268_8_gram23_run32 := by decide +kernel

private theorem box12268_8_gram23_run : box12268_8_gram15_right.bind (run row12268Orientation.signs 49 0x321032a8a3b72197a8b6a7b692b672b697a6a2967296928682b5b28591a482a3927121303210b6a7a1972197928682b5b2a591a4a1838173a3b7a9b6a8b6a7b687b6a5b692b672b697a67296b3869286b6a7a9b6a7b6b6a765a7a7b6a9b7b6a7a7b6) = box12268_8_gram23_run32 :=
  run_from_eq row12268Orientation.signs 32 17 0x321032a8a3b72197a8b6a7b692b672b697a6a2967296928682b5b28591a482a3927121303210b6a7a1972197928682b5b2a591a4a1838173a3b7a9b6a8b6a7b687b6a5b692b672b697a67296b3869286b6a7a9b6a7b6b6a765a7a7b6a9b7b6a7a7b6 box12268_8_gram23_run0_eq (box12268_8_gram23_run32_eq)

def box12268_8_gram23 : Tree 12 := .close 49 0x321032a8a3b72197a8b6a7b692b672b697a6a2967296928682b5b28591a482a3927121303210b6a7a1972197928682b5b2a591a4a1838173a3b7a9b6a8b6a7b687b6a5b692b672b697a67296b3869286b6a7a9b6a7b6b6a765a7a7b6a9b7b6a7a7b6
private theorem box12268_8_gram23_checked : box12268_8_gram23.checkToFrom row12268Orientation.signs (fun _ => false) box12268_8_gram15_right = true :=
  Tree.checkToFrom_close_eq box12268_8_gram23_run (by decide +kernel)

def box12268_8_gram15 : Tree 12 := .split 0 0x0 6 11 (-68451477373796) box12268_8_gram16 box12268_8_gram23
private theorem box12268_8_gram15_checked : box12268_8_gram15.checkToFrom row12268Orientation.signs (fun _ => false) box12268_8_gram14_left = true :=
  Tree.checkToFrom_split_eq box12268_8_gram15_run box12268_8_gram15_left_eq box12268_8_gram15_right_eq box12268_8_gram16_checked box12268_8_gram23_checked

private theorem box12268_8_gram24_run : box12268_8_gram14_right.bind (run row12268Orientation.signs 0 0x0) = box12268_8_gram14_right :=
  run_from_zero row12268Orientation.signs 0 box12268_8_gram14_right

private def box12268_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_8_gram14_right 0 0 6 11 (-68451477373796) false).map Grid.toRows)
private def box12268_8_gram24_left : Option (Grid 12) := box12268_8_gram24_leftRows.map Grid.ofRows
private theorem box12268_8_gram24_left_eq : splitChild? row12268Orientation.signs box12268_8_gram14_right 0 0 6 11 (-68451477373796) false = box12268_8_gram24_left := by decide +kernel

private def box12268_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_8_gram14_right 0 0 6 11 (-68451477373796) true).map Grid.toRows)
private def box12268_8_gram24_right : Option (Grid 12) := box12268_8_gram24_rightRows.map Grid.ofRows
private theorem box12268_8_gram24_right_eq : splitChild? row12268Orientation.signs box12268_8_gram14_right 0 0 6 11 (-68451477373796) true = box12268_8_gram24_right := by decide +kernel

private def box12268_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_8_gram24_left.bind (run row12268Orientation.signs 1 0x64b9))).map Grid.toRows)
private def box12268_8_gram25_run0 : Option (Grid 12) := box12268_8_gram25_run0Rows.map Grid.ofRows
private theorem box12268_8_gram25_run0_eq : (box12268_8_gram24_left.bind (run row12268Orientation.signs 1 0x64b9)) = box12268_8_gram25_run0 := by decide +kernel

private theorem box12268_8_gram25_run : box12268_8_gram24_left.bind (run row12268Orientation.signs 1 0x64b9) = box12268_8_gram25_run0 :=
  box12268_8_gram25_run0_eq

private def box12268_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_8_gram25_run0 0 0 6 8 (-45341255885944) false).map Grid.toRows)
private def box12268_8_gram25_left : Option (Grid 12) := box12268_8_gram25_leftRows.map Grid.ofRows
private theorem box12268_8_gram25_left_eq : splitChild? row12268Orientation.signs box12268_8_gram25_run0 0 0 6 8 (-45341255885944) false = box12268_8_gram25_left := by decide +kernel

private def box12268_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_8_gram25_run0 0 0 6 8 (-45341255885944) true).map Grid.toRows)
private def box12268_8_gram25_right : Option (Grid 12) := box12268_8_gram25_rightRows.map Grid.ofRows
private theorem box12268_8_gram25_right_eq : splitChild? row12268Orientation.signs box12268_8_gram25_run0 0 0 6 8 (-45341255885944) true = box12268_8_gram25_right := by decide +kernel

private def box12268_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_8_gram25_left.bind (run row12268Orientation.signs 1 0xb386))).map Grid.toRows)
private def box12268_8_gram26_run0 : Option (Grid 12) := box12268_8_gram26_run0Rows.map Grid.ofRows
private theorem box12268_8_gram26_run0_eq : (box12268_8_gram25_left.bind (run row12268Orientation.signs 1 0xb386)) = box12268_8_gram26_run0 := by decide +kernel

private theorem box12268_8_gram26_run : box12268_8_gram25_left.bind (run row12268Orientation.signs 1 0xb386) = box12268_8_gram26_run0 :=
  box12268_8_gram26_run0_eq

private def box12268_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_8_gram26_run0 0 0 6 11 (-91561698861648) false).map Grid.toRows)
private def box12268_8_gram26_left : Option (Grid 12) := box12268_8_gram26_leftRows.map Grid.ofRows
private theorem box12268_8_gram26_left_eq : splitChild? row12268Orientation.signs box12268_8_gram26_run0 0 0 6 11 (-91561698861648) false = box12268_8_gram26_left := by decide +kernel

private def box12268_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_8_gram26_run0 0 0 6 11 (-91561698861648) true).map Grid.toRows)
private def box12268_8_gram26_right : Option (Grid 12) := box12268_8_gram26_rightRows.map Grid.ofRows
private theorem box12268_8_gram26_right_eq : splitChild? row12268Orientation.signs box12268_8_gram26_run0 0 0 6 11 (-91561698861648) true = box12268_8_gram26_right := by decide +kernel

private def box12268_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_8_gram26_left.bind (run row12268Orientation.signs 8 0xb28682b563b7a7b692b672b6b386b286))).map Grid.toRows)
private def box12268_8_gram27_run0 : Option (Grid 12) := box12268_8_gram27_run0Rows.map Grid.ofRows
private theorem box12268_8_gram27_run0_eq : (box12268_8_gram26_left.bind (run row12268Orientation.signs 8 0xb28682b563b7a7b692b672b6b386b286)) = box12268_8_gram27_run0 := by decide +kernel

private theorem box12268_8_gram27_run : box12268_8_gram26_left.bind (run row12268Orientation.signs 8 0xb28682b563b7a7b692b672b6b386b286) = box12268_8_gram27_run0 :=
  box12268_8_gram27_run0_eq

private def box12268_8_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_8_gram27_run0 0 0 6 8 (-56896366629870) false).map Grid.toRows)
private def box12268_8_gram27_left : Option (Grid 12) := box12268_8_gram27_leftRows.map Grid.ofRows
private theorem box12268_8_gram27_left_eq : splitChild? row12268Orientation.signs box12268_8_gram27_run0 0 0 6 8 (-56896366629870) false = box12268_8_gram27_left := by decide +kernel

private def box12268_8_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_8_gram27_run0 0 0 6 8 (-56896366629870) true).map Grid.toRows)
private def box12268_8_gram27_right : Option (Grid 12) := box12268_8_gram27_rightRows.map Grid.ofRows
private theorem box12268_8_gram27_right_eq : splitChild? row12268Orientation.signs box12268_8_gram27_run0 0 0 6 8 (-56896366629870) true = box12268_8_gram27_right := by decide +kernel

private def box12268_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_8_gram27_left.bind (run row12268Orientation.signs 32 0xa19491b2a13221303210b197219772969286328682b5b28591a4b1838173a1322130a3b797a687a6a296a986b386328682b5b285a9b763b7a8b682b6b986b386a38682b5))).map Grid.toRows)
private def box12268_8_gram28_run0 : Option (Grid 12) := box12268_8_gram28_run0Rows.map Grid.ofRows
private theorem box12268_8_gram28_run0_eq : (box12268_8_gram27_left.bind (run row12268Orientation.signs 32 0xa19491b2a13221303210b197219772969286328682b5b28591a4b1838173a1322130a3b797a687a6a296a986b386328682b5b285a9b763b7a8b682b6b986b386a38682b5)) = box12268_8_gram28_run0 := by decide +kernel

private def box12268_8_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_8_gram28_run0.bind (run row12268Orientation.signs 2 0xa19491b2))).map Grid.toRows)
private def box12268_8_gram28_run32 : Option (Grid 12) := box12268_8_gram28_run32Rows.map Grid.ofRows
private theorem box12268_8_gram28_run32_eq : (box12268_8_gram28_run0.bind (run row12268Orientation.signs 2 0xa19491b2)) = box12268_8_gram28_run32 := by decide +kernel

private theorem box12268_8_gram28_run : box12268_8_gram27_left.bind (run row12268Orientation.signs 34 0xa19491b2a13221303210b197219772969286328682b5b28591a4b1838173a1322130a3b797a687a6a296a986b386328682b5b285a9b763b7a8b682b6b986b386a38682b5) = box12268_8_gram28_run32 :=
  run_from_eq row12268Orientation.signs 32 2 0xa19491b2a13221303210b197219772969286328682b5b28591a4b1838173a1322130a3b797a687a6a296a986b386328682b5b285a9b763b7a8b682b6b986b386a38682b5 box12268_8_gram28_run0_eq (box12268_8_gram28_run32_eq)

def box12268_8_gram28 : Tree 12 := .close 34 0xa19491b2a13221303210b197219772969286328682b5b28591a4b1838173a1322130a3b797a687a6a296a986b386328682b5b285a9b763b7a8b682b6b986b386a38682b5
private theorem box12268_8_gram28_checked : box12268_8_gram28.checkToFrom row12268Orientation.signs (fun _ => false) box12268_8_gram27_left = true :=
  Tree.checkToFrom_close_eq box12268_8_gram28_run (by decide +kernel)

private def box12268_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_8_gram27_right.bind (run row12268Orientation.signs 25 0x312021b9328682b5b28591a48263321021b9b197a197b1a491a4a19791a497a6a986a9b6b2869286826565b8a9b7a8b6b986))).map Grid.toRows)
private def box12268_8_gram29_run0 : Option (Grid 12) := box12268_8_gram29_run0Rows.map Grid.ofRows
private theorem box12268_8_gram29_run0_eq : (box12268_8_gram27_right.bind (run row12268Orientation.signs 25 0x312021b9328682b5b28591a48263321021b9b197a197b1a491a4a19791a497a6a986a9b6b2869286826565b8a9b7a8b6b986)) = box12268_8_gram29_run0 := by decide +kernel

private theorem box12268_8_gram29_run : box12268_8_gram27_right.bind (run row12268Orientation.signs 25 0x312021b9328682b5b28591a48263321021b9b197a197b1a491a4a19791a497a6a986a9b6b2869286826565b8a9b7a8b6b986) = box12268_8_gram29_run0 :=
  box12268_8_gram29_run0_eq

def box12268_8_gram29 : Tree 12 := .close 25 0x312021b9328682b5b28591a48263321021b9b197a197b1a491a4a19791a497a6a986a9b6b2869286826565b8a9b7a8b6b986
private theorem box12268_8_gram29_checked : box12268_8_gram29.checkToFrom row12268Orientation.signs (fun _ => false) box12268_8_gram27_right = true :=
  Tree.checkToFrom_close_eq box12268_8_gram29_run (by decide +kernel)

def box12268_8_gram27 : Tree 12 := .split 8 0xb28682b563b7a7b692b672b6b386b286 6 8 (-56896366629870) box12268_8_gram28 box12268_8_gram29
private theorem box12268_8_gram27_checked : box12268_8_gram27.checkToFrom row12268Orientation.signs (fun _ => false) box12268_8_gram26_left = true :=
  Tree.checkToFrom_split_eq box12268_8_gram27_run box12268_8_gram27_left_eq box12268_8_gram27_right_eq box12268_8_gram28_checked box12268_8_gram29_checked

private def box12268_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_8_gram26_right.bind (run row12268Orientation.signs 2 0xa7b672b6))).map Grid.toRows)
private def box12268_8_gram30_run0 : Option (Grid 12) := box12268_8_gram30_run0Rows.map Grid.ofRows
private theorem box12268_8_gram30_run0_eq : (box12268_8_gram26_right.bind (run row12268Orientation.signs 2 0xa7b672b6)) = box12268_8_gram30_run0 := by decide +kernel

private theorem box12268_8_gram30_run : box12268_8_gram26_right.bind (run row12268Orientation.signs 2 0xa7b672b6) = box12268_8_gram30_run0 :=
  box12268_8_gram30_run0_eq

private def box12268_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_8_gram30_run0 0 0 6 8 (-56896366629870) false).map Grid.toRows)
private def box12268_8_gram30_left : Option (Grid 12) := box12268_8_gram30_leftRows.map Grid.ofRows
private theorem box12268_8_gram30_left_eq : splitChild? row12268Orientation.signs box12268_8_gram30_run0 0 0 6 8 (-56896366629870) false = box12268_8_gram30_left := by decide +kernel

private def box12268_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_8_gram30_run0 0 0 6 8 (-56896366629870) true).map Grid.toRows)
private def box12268_8_gram30_right : Option (Grid 12) := box12268_8_gram30_rightRows.map Grid.ofRows
private theorem box12268_8_gram30_right_eq : splitChild? row12268Orientation.signs box12268_8_gram30_run0 0 0 6 8 (-56896366629870) true = box12268_8_gram30_right := by decide +kernel

private def box12268_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_8_gram30_left.bind (run row12268Orientation.signs 23 0xa194a18391a281a2a32121303210a1949172213032a87296a986a2869286826565b8a9b7a3b7a8b6b986b386a386))).map Grid.toRows)
private def box12268_8_gram31_run0 : Option (Grid 12) := box12268_8_gram31_run0Rows.map Grid.ofRows
private theorem box12268_8_gram31_run0_eq : (box12268_8_gram30_left.bind (run row12268Orientation.signs 23 0xa194a18391a281a2a32121303210a1949172213032a87296a986a2869286826565b8a9b7a3b7a8b6b986b386a386)) = box12268_8_gram31_run0 := by decide +kernel

private theorem box12268_8_gram31_run : box12268_8_gram30_left.bind (run row12268Orientation.signs 23 0xa194a18391a281a2a32121303210a1949172213032a87296a986a2869286826565b8a9b7a3b7a8b6b986b386a386) = box12268_8_gram31_run0 :=
  box12268_8_gram31_run0_eq

def box12268_8_gram31 : Tree 12 := .close 23 0xa194a18391a281a2a32121303210a1949172213032a87296a986a2869286826565b8a9b7a3b7a8b6b986b386a386
private theorem box12268_8_gram31_checked : box12268_8_gram31.checkToFrom row12268Orientation.signs (fun _ => false) box12268_8_gram30_left = true :=
  Tree.checkToFrom_close_eq box12268_8_gram31_run (by decide +kernel)

private def box12268_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_8_gram30_right.bind (run row12268Orientation.signs 32 0xa19491a2a132a9212130321032a891a4a194a18391a281a2a321a19491a2a13221303210a375a1949172213032a87296a586a2869286826565b8a9b7a3b7a8b6b986a986))).map Grid.toRows)
private def box12268_8_gram32_run0 : Option (Grid 12) := box12268_8_gram32_run0Rows.map Grid.ofRows
private theorem box12268_8_gram32_run0_eq : (box12268_8_gram30_right.bind (run row12268Orientation.signs 32 0xa19491a2a132a9212130321032a891a4a194a18391a281a2a321a19491a2a13221303210a375a1949172213032a87296a586a2869286826565b8a9b7a3b7a8b6b986a986)) = box12268_8_gram32_run0 := by decide +kernel

private def box12268_8_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_8_gram32_run0.bind (run row12268Orientation.signs 2 0xa19491a2))).map Grid.toRows)
private def box12268_8_gram32_run32 : Option (Grid 12) := box12268_8_gram32_run32Rows.map Grid.ofRows
private theorem box12268_8_gram32_run32_eq : (box12268_8_gram32_run0.bind (run row12268Orientation.signs 2 0xa19491a2)) = box12268_8_gram32_run32 := by decide +kernel

private theorem box12268_8_gram32_run : box12268_8_gram30_right.bind (run row12268Orientation.signs 34 0xa19491a2a132a9212130321032a891a4a194a18391a281a2a321a19491a2a13221303210a375a1949172213032a87296a586a2869286826565b8a9b7a3b7a8b6b986a986) = box12268_8_gram32_run32 :=
  run_from_eq row12268Orientation.signs 32 2 0xa19491a2a132a9212130321032a891a4a194a18391a281a2a321a19491a2a13221303210a375a1949172213032a87296a586a2869286826565b8a9b7a3b7a8b6b986a986 box12268_8_gram32_run0_eq (box12268_8_gram32_run32_eq)

def box12268_8_gram32 : Tree 12 := .close 34 0xa19491a2a132a9212130321032a891a4a194a18391a281a2a321a19491a2a13221303210a375a1949172213032a87296a586a2869286826565b8a9b7a3b7a8b6b986a986
private theorem box12268_8_gram32_checked : box12268_8_gram32.checkToFrom row12268Orientation.signs (fun _ => false) box12268_8_gram30_right = true :=
  Tree.checkToFrom_close_eq box12268_8_gram32_run (by decide +kernel)

def box12268_8_gram30 : Tree 12 := .split 2 0xa7b672b6 6 8 (-56896366629870) box12268_8_gram31 box12268_8_gram32
private theorem box12268_8_gram30_checked : box12268_8_gram30.checkToFrom row12268Orientation.signs (fun _ => false) box12268_8_gram26_right = true :=
  Tree.checkToFrom_split_eq box12268_8_gram30_run box12268_8_gram30_left_eq box12268_8_gram30_right_eq box12268_8_gram31_checked box12268_8_gram32_checked

def box12268_8_gram26 : Tree 12 := .split 1 0xb386 6 11 (-91561698861648) box12268_8_gram27 box12268_8_gram30
private theorem box12268_8_gram26_checked : box12268_8_gram26.checkToFrom row12268Orientation.signs (fun _ => false) box12268_8_gram25_left = true :=
  Tree.checkToFrom_split_eq box12268_8_gram26_run box12268_8_gram26_left_eq box12268_8_gram26_right_eq box12268_8_gram27_checked box12268_8_gram30_checked

private theorem box12268_8_gram33_run : box12268_8_gram25_right.bind (run row12268Orientation.signs 0 0x0) = box12268_8_gram25_right :=
  run_from_zero row12268Orientation.signs 0 box12268_8_gram25_right

private def box12268_8_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_8_gram25_right 0 0 6 11 (-91561698861648) false).map Grid.toRows)
private def box12268_8_gram33_left : Option (Grid 12) := box12268_8_gram33_leftRows.map Grid.ofRows
private theorem box12268_8_gram33_left_eq : splitChild? row12268Orientation.signs box12268_8_gram25_right 0 0 6 11 (-91561698861648) false = box12268_8_gram33_left := by decide +kernel

private def box12268_8_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_8_gram25_right 0 0 6 11 (-91561698861648) true).map Grid.toRows)
private def box12268_8_gram33_right : Option (Grid 12) := box12268_8_gram33_rightRows.map Grid.ofRows
private theorem box12268_8_gram33_right_eq : splitChild? row12268Orientation.signs box12268_8_gram25_right 0 0 6 11 (-91561698861648) true = box12268_8_gram33_right := by decide +kernel

private def box12268_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_8_gram33_left.bind (run row12268Orientation.signs 3 0x63b7a7b6b386))).map Grid.toRows)
private def box12268_8_gram34_run0 : Option (Grid 12) := box12268_8_gram34_run0Rows.map Grid.ofRows
private theorem box12268_8_gram34_run0_eq : (box12268_8_gram33_left.bind (run row12268Orientation.signs 3 0x63b7a7b6b386)) = box12268_8_gram34_run0 := by decide +kernel

private theorem box12268_8_gram34_run : box12268_8_gram33_left.bind (run row12268Orientation.signs 3 0x63b7a7b6b386) = box12268_8_gram34_run0 :=
  box12268_8_gram34_run0_eq

private def box12268_8_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_8_gram34_run0 0 0 6 8 (-33786145142018) false).map Grid.toRows)
private def box12268_8_gram34_left : Option (Grid 12) := box12268_8_gram34_leftRows.map Grid.ofRows
private theorem box12268_8_gram34_left_eq : splitChild? row12268Orientation.signs box12268_8_gram34_run0 0 0 6 8 (-33786145142018) false = box12268_8_gram34_left := by decide +kernel

private def box12268_8_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_8_gram34_run0 0 0 6 8 (-33786145142018) true).map Grid.toRows)
private def box12268_8_gram34_right : Option (Grid 12) := box12268_8_gram34_rightRows.map Grid.ofRows
private theorem box12268_8_gram34_right_eq : splitChild? row12268Orientation.signs box12268_8_gram34_run0 0 0 6 8 (-33786145142018) true = box12268_8_gram34_right := by decide +kernel

private def box12268_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_8_gram34_left.bind (run row12268Orientation.signs 10 0x2130a2863286826565b8a9b763b7a8b6b986b386))).map Grid.toRows)
private def box12268_8_gram35_run0 : Option (Grid 12) := box12268_8_gram35_run0Rows.map Grid.ofRows
private theorem box12268_8_gram35_run0_eq : (box12268_8_gram34_left.bind (run row12268Orientation.signs 10 0x2130a2863286826565b8a9b763b7a8b6b986b386)) = box12268_8_gram35_run0 := by decide +kernel

private theorem box12268_8_gram35_run : box12268_8_gram34_left.bind (run row12268Orientation.signs 10 0x2130a2863286826565b8a9b763b7a8b6b986b386) = box12268_8_gram35_run0 :=
  box12268_8_gram35_run0_eq

private def box12268_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_8_gram35_run0 0 0 6 11 (-103116809605574) false).map Grid.toRows)
private def box12268_8_gram35_left : Option (Grid 12) := box12268_8_gram35_leftRows.map Grid.ofRows
private theorem box12268_8_gram35_left_eq : splitChild? row12268Orientation.signs box12268_8_gram35_run0 0 0 6 11 (-103116809605574) false = box12268_8_gram35_left := by decide +kernel

private def box12268_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_8_gram35_run0 0 0 6 11 (-103116809605574) true).map Grid.toRows)
private def box12268_8_gram35_right : Option (Grid 12) := box12268_8_gram35_rightRows.map Grid.ofRows
private theorem box12268_8_gram35_right_eq : splitChild? row12268Orientation.signs box12268_8_gram35_run0 0 0 6 11 (-103116809605574) true = box12268_8_gram35_right := by decide +kernel

private def box12268_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_8_gram35_left.bind (run row12268Orientation.signs 20 0x321021b9b19797a6b286928632868265b1a491a4a132213065b8a3b763b7a9b6a7b6b986b3863210))).map Grid.toRows)
private def box12268_8_gram36_run0 : Option (Grid 12) := box12268_8_gram36_run0Rows.map Grid.ofRows
private theorem box12268_8_gram36_run0_eq : (box12268_8_gram35_left.bind (run row12268Orientation.signs 20 0x321021b9b19797a6b286928632868265b1a491a4a132213065b8a3b763b7a9b6a7b6b986b3863210)) = box12268_8_gram36_run0 := by decide +kernel

private theorem box12268_8_gram36_run : box12268_8_gram35_left.bind (run row12268Orientation.signs 20 0x321021b9b19797a6b286928632868265b1a491a4a132213065b8a3b763b7a9b6a7b6b986b3863210) = box12268_8_gram36_run0 :=
  box12268_8_gram36_run0_eq

def box12268_8_gram36 : Tree 12 := .close 20 0x321021b9b19797a6b286928632868265b1a491a4a132213065b8a3b763b7a9b6a7b6b986b3863210
private theorem box12268_8_gram36_checked : box12268_8_gram36.checkToFrom row12268Orientation.signs (fun _ => false) box12268_8_gram35_left = true :=
  Tree.checkToFrom_close_eq box12268_8_gram36_run (by decide +kernel)

private def box12268_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_8_gram35_right.bind (run row12268Orientation.signs 21 0x321021b932a8b197a2869286826591a4b1a2a132213065b832a8a3b7a9b6a8b6a7b6b986b386b2863210))).map Grid.toRows)
private def box12268_8_gram37_run0 : Option (Grid 12) := box12268_8_gram37_run0Rows.map Grid.ofRows
private theorem box12268_8_gram37_run0_eq : (box12268_8_gram35_right.bind (run row12268Orientation.signs 21 0x321021b932a8b197a2869286826591a4b1a2a132213065b832a8a3b7a9b6a8b6a7b6b986b386b2863210)) = box12268_8_gram37_run0 := by decide +kernel

private theorem box12268_8_gram37_run : box12268_8_gram35_right.bind (run row12268Orientation.signs 21 0x321021b932a8b197a2869286826591a4b1a2a132213065b832a8a3b7a9b6a8b6a7b6b986b386b2863210) = box12268_8_gram37_run0 :=
  box12268_8_gram37_run0_eq

def box12268_8_gram37 : Tree 12 := .close 21 0x321021b932a8b197a2869286826591a4b1a2a132213065b832a8a3b7a9b6a8b6a7b6b986b386b2863210
private theorem box12268_8_gram37_checked : box12268_8_gram37.checkToFrom row12268Orientation.signs (fun _ => false) box12268_8_gram35_right = true :=
  Tree.checkToFrom_close_eq box12268_8_gram37_run (by decide +kernel)

def box12268_8_gram35 : Tree 12 := .split 10 0x2130a2863286826565b8a9b763b7a8b6b986b386 6 11 (-103116809605574) box12268_8_gram36 box12268_8_gram37
private theorem box12268_8_gram35_checked : box12268_8_gram35.checkToFrom row12268Orientation.signs (fun _ => false) box12268_8_gram34_left = true :=
  Tree.checkToFrom_split_eq box12268_8_gram35_run box12268_8_gram35_left_eq box12268_8_gram35_right_eq box12268_8_gram36_checked box12268_8_gram37_checked

private def box12268_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_8_gram34_right.bind (run row12268Orientation.signs 13 0x2130b120b086b0a8a086a0766082b286a2863286826565b8a8b6))).map Grid.toRows)
private def box12268_8_gram38_run0 : Option (Grid 12) := box12268_8_gram38_run0Rows.map Grid.ofRows
private theorem box12268_8_gram38_run0_eq : (box12268_8_gram34_right.bind (run row12268Orientation.signs 13 0x2130b120b086b0a8a086a0766082b286a2863286826565b8a8b6)) = box12268_8_gram38_run0 := by decide +kernel

private theorem box12268_8_gram38_run : box12268_8_gram34_right.bind (run row12268Orientation.signs 13 0x2130b120b086b0a8a086a0766082b286a2863286826565b8a8b6) = box12268_8_gram38_run0 :=
  box12268_8_gram38_run0_eq

private def box12268_8_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_8_gram38_run0 0 0 6 11 (-103116809605574) false).map Grid.toRows)
private def box12268_8_gram38_left : Option (Grid 12) := box12268_8_gram38_leftRows.map Grid.ofRows
private theorem box12268_8_gram38_left_eq : splitChild? row12268Orientation.signs box12268_8_gram38_run0 0 0 6 11 (-103116809605574) false = box12268_8_gram38_left := by decide +kernel

private def box12268_8_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_8_gram38_run0 0 0 6 11 (-103116809605574) true).map Grid.toRows)
private def box12268_8_gram38_right : Option (Grid 12) := box12268_8_gram38_rightRows.map Grid.ofRows
private theorem box12268_8_gram38_right_eq : splitChild? row12268Orientation.signs box12268_8_gram38_run0 0 0 6 11 (-103116809605574) true = box12268_8_gram38_right := by decide +kernel

private def box12268_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_8_gram38_left.bind (run row12268Orientation.signs 32 0xa17661a4a194718391b281a2a142a13242a0613021303210a3b763b7b197a9b697a687a64296a986b386b286a286928632868265213064ba64b965b863b7b387a8b6a7b687b6b986b3863210))).map Grid.toRows)
private def box12268_8_gram39_run0 : Option (Grid 12) := box12268_8_gram39_run0Rows.map Grid.ofRows
private theorem box12268_8_gram39_run0_eq : (box12268_8_gram38_left.bind (run row12268Orientation.signs 32 0xa17661a4a194718391b281a2a142a13242a0613021303210a3b763b7b197a9b697a687a64296a986b386b286a286928632868265213064ba64b965b863b7b387a8b6a7b687b6b986b3863210)) = box12268_8_gram39_run0 := by decide +kernel

private def box12268_8_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_8_gram39_run0.bind (run row12268Orientation.signs 6 0xa17661a4a194718391b281a2))).map Grid.toRows)
private def box12268_8_gram39_run32 : Option (Grid 12) := box12268_8_gram39_run32Rows.map Grid.ofRows
private theorem box12268_8_gram39_run32_eq : (box12268_8_gram39_run0.bind (run row12268Orientation.signs 6 0xa17661a4a194718391b281a2)) = box12268_8_gram39_run32 := by decide +kernel

private theorem box12268_8_gram39_run : box12268_8_gram38_left.bind (run row12268Orientation.signs 38 0xa17661a4a194718391b281a2a142a13242a0613021303210a3b763b7b197a9b697a687a64296a986b386b286a286928632868265213064ba64b965b863b7b387a8b6a7b687b6b986b3863210) = box12268_8_gram39_run32 :=
  run_from_eq row12268Orientation.signs 32 6 0xa17661a4a194718391b281a2a142a13242a0613021303210a3b763b7b197a9b697a687a64296a986b386b286a286928632868265213064ba64b965b863b7b387a8b6a7b687b6b986b3863210 box12268_8_gram39_run0_eq (box12268_8_gram39_run32_eq)

def box12268_8_gram39 : Tree 12 := .close 38 0xa17661a4a194718391b281a2a142a13242a0613021303210a3b763b7b197a9b697a687a64296a986b386b286a286928632868265213064ba64b965b863b7b387a8b6a7b687b6b986b3863210
private theorem box12268_8_gram39_checked : box12268_8_gram39.checkToFrom row12268Orientation.signs (fun _ => false) box12268_8_gram38_left = true :=
  Tree.checkToFrom_close_eq box12268_8_gram39_run (by decide +kernel)

private def box12268_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_8_gram38_right.bind (run row12268Orientation.signs 32 0xb1a2b192a182a142927142a02130321072ba81b932a8b1974296a386b286a2869286826591a4a132213064b965b832a8a9b7a3b763b7a8b6a7b697b672b6b986b3863210))).map Grid.toRows)
private def box12268_8_gram40_run0 : Option (Grid 12) := box12268_8_gram40_run0Rows.map Grid.ofRows
private theorem box12268_8_gram40_run0_eq : (box12268_8_gram38_right.bind (run row12268Orientation.signs 32 0xb1a2b192a182a142927142a02130321072ba81b932a8b1974296a386b286a2869286826591a4a132213064b965b832a8a9b7a3b763b7a8b6a7b697b672b6b986b3863210)) = box12268_8_gram40_run0 := by decide +kernel

private def box12268_8_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_8_gram40_run0.bind (run row12268Orientation.signs 2 0xb1a2b192))).map Grid.toRows)
private def box12268_8_gram40_run32 : Option (Grid 12) := box12268_8_gram40_run32Rows.map Grid.ofRows
private theorem box12268_8_gram40_run32_eq : (box12268_8_gram40_run0.bind (run row12268Orientation.signs 2 0xb1a2b192)) = box12268_8_gram40_run32 := by decide +kernel

private theorem box12268_8_gram40_run : box12268_8_gram38_right.bind (run row12268Orientation.signs 34 0xb1a2b192a182a142927142a02130321072ba81b932a8b1974296a386b286a2869286826591a4a132213064b965b832a8a9b7a3b763b7a8b6a7b697b672b6b986b3863210) = box12268_8_gram40_run32 :=
  run_from_eq row12268Orientation.signs 32 2 0xb1a2b192a182a142927142a02130321072ba81b932a8b1974296a386b286a2869286826591a4a132213064b965b832a8a9b7a3b763b7a8b6a7b697b672b6b986b3863210 box12268_8_gram40_run0_eq (box12268_8_gram40_run32_eq)

def box12268_8_gram40 : Tree 12 := .close 34 0xb1a2b192a182a142927142a02130321072ba81b932a8b1974296a386b286a2869286826591a4a132213064b965b832a8a9b7a3b763b7a8b6a7b697b672b6b986b3863210
private theorem box12268_8_gram40_checked : box12268_8_gram40.checkToFrom row12268Orientation.signs (fun _ => false) box12268_8_gram38_right = true :=
  Tree.checkToFrom_close_eq box12268_8_gram40_run (by decide +kernel)

def box12268_8_gram38 : Tree 12 := .split 13 0x2130b120b086b0a8a086a0766082b286a2863286826565b8a8b6 6 11 (-103116809605574) box12268_8_gram39 box12268_8_gram40
private theorem box12268_8_gram38_checked : box12268_8_gram38.checkToFrom row12268Orientation.signs (fun _ => false) box12268_8_gram34_right = true :=
  Tree.checkToFrom_split_eq box12268_8_gram38_run box12268_8_gram38_left_eq box12268_8_gram38_right_eq box12268_8_gram39_checked box12268_8_gram40_checked

def box12268_8_gram34 : Tree 12 := .split 3 0x63b7a7b6b386 6 8 (-33786145142018) box12268_8_gram35 box12268_8_gram38
private theorem box12268_8_gram34_checked : box12268_8_gram34.checkToFrom row12268Orientation.signs (fun _ => false) box12268_8_gram33_left = true :=
  Tree.checkToFrom_split_eq box12268_8_gram34_run box12268_8_gram34_left_eq box12268_8_gram34_right_eq box12268_8_gram35_checked box12268_8_gram38_checked

private def box12268_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_8_gram33_right.bind (run row12268Orientation.signs 4 0x65b8a9b7a3b7a7b6))).map Grid.toRows)
private def box12268_8_gram41_run0 : Option (Grid 12) := box12268_8_gram41_run0Rows.map Grid.ofRows
private theorem box12268_8_gram41_run0_eq : (box12268_8_gram33_right.bind (run row12268Orientation.signs 4 0x65b8a9b7a3b7a7b6)) = box12268_8_gram41_run0 := by decide +kernel

private theorem box12268_8_gram41_run : box12268_8_gram33_right.bind (run row12268Orientation.signs 4 0x65b8a9b7a3b7a7b6) = box12268_8_gram41_run0 :=
  box12268_8_gram41_run0_eq

private def box12268_8_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_8_gram41_run0 0 0 6 8 (-33786145142018) false).map Grid.toRows)
private def box12268_8_gram41_left : Option (Grid 12) := box12268_8_gram41_leftRows.map Grid.ofRows
private theorem box12268_8_gram41_left_eq : splitChild? row12268Orientation.signs box12268_8_gram41_run0 0 0 6 8 (-33786145142018) false = box12268_8_gram41_left := by decide +kernel

private def box12268_8_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_8_gram41_run0 0 0 6 8 (-33786145142018) true).map Grid.toRows)
private def box12268_8_gram41_right : Option (Grid 12) := box12268_8_gram41_rightRows.map Grid.ofRows
private theorem box12268_8_gram41_right_eq : splitChild? row12268Orientation.signs box12268_8_gram41_run0 0 0 6 8 (-33786145142018) true = box12268_8_gram41_right := by decide +kernel

private def box12268_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_8_gram41_left.bind (run row12268Orientation.signs 32 0x21b9b1a6b186b28591a461a4a19482a3a1b291a281a2b192a321213061203210b197b186b1a491a461a4a19491a281a2a14242a02130a120321032a8a086a076a3756082213032a84296a586b286a2869286a375826565b8a8b6a986a586))).map Grid.toRows)
private def box12268_8_gram42_run0 : Option (Grid 12) := box12268_8_gram42_run0Rows.map Grid.ofRows
private theorem box12268_8_gram42_run0_eq : (box12268_8_gram41_left.bind (run row12268Orientation.signs 32 0x21b9b1a6b186b28591a461a4a19482a3a1b291a281a2b192a321213061203210b197b186b1a491a461a4a19491a281a2a14242a02130a120321032a8a086a076a3756082213032a84296a586b286a2869286a375826565b8a8b6a986a586)) = box12268_8_gram42_run0 := by decide +kernel

private def box12268_8_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_8_gram42_run0.bind (run row12268Orientation.signs 15 0x21b9b1a6b186b28591a461a4a19482a3a1b291a281a2b192a32121306120))).map Grid.toRows)
private def box12268_8_gram42_run32 : Option (Grid 12) := box12268_8_gram42_run32Rows.map Grid.ofRows
private theorem box12268_8_gram42_run32_eq : (box12268_8_gram42_run0.bind (run row12268Orientation.signs 15 0x21b9b1a6b186b28591a461a4a19482a3a1b291a281a2b192a32121306120)) = box12268_8_gram42_run32 := by decide +kernel

private theorem box12268_8_gram42_run : box12268_8_gram41_left.bind (run row12268Orientation.signs 47 0x21b9b1a6b186b28591a461a4a19482a3a1b291a281a2b192a321213061203210b197b186b1a491a461a4a19491a281a2a14242a02130a120321032a8a086a076a3756082213032a84296a586b286a2869286a375826565b8a8b6a986a586) = box12268_8_gram42_run32 :=
  run_from_eq row12268Orientation.signs 32 15 0x21b9b1a6b186b28591a461a4a19482a3a1b291a281a2b192a321213061203210b197b186b1a491a461a4a19491a281a2a14242a02130a120321032a8a086a076a3756082213032a84296a586b286a2869286a375826565b8a8b6a986a586 box12268_8_gram42_run0_eq (box12268_8_gram42_run32_eq)

def box12268_8_gram42 : Tree 12 := .close 47 0x21b9b1a6b186b28591a461a4a19482a3a1b291a281a2b192a321213061203210b197b186b1a491a461a4a19491a281a2a14242a02130a120321032a8a086a076a3756082213032a84296a586b286a2869286a375826565b8a8b6a986a586
private theorem box12268_8_gram42_checked : box12268_8_gram42.checkToFrom row12268Orientation.signs (fun _ => false) box12268_8_gram41_left = true :=
  Tree.checkToFrom_close_eq box12268_8_gram42_run (by decide +kernel)

private def box12268_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_8_gram41_right.bind (run row12268Orientation.signs 32 0xa210a1b6b1962196a086b17691a4a194619491b2b1926152605292712130a1203210b19751975186508691a461a481a22130b120a12061205120321032a8b086a086a3756082a062b052213032a872b6a586b286a28692865086a37582656082605264b965b8a9b7a8b697b6b986a5868265))).map Grid.toRows)
private def box12268_8_gram43_run0 : Option (Grid 12) := box12268_8_gram43_run0Rows.map Grid.ofRows
private theorem box12268_8_gram43_run0_eq : (box12268_8_gram41_right.bind (run row12268Orientation.signs 32 0xa210a1b6b1962196a086b17691a4a194619491b2b1926152605292712130a1203210b19751975186508691a461a481a22130b120a12061205120321032a8b086a086a3756082a062b052213032a872b6a586b286a28692865086a37582656082605264b965b8a9b7a8b697b6b986a5868265)) = box12268_8_gram43_run0 := by decide +kernel

private def box12268_8_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_8_gram43_run0.bind (run row12268Orientation.signs 25 0xa210a1b6b1962196a086b17691a4a194619491b2b1926152605292712130a1203210b19751975186508691a461a481a22130))).map Grid.toRows)
private def box12268_8_gram43_run32 : Option (Grid 12) := box12268_8_gram43_run32Rows.map Grid.ofRows
private theorem box12268_8_gram43_run32_eq : (box12268_8_gram43_run0.bind (run row12268Orientation.signs 25 0xa210a1b6b1962196a086b17691a4a194619491b2b1926152605292712130a1203210b19751975186508691a461a481a22130)) = box12268_8_gram43_run32 := by decide +kernel

private theorem box12268_8_gram43_run : box12268_8_gram41_right.bind (run row12268Orientation.signs 57 0xa210a1b6b1962196a086b17691a4a194619491b2b1926152605292712130a1203210b19751975186508691a461a481a22130b120a12061205120321032a8b086a086a3756082a062b052213032a872b6a586b286a28692865086a37582656082605264b965b8a9b7a8b697b6b986a5868265) = box12268_8_gram43_run32 :=
  run_from_eq row12268Orientation.signs 32 25 0xa210a1b6b1962196a086b17691a4a194619491b2b1926152605292712130a1203210b19751975186508691a461a481a22130b120a12061205120321032a8b086a086a3756082a062b052213032a872b6a586b286a28692865086a37582656082605264b965b8a9b7a8b697b6b986a5868265 box12268_8_gram43_run0_eq (box12268_8_gram43_run32_eq)

def box12268_8_gram43 : Tree 12 := .close 57 0xa210a1b6b1962196a086b17691a4a194619491b2b1926152605292712130a1203210b19751975186508691a461a481a22130b120a12061205120321032a8b086a086a3756082a062b052213032a872b6a586b286a28692865086a37582656082605264b965b8a9b7a8b697b6b986a5868265
private theorem box12268_8_gram43_checked : box12268_8_gram43.checkToFrom row12268Orientation.signs (fun _ => false) box12268_8_gram41_right = true :=
  Tree.checkToFrom_close_eq box12268_8_gram43_run (by decide +kernel)

def box12268_8_gram41 : Tree 12 := .split 4 0x65b8a9b7a3b7a7b6 6 8 (-33786145142018) box12268_8_gram42 box12268_8_gram43
private theorem box12268_8_gram41_checked : box12268_8_gram41.checkToFrom row12268Orientation.signs (fun _ => false) box12268_8_gram33_right = true :=
  Tree.checkToFrom_split_eq box12268_8_gram41_run box12268_8_gram41_left_eq box12268_8_gram41_right_eq box12268_8_gram42_checked box12268_8_gram43_checked

def box12268_8_gram33 : Tree 12 := .split 0 0x0 6 11 (-91561698861648) box12268_8_gram34 box12268_8_gram41
private theorem box12268_8_gram33_checked : box12268_8_gram33.checkToFrom row12268Orientation.signs (fun _ => false) box12268_8_gram25_right = true :=
  Tree.checkToFrom_split_eq box12268_8_gram33_run box12268_8_gram33_left_eq box12268_8_gram33_right_eq box12268_8_gram34_checked box12268_8_gram41_checked

def box12268_8_gram25 : Tree 12 := .split 1 0x64b9 6 8 (-45341255885944) box12268_8_gram26 box12268_8_gram33
private theorem box12268_8_gram25_checked : box12268_8_gram25.checkToFrom row12268Orientation.signs (fun _ => false) box12268_8_gram24_left = true :=
  Tree.checkToFrom_split_eq box12268_8_gram25_run box12268_8_gram25_left_eq box12268_8_gram25_right_eq box12268_8_gram26_checked box12268_8_gram33_checked

private def box12268_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_8_gram24_right.bind (run row12268Orientation.signs 32 0x61949162615251322130321061b964a932a85197219772b6b296a296a375826591a492712130321032a861b751b7b6a765a7b197a197a9b6a8b6a7b697a6a296a3758265b1a491a492712130321032a8b6a765a7a197a9b6a8b6a7b6a5b672b697a6a37582659174213074ba74a932a8b6a765a7a9b6a8b6a7b6a5b697a674a6a375826591a464a9b6a765a7a9b6a7b6a5b6b6a765a7a7b6b6a7a7b6b6a7a7b665b8a9b7b6a7a7b6))).map Grid.toRows)
private def box12268_8_gram44_run0 : Option (Grid 12) := box12268_8_gram44_run0Rows.map Grid.ofRows
private theorem box12268_8_gram44_run0_eq : (box12268_8_gram24_right.bind (run row12268Orientation.signs 32 0x61949162615251322130321061b964a932a85197219772b6b296a296a375826591a492712130321032a861b751b7b6a765a7b197a197a9b6a8b6a7b697a6a296a3758265b1a491a492712130321032a8b6a765a7a197a9b6a8b6a7b6a5b672b697a6a37582659174213074ba74a932a8b6a765a7a9b6a8b6a7b6a5b697a674a6a375826591a464a9b6a765a7a9b6a7b6a5b6b6a765a7a7b6b6a7a7b6b6a7a7b665b8a9b7b6a7a7b6)) = box12268_8_gram44_run0 := by decide +kernel

private def box12268_8_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_8_gram44_run0.bind (run row12268Orientation.signs 32 0x61949162615251322130321061b964a932a85197219772b6b296a296a375826591a492712130321032a861b751b7b6a765a7b197a197a9b6a8b6a7b697a6a296a3758265b1a491a492712130321032a8b6a765a7a197a9b6a8b6a7b6a5b672b697a6a37582659174))).map Grid.toRows)
private def box12268_8_gram44_run32 : Option (Grid 12) := box12268_8_gram44_run32Rows.map Grid.ofRows
private theorem box12268_8_gram44_run32_eq : (box12268_8_gram44_run0.bind (run row12268Orientation.signs 32 0x61949162615251322130321061b964a932a85197219772b6b296a296a375826591a492712130321032a861b751b7b6a765a7b197a197a9b6a8b6a7b697a6a296a3758265b1a491a492712130321032a8b6a765a7a197a9b6a8b6a7b6a5b672b697a6a37582659174)) = box12268_8_gram44_run32 := by decide +kernel

private def box12268_8_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_8_gram44_run32.bind (run row12268Orientation.signs 20 0x61949162615251322130321061b964a932a85197219772b6b296a296a375826591a4927121303210))).map Grid.toRows)
private def box12268_8_gram44_run64 : Option (Grid 12) := box12268_8_gram44_run64Rows.map Grid.ofRows
private theorem box12268_8_gram44_run64_eq : (box12268_8_gram44_run32.bind (run row12268Orientation.signs 20 0x61949162615251322130321061b964a932a85197219772b6b296a296a375826591a4927121303210)) = box12268_8_gram44_run64 := by decide +kernel

private theorem box12268_8_gram44_run : box12268_8_gram24_right.bind (run row12268Orientation.signs 84 0x61949162615251322130321061b964a932a85197219772b6b296a296a375826591a492712130321032a861b751b7b6a765a7b197a197a9b6a8b6a7b697a6a296a3758265b1a491a492712130321032a8b6a765a7a197a9b6a8b6a7b6a5b672b697a6a37582659174213074ba74a932a8b6a765a7a9b6a8b6a7b6a5b697a674a6a375826591a464a9b6a765a7a9b6a7b6a5b6b6a765a7a7b6b6a7a7b6b6a7a7b665b8a9b7b6a7a7b6) = box12268_8_gram44_run64 :=
  run_from_eq row12268Orientation.signs 32 52 0x61949162615251322130321061b964a932a85197219772b6b296a296a375826591a492712130321032a861b751b7b6a765a7b197a197a9b6a8b6a7b697a6a296a3758265b1a491a492712130321032a8b6a765a7a197a9b6a8b6a7b6a5b672b697a6a37582659174213074ba74a932a8b6a765a7a9b6a8b6a7b6a5b697a674a6a375826591a464a9b6a765a7a9b6a7b6a5b6b6a765a7a7b6b6a7a7b6b6a7a7b665b8a9b7b6a7a7b6 box12268_8_gram44_run0_eq (run_from_eq row12268Orientation.signs 32 20 0x61949162615251322130321061b964a932a85197219772b6b296a296a375826591a492712130321032a861b751b7b6a765a7b197a197a9b6a8b6a7b697a6a296a3758265b1a491a492712130321032a8b6a765a7a197a9b6a8b6a7b6a5b672b697a6a37582659174 box12268_8_gram44_run32_eq (box12268_8_gram44_run64_eq))

def box12268_8_gram44 : Tree 12 := .close 84 0x61949162615251322130321061b964a932a85197219772b6b296a296a375826591a492712130321032a861b751b7b6a765a7b197a197a9b6a8b6a7b697a6a296a3758265b1a491a492712130321032a8b6a765a7a197a9b6a8b6a7b6a5b672b697a6a37582659174213074ba74a932a8b6a765a7a9b6a8b6a7b6a5b697a674a6a375826591a464a9b6a765a7a9b6a7b6a5b6b6a765a7a7b6b6a7a7b6b6a7a7b665b8a9b7b6a7a7b6
private theorem box12268_8_gram44_checked : box12268_8_gram44.checkToFrom row12268Orientation.signs (fun _ => false) box12268_8_gram24_right = true :=
  Tree.checkToFrom_close_eq box12268_8_gram44_run (by decide +kernel)

def box12268_8_gram24 : Tree 12 := .split 0 0x0 6 11 (-68451477373796) box12268_8_gram25 box12268_8_gram44
private theorem box12268_8_gram24_checked : box12268_8_gram24.checkToFrom row12268Orientation.signs (fun _ => false) box12268_8_gram14_right = true :=
  Tree.checkToFrom_split_eq box12268_8_gram24_run box12268_8_gram24_left_eq box12268_8_gram24_right_eq box12268_8_gram25_checked box12268_8_gram44_checked

def box12268_8_gram14 : Tree 12 := .split 0 0x0 6 8 (-68451477373796) box12268_8_gram15 box12268_8_gram24
theorem box12268_8_gram14_checked : box12268_8_gram14.checkToFrom row12268Orientation.signs (fun _ => false) box12268_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box12268_8_gram14_run box12268_8_gram14_left_eq box12268_8_gram14_right_eq box12268_8_gram15_checked box12268_8_gram24_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
