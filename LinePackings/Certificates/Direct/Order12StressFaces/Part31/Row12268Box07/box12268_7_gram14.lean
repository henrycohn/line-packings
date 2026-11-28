module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box07.Bounds

/-! # Gram checks for row 12268 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12268_7_gram14_run : box12268_7_gram2_right.bind (run row12268Orientation.signs 0 0x0) = box12268_7_gram2_right :=
  run_from_zero row12268Orientation.signs 0 box12268_7_gram2_right

private def box12268_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_7_gram2_right 0 0 6 8 (-67545793703079) false).map Grid.toRows)
private def box12268_7_gram14_left : Option (Grid 12) := box12268_7_gram14_leftRows.map Grid.ofRows
private theorem box12268_7_gram14_left_eq : splitChild? row12268Orientation.signs box12268_7_gram2_right 0 0 6 8 (-67545793703079) false = box12268_7_gram14_left := by decide +kernel

private def box12268_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_7_gram2_right 0 0 6 8 (-67545793703079) true).map Grid.toRows)
private def box12268_7_gram14_right : Option (Grid 12) := box12268_7_gram14_rightRows.map Grid.ofRows
private theorem box12268_7_gram14_right_eq : splitChild? row12268Orientation.signs box12268_7_gram2_right 0 0 6 8 (-67545793703079) true = box12268_7_gram14_right := by decide +kernel

private theorem box12268_7_gram15_run : box12268_7_gram14_left.bind (run row12268Orientation.signs 0 0x0) = box12268_7_gram14_left :=
  run_from_zero row12268Orientation.signs 0 box12268_7_gram14_left

private def box12268_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_7_gram14_left 0 0 6 11 (-67545793703079) false).map Grid.toRows)
private def box12268_7_gram15_left : Option (Grid 12) := box12268_7_gram15_leftRows.map Grid.ofRows
private theorem box12268_7_gram15_left_eq : splitChild? row12268Orientation.signs box12268_7_gram14_left 0 0 6 11 (-67545793703079) false = box12268_7_gram15_left := by decide +kernel

private def box12268_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_7_gram14_left 0 0 6 11 (-67545793703079) true).map Grid.toRows)
private def box12268_7_gram15_right : Option (Grid 12) := box12268_7_gram15_rightRows.map Grid.ofRows
private theorem box12268_7_gram15_right_eq : splitChild? row12268Orientation.signs box12268_7_gram14_left 0 0 6 11 (-67545793703079) true = box12268_7_gram15_right := by decide +kernel

private def box12268_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_7_gram15_left.bind (run row12268Orientation.signs 3 0xa7b692b6b386))).map Grid.toRows)
private def box12268_7_gram16_run0 : Option (Grid 12) := box12268_7_gram16_run0Rows.map Grid.ofRows
private theorem box12268_7_gram16_run0_eq : (box12268_7_gram15_left.bind (run row12268Orientation.signs 3 0xa7b692b6b386)) = box12268_7_gram16_run0 := by decide +kernel

private theorem box12268_7_gram16_run : box12268_7_gram15_left.bind (run row12268Orientation.signs 3 0xa7b692b6b386) = box12268_7_gram16_run0 :=
  box12268_7_gram16_run0_eq

private def box12268_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_7_gram16_run0 0 0 6 8 (-90745389818229) false).map Grid.toRows)
private def box12268_7_gram16_left : Option (Grid 12) := box12268_7_gram16_leftRows.map Grid.ofRows
private theorem box12268_7_gram16_left_eq : splitChild? row12268Orientation.signs box12268_7_gram16_run0 0 0 6 8 (-90745389818229) false = box12268_7_gram16_left := by decide +kernel

private def box12268_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_7_gram16_run0 0 0 6 8 (-90745389818229) true).map Grid.toRows)
private def box12268_7_gram16_right : Option (Grid 12) := box12268_7_gram16_rightRows.map Grid.ofRows
private theorem box12268_7_gram16_right_eq : splitChild? row12268Orientation.signs box12268_7_gram16_run0 0 0 6 8 (-90745389818229) true = box12268_7_gram16_right := by decide +kernel

private def box12268_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_7_gram16_left.bind (run row12268Orientation.signs 32 0x63212130321061ba21b932b8b19782b5b28591a4a194b183a183a9b291b281a2a3212130321032b8928682b5b285a194a9b291b2213032b8928682b5b285b183b17381736173a3b763b782b687a6b386))).map Grid.toRows)
private def box12268_7_gram17_run0 : Option (Grid 12) := box12268_7_gram17_run0Rows.map Grid.ofRows
private theorem box12268_7_gram17_run0_eq : (box12268_7_gram16_left.bind (run row12268Orientation.signs 32 0x63212130321061ba21b932b8b19782b5b28591a4a194b183a183a9b291b281a2a3212130321032b8928682b5b285a194a9b291b2213032b8928682b5b285b183b17381736173a3b763b782b687a6b386)) = box12268_7_gram17_run0 := by decide +kernel

private def box12268_7_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_7_gram17_run0.bind (run row12268Orientation.signs 8 0x63212130321061ba21b932b8b19782b5))).map Grid.toRows)
private def box12268_7_gram17_run32 : Option (Grid 12) := box12268_7_gram17_run32Rows.map Grid.ofRows
private theorem box12268_7_gram17_run32_eq : (box12268_7_gram17_run0.bind (run row12268Orientation.signs 8 0x63212130321061ba21b932b8b19782b5)) = box12268_7_gram17_run32 := by decide +kernel

private theorem box12268_7_gram17_run : box12268_7_gram16_left.bind (run row12268Orientation.signs 40 0x63212130321061ba21b932b8b19782b5b28591a4a194b183a183a9b291b281a2a3212130321032b8928682b5b285a194a9b291b2213032b8928682b5b285b183b17381736173a3b763b782b687a6b386) = box12268_7_gram17_run32 :=
  run_from_eq row12268Orientation.signs 32 8 0x63212130321061ba21b932b8b19782b5b28591a4a194b183a183a9b291b281a2a3212130321032b8928682b5b285a194a9b291b2213032b8928682b5b285b183b17381736173a3b763b782b687a6b386 box12268_7_gram17_run0_eq (box12268_7_gram17_run32_eq)

def box12268_7_gram17 : Tree 12 := .close 40 0x63212130321061ba21b932b8b19782b5b28591a4a194b183a183a9b291b281a2a3212130321032b8928682b5b285a194a9b291b2213032b8928682b5b285b183b17381736173a3b763b782b687a6b386
private theorem box12268_7_gram17_checked : box12268_7_gram17.checkToFrom row12268Orientation.signs (fun _ => false) box12268_7_gram16_left = true :=
  Tree.checkToFrom_close_eq box12268_7_gram17_run (by decide +kernel)

private def box12268_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_7_gram16_right.bind (run row12268Orientation.signs 8 0xb296928682b5b296928682b5b2969286))).map Grid.toRows)
private def box12268_7_gram18_run0 : Option (Grid 12) := box12268_7_gram18_run0Rows.map Grid.ofRows
private theorem box12268_7_gram18_run0_eq : (box12268_7_gram16_right.bind (run row12268Orientation.signs 8 0xb296928682b5b296928682b5b2969286)) = box12268_7_gram18_run0 := by decide +kernel

private theorem box12268_7_gram18_run : box12268_7_gram16_right.bind (run row12268Orientation.signs 8 0xb296928682b5b296928682b5b2969286) = box12268_7_gram18_run0 :=
  box12268_7_gram18_run0_eq

private def box12268_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_7_gram18_run0 0 0 6 11 (-90745389818229) false).map Grid.toRows)
private def box12268_7_gram18_left : Option (Grid 12) := box12268_7_gram18_leftRows.map Grid.ofRows
private theorem box12268_7_gram18_left_eq : splitChild? row12268Orientation.signs box12268_7_gram18_run0 0 0 6 11 (-90745389818229) false = box12268_7_gram18_left := by decide +kernel

private def box12268_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_7_gram18_run0 0 0 6 11 (-90745389818229) true).map Grid.toRows)
private def box12268_7_gram18_right : Option (Grid 12) := box12268_7_gram18_rightRows.map Grid.ofRows
private theorem box12268_7_gram18_right_eq : splitChild? row12268Orientation.signs box12268_7_gram18_run0 0 0 6 11 (-90745389818229) true = box12268_7_gram18_right := by decide +kernel

private def box12268_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_7_gram18_left.bind (run row12268Orientation.signs 32 0x91a4a183a9b291b2b1a281a2a132a3212130321032b8928682b5b285a194a9b291b2213032b8928682b5b285b183b1738173a3b7a7b687b692b682b6b38682b5))).map Grid.toRows)
private def box12268_7_gram19_run0 : Option (Grid 12) := box12268_7_gram19_run0Rows.map Grid.ofRows
private theorem box12268_7_gram19_run0_eq : (box12268_7_gram18_left.bind (run row12268Orientation.signs 32 0x91a4a183a9b291b2b1a281a2a132a3212130321032b8928682b5b285a194a9b291b2213032b8928682b5b285b183b1738173a3b7a7b687b692b682b6b38682b5)) = box12268_7_gram19_run0 := by decide +kernel

private theorem box12268_7_gram19_run : box12268_7_gram18_left.bind (run row12268Orientation.signs 32 0x91a4a183a9b291b2b1a281a2a132a3212130321032b8928682b5b285a194a9b291b2213032b8928682b5b285b183b1738173a3b7a7b687b692b682b6b38682b5) = box12268_7_gram19_run0 :=
  box12268_7_gram19_run0_eq

def box12268_7_gram19 : Tree 12 := .close 32 0x91a4a183a9b291b2b1a281a2a132a3212130321032b8928682b5b285a194a9b291b2213032b8928682b5b285b183b1738173a3b7a7b687b692b682b6b38682b5
private theorem box12268_7_gram19_checked : box12268_7_gram19.checkToFrom row12268Orientation.signs (fun _ => false) box12268_7_gram18_left = true :=
  Tree.checkToFrom_close_eq box12268_7_gram19_run (by decide +kernel)

private def box12268_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_7_gram18_right.bind (run row12268Orientation.signs 6 0xa9b7a3b7a7b692b672b6b986))).map Grid.toRows)
private def box12268_7_gram20_run0 : Option (Grid 12) := box12268_7_gram20_run0Rows.map Grid.ofRows
private theorem box12268_7_gram20_run0_eq : (box12268_7_gram18_right.bind (run row12268Orientation.signs 6 0xa9b7a3b7a7b692b672b6b986)) = box12268_7_gram20_run0 := by decide +kernel

private theorem box12268_7_gram20_run : box12268_7_gram18_right.bind (run row12268Orientation.signs 6 0xa9b7a3b7a7b692b672b6b986) = box12268_7_gram20_run0 :=
  box12268_7_gram20_run0_eq

private def box12268_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_7_gram20_run0 0 0 6 8 (-79145591760654) false).map Grid.toRows)
private def box12268_7_gram20_left : Option (Grid 12) := box12268_7_gram20_leftRows.map Grid.ofRows
private theorem box12268_7_gram20_left_eq : splitChild? row12268Orientation.signs box12268_7_gram20_run0 0 0 6 8 (-79145591760654) false = box12268_7_gram20_left := by decide +kernel

private def box12268_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_7_gram20_run0 0 0 6 8 (-79145591760654) true).map Grid.toRows)
private def box12268_7_gram20_right : Option (Grid 12) := box12268_7_gram20_rightRows.map Grid.ofRows
private theorem box12268_7_gram20_right_eq : splitChild? row12268Orientation.signs box12268_7_gram20_run0 0 0 6 8 (-79145591760654) true = box12268_7_gram20_right := by decide +kernel

private def box12268_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_7_gram20_left.bind (run row12268Orientation.signs 32 0x21b9b19881a7b1979286b285826591a4a194826391b263526532a1322130321032a821977296928682b5b29591a421303210219787b687a67296a9869586928682b5b285826591a4b183b173817365b8a3b763b7a9b6a8b687b682b697a6b986a986b386a386))).map Grid.toRows)
private def box12268_7_gram21_run0 : Option (Grid 12) := box12268_7_gram21_run0Rows.map Grid.ofRows
private theorem box12268_7_gram21_run0_eq : (box12268_7_gram20_left.bind (run row12268Orientation.signs 32 0x21b9b19881a7b1979286b285826591a4a194826391b263526532a1322130321032a821977296928682b5b29591a421303210219787b687a67296a9869586928682b5b285826591a4b183b173817365b8a3b763b7a9b6a8b687b682b697a6b986a986b386a386)) = box12268_7_gram21_run0 := by decide +kernel

private def box12268_7_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_7_gram21_run0.bind (run row12268Orientation.signs 19 0x21b9b19881a7b1979286b285826591a4a194826391b263526532a1322130321032a821977296))).map Grid.toRows)
private def box12268_7_gram21_run32 : Option (Grid 12) := box12268_7_gram21_run32Rows.map Grid.ofRows
private theorem box12268_7_gram21_run32_eq : (box12268_7_gram21_run0.bind (run row12268Orientation.signs 19 0x21b9b19881a7b1979286b285826591a4a194826391b263526532a1322130321032a821977296)) = box12268_7_gram21_run32 := by decide +kernel

private theorem box12268_7_gram21_run : box12268_7_gram20_left.bind (run row12268Orientation.signs 51 0x21b9b19881a7b1979286b285826591a4a194826391b263526532a1322130321032a821977296928682b5b29591a421303210219787b687a67296a9869586928682b5b285826591a4b183b173817365b8a3b763b7a9b6a8b687b682b697a6b986a986b386a386) = box12268_7_gram21_run32 :=
  run_from_eq row12268Orientation.signs 32 19 0x21b9b19881a7b1979286b285826591a4a194826391b263526532a1322130321032a821977296928682b5b29591a421303210219787b687a67296a9869586928682b5b285826591a4b183b173817365b8a3b763b7a9b6a8b687b682b697a6b986a986b386a386 box12268_7_gram21_run0_eq (box12268_7_gram21_run32_eq)

def box12268_7_gram21 : Tree 12 := .close 51 0x21b9b19881a7b1979286b285826591a4a194826391b263526532a1322130321032a821977296928682b5b29591a421303210219787b687a67296a9869586928682b5b285826591a4b183b173817365b8a3b763b7a9b6a8b687b682b697a6b986a986b386a386
private theorem box12268_7_gram21_checked : box12268_7_gram21.checkToFrom row12268Orientation.signs (fun _ => false) box12268_7_gram20_left = true :=
  Tree.checkToFrom_close_eq box12268_7_gram21_run (by decide +kernel)

private def box12268_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_7_gram20_right.bind (run row12268Orientation.signs 27 0x21b9b19881a7b197b1a491a4a1949172a1322130321032a821977296a9869286826591a4817365b8a9b6a8b687b697a6b986a986a386))).map Grid.toRows)
private def box12268_7_gram22_run0 : Option (Grid 12) := box12268_7_gram22_run0Rows.map Grid.ofRows
private theorem box12268_7_gram22_run0_eq : (box12268_7_gram20_right.bind (run row12268Orientation.signs 27 0x21b9b19881a7b197b1a491a4a1949172a1322130321032a821977296a9869286826591a4817365b8a9b6a8b687b697a6b986a986a386)) = box12268_7_gram22_run0 := by decide +kernel

private theorem box12268_7_gram22_run : box12268_7_gram20_right.bind (run row12268Orientation.signs 27 0x21b9b19881a7b197b1a491a4a1949172a1322130321032a821977296a9869286826591a4817365b8a9b6a8b687b697a6b986a986a386) = box12268_7_gram22_run0 :=
  box12268_7_gram22_run0_eq

def box12268_7_gram22 : Tree 12 := .close 27 0x21b9b19881a7b197b1a491a4a1949172a1322130321032a821977296a9869286826591a4817365b8a9b6a8b687b697a6b986a986a386
private theorem box12268_7_gram22_checked : box12268_7_gram22.checkToFrom row12268Orientation.signs (fun _ => false) box12268_7_gram20_right = true :=
  Tree.checkToFrom_close_eq box12268_7_gram22_run (by decide +kernel)

def box12268_7_gram20 : Tree 12 := .split 6 0xa9b7a3b7a7b692b672b6b986 6 8 (-79145591760654) box12268_7_gram21 box12268_7_gram22
private theorem box12268_7_gram20_checked : box12268_7_gram20.checkToFrom row12268Orientation.signs (fun _ => false) box12268_7_gram18_right = true :=
  Tree.checkToFrom_split_eq box12268_7_gram20_run box12268_7_gram20_left_eq box12268_7_gram20_right_eq box12268_7_gram21_checked box12268_7_gram22_checked

def box12268_7_gram18 : Tree 12 := .split 8 0xb296928682b5b296928682b5b2969286 6 11 (-90745389818229) box12268_7_gram19 box12268_7_gram20
private theorem box12268_7_gram18_checked : box12268_7_gram18.checkToFrom row12268Orientation.signs (fun _ => false) box12268_7_gram16_right = true :=
  Tree.checkToFrom_split_eq box12268_7_gram18_run box12268_7_gram18_left_eq box12268_7_gram18_right_eq box12268_7_gram19_checked box12268_7_gram20_checked

def box12268_7_gram16 : Tree 12 := .split 3 0xa7b692b6b386 6 8 (-90745389818229) box12268_7_gram17 box12268_7_gram18
private theorem box12268_7_gram16_checked : box12268_7_gram16.checkToFrom row12268Orientation.signs (fun _ => false) box12268_7_gram15_left = true :=
  Tree.checkToFrom_split_eq box12268_7_gram16_run box12268_7_gram16_left_eq box12268_7_gram16_right_eq box12268_7_gram17_checked box12268_7_gram18_checked

private def box12268_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_7_gram15_right.bind (run row12268Orientation.signs 32 0x321032a8a3b72197a8b6a7b692b672b697a6a2967296b386928682b5b28591a482a3927121303210b6a7a1972197928682b5b2a591a4a1838173a3b7a9b6a8b6a7b687b6a5b692b672b697a67296b3869286b6a7a9b6a7b665b8b6a7a7b6a9b7b6a7a7b6))).map Grid.toRows)
private def box12268_7_gram23_run0 : Option (Grid 12) := box12268_7_gram23_run0Rows.map Grid.ofRows
private theorem box12268_7_gram23_run0_eq : (box12268_7_gram15_right.bind (run row12268Orientation.signs 32 0x321032a8a3b72197a8b6a7b692b672b697a6a2967296b386928682b5b28591a482a3927121303210b6a7a1972197928682b5b2a591a4a1838173a3b7a9b6a8b6a7b687b6a5b692b672b697a67296b3869286b6a7a9b6a7b665b8b6a7a7b6a9b7b6a7a7b6)) = box12268_7_gram23_run0 := by decide +kernel

private def box12268_7_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_7_gram23_run0.bind (run row12268Orientation.signs 18 0x321032a8a3b72197a8b6a7b692b672b697a6a2967296b386928682b5b28591a482a39271))).map Grid.toRows)
private def box12268_7_gram23_run32 : Option (Grid 12) := box12268_7_gram23_run32Rows.map Grid.ofRows
private theorem box12268_7_gram23_run32_eq : (box12268_7_gram23_run0.bind (run row12268Orientation.signs 18 0x321032a8a3b72197a8b6a7b692b672b697a6a2967296b386928682b5b28591a482a39271)) = box12268_7_gram23_run32 := by decide +kernel

private theorem box12268_7_gram23_run : box12268_7_gram15_right.bind (run row12268Orientation.signs 50 0x321032a8a3b72197a8b6a7b692b672b697a6a2967296b386928682b5b28591a482a3927121303210b6a7a1972197928682b5b2a591a4a1838173a3b7a9b6a8b6a7b687b6a5b692b672b697a67296b3869286b6a7a9b6a7b665b8b6a7a7b6a9b7b6a7a7b6) = box12268_7_gram23_run32 :=
  run_from_eq row12268Orientation.signs 32 18 0x321032a8a3b72197a8b6a7b692b672b697a6a2967296b386928682b5b28591a482a3927121303210b6a7a1972197928682b5b2a591a4a1838173a3b7a9b6a8b6a7b687b6a5b692b672b697a67296b3869286b6a7a9b6a7b665b8b6a7a7b6a9b7b6a7a7b6 box12268_7_gram23_run0_eq (box12268_7_gram23_run32_eq)

def box12268_7_gram23 : Tree 12 := .close 50 0x321032a8a3b72197a8b6a7b692b672b697a6a2967296b386928682b5b28591a482a3927121303210b6a7a1972197928682b5b2a591a4a1838173a3b7a9b6a8b6a7b687b6a5b692b672b697a67296b3869286b6a7a9b6a7b665b8b6a7a7b6a9b7b6a7a7b6
private theorem box12268_7_gram23_checked : box12268_7_gram23.checkToFrom row12268Orientation.signs (fun _ => false) box12268_7_gram15_right = true :=
  Tree.checkToFrom_close_eq box12268_7_gram23_run (by decide +kernel)

def box12268_7_gram15 : Tree 12 := .split 0 0x0 6 11 (-67545793703079) box12268_7_gram16 box12268_7_gram23
private theorem box12268_7_gram15_checked : box12268_7_gram15.checkToFrom row12268Orientation.signs (fun _ => false) box12268_7_gram14_left = true :=
  Tree.checkToFrom_split_eq box12268_7_gram15_run box12268_7_gram15_left_eq box12268_7_gram15_right_eq box12268_7_gram16_checked box12268_7_gram23_checked

private theorem box12268_7_gram24_run : box12268_7_gram14_right.bind (run row12268Orientation.signs 0 0x0) = box12268_7_gram14_right :=
  run_from_zero row12268Orientation.signs 0 box12268_7_gram14_right

private def box12268_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_7_gram14_right 0 0 6 11 (-67545793703079) false).map Grid.toRows)
private def box12268_7_gram24_left : Option (Grid 12) := box12268_7_gram24_leftRows.map Grid.ofRows
private theorem box12268_7_gram24_left_eq : splitChild? row12268Orientation.signs box12268_7_gram14_right 0 0 6 11 (-67545793703079) false = box12268_7_gram24_left := by decide +kernel

private def box12268_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_7_gram14_right 0 0 6 11 (-67545793703079) true).map Grid.toRows)
private def box12268_7_gram24_right : Option (Grid 12) := box12268_7_gram24_rightRows.map Grid.ofRows
private theorem box12268_7_gram24_right_eq : splitChild? row12268Orientation.signs box12268_7_gram14_right 0 0 6 11 (-67545793703079) true = box12268_7_gram24_right := by decide +kernel

private theorem box12268_7_gram25_run : box12268_7_gram24_left.bind (run row12268Orientation.signs 0 0x0) = box12268_7_gram24_left :=
  run_from_zero row12268Orientation.signs 0 box12268_7_gram24_left

private def box12268_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_7_gram24_left 0 0 6 8 (-44346197587930) false).map Grid.toRows)
private def box12268_7_gram25_left : Option (Grid 12) := box12268_7_gram25_leftRows.map Grid.ofRows
private theorem box12268_7_gram25_left_eq : splitChild? row12268Orientation.signs box12268_7_gram24_left 0 0 6 8 (-44346197587930) false = box12268_7_gram25_left := by decide +kernel

private def box12268_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_7_gram24_left 0 0 6 8 (-44346197587930) true).map Grid.toRows)
private def box12268_7_gram25_right : Option (Grid 12) := box12268_7_gram25_rightRows.map Grid.ofRows
private theorem box12268_7_gram25_right_eq : splitChild? row12268Orientation.signs box12268_7_gram24_left 0 0 6 8 (-44346197587930) true = box12268_7_gram25_right := by decide +kernel

private def box12268_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_7_gram25_left.bind (run row12268Orientation.signs 1 0xb386))).map Grid.toRows)
private def box12268_7_gram26_run0 : Option (Grid 12) := box12268_7_gram26_run0Rows.map Grid.ofRows
private theorem box12268_7_gram26_run0_eq : (box12268_7_gram25_left.bind (run row12268Orientation.signs 1 0xb386)) = box12268_7_gram26_run0 := by decide +kernel

private theorem box12268_7_gram26_run : box12268_7_gram25_left.bind (run row12268Orientation.signs 1 0xb386) = box12268_7_gram26_run0 :=
  box12268_7_gram26_run0_eq

private def box12268_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_7_gram26_run0 0 0 6 11 (-90745389818229) false).map Grid.toRows)
private def box12268_7_gram26_left : Option (Grid 12) := box12268_7_gram26_leftRows.map Grid.ofRows
private theorem box12268_7_gram26_left_eq : splitChild? row12268Orientation.signs box12268_7_gram26_run0 0 0 6 11 (-90745389818229) false = box12268_7_gram26_left := by decide +kernel

private def box12268_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_7_gram26_run0 0 0 6 11 (-90745389818229) true).map Grid.toRows)
private def box12268_7_gram26_right : Option (Grid 12) := box12268_7_gram26_rightRows.map Grid.ofRows
private theorem box12268_7_gram26_right_eq : splitChild? row12268Orientation.signs box12268_7_gram26_run0 0 0 6 11 (-90745389818229) true = box12268_7_gram26_right := by decide +kernel

private def box12268_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_7_gram26_left.bind (run row12268Orientation.signs 4 0xb28663b7a7b692b6))).map Grid.toRows)
private def box12268_7_gram27_run0 : Option (Grid 12) := box12268_7_gram27_run0Rows.map Grid.ofRows
private theorem box12268_7_gram27_run0_eq : (box12268_7_gram26_left.bind (run row12268Orientation.signs 4 0xb28663b7a7b692b6)) = box12268_7_gram27_run0 := by decide +kernel

private theorem box12268_7_gram27_run : box12268_7_gram26_left.bind (run row12268Orientation.signs 4 0xb28663b7a7b692b6) = box12268_7_gram27_run0 :=
  box12268_7_gram27_run0_eq

private def box12268_7_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_7_gram27_run0 0 0 6 8 (-55945995645505) false).map Grid.toRows)
private def box12268_7_gram27_left : Option (Grid 12) := box12268_7_gram27_leftRows.map Grid.ofRows
private theorem box12268_7_gram27_left_eq : splitChild? row12268Orientation.signs box12268_7_gram27_run0 0 0 6 8 (-55945995645505) false = box12268_7_gram27_left := by decide +kernel

private def box12268_7_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_7_gram27_run0 0 0 6 8 (-55945995645505) true).map Grid.toRows)
private def box12268_7_gram27_right : Option (Grid 12) := box12268_7_gram27_rightRows.map Grid.ofRows
private theorem box12268_7_gram27_right_eq : splitChild? row12268Orientation.signs box12268_7_gram27_run0 0 0 6 8 (-55945995645505) true = box12268_7_gram27_right := by decide +kernel

private def box12268_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_7_gram27_left.bind (run row12268Orientation.signs 32 0x927172612130321061ba21b9b19792863286b18682b5b28591a461a4a1949173a1322130321072969386328682b5b285b1838173213064a9a3b793b797a687a6a296a986b3869286328682b5b285617364b9a9b763b7a8b682b6b986b386a38682b5))).map Grid.toRows)
private def box12268_7_gram28_run0 : Option (Grid 12) := box12268_7_gram28_run0Rows.map Grid.ofRows
private theorem box12268_7_gram28_run0_eq : (box12268_7_gram27_left.bind (run row12268Orientation.signs 32 0x927172612130321061ba21b9b19792863286b18682b5b28591a461a4a1949173a1322130321072969386328682b5b285b1838173213064a9a3b793b797a687a6a296a986b3869286328682b5b285617364b9a9b763b7a8b682b6b986b386a38682b5)) = box12268_7_gram28_run0 := by decide +kernel

private def box12268_7_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_7_gram28_run0.bind (run row12268Orientation.signs 17 0x927172612130321061ba21b9b19792863286b18682b5b28591a461a4a1949173a132))).map Grid.toRows)
private def box12268_7_gram28_run32 : Option (Grid 12) := box12268_7_gram28_run32Rows.map Grid.ofRows
private theorem box12268_7_gram28_run32_eq : (box12268_7_gram28_run0.bind (run row12268Orientation.signs 17 0x927172612130321061ba21b9b19792863286b18682b5b28591a461a4a1949173a132)) = box12268_7_gram28_run32 := by decide +kernel

private theorem box12268_7_gram28_run : box12268_7_gram27_left.bind (run row12268Orientation.signs 49 0x927172612130321061ba21b9b19792863286b18682b5b28591a461a4a1949173a1322130321072969386328682b5b285b1838173213064a9a3b793b797a687a6a296a986b3869286328682b5b285617364b9a9b763b7a8b682b6b986b386a38682b5) = box12268_7_gram28_run32 :=
  run_from_eq row12268Orientation.signs 32 17 0x927172612130321061ba21b9b19792863286b18682b5b28591a461a4a1949173a1322130321072969386328682b5b285b1838173213064a9a3b793b797a687a6a296a986b3869286328682b5b285617364b9a9b763b7a8b682b6b986b386a38682b5 box12268_7_gram28_run0_eq (box12268_7_gram28_run32_eq)

def box12268_7_gram28 : Tree 12 := .close 49 0x927172612130321061ba21b9b19792863286b18682b5b28591a461a4a1949173a1322130321072969386328682b5b285b1838173213064a9a3b793b797a687a6a296a986b3869286328682b5b285617364b9a9b763b7a8b682b6b986b386a38682b5
private theorem box12268_7_gram28_checked : box12268_7_gram28.checkToFrom row12268Orientation.signs (fun _ => false) box12268_7_gram27_left = true :=
  Tree.checkToFrom_close_eq box12268_7_gram28_run (by decide +kernel)

private def box12268_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_7_gram27_right.bind (run row12268Orientation.signs 20 0x865353626352321021b9b197b1a491a4a19791a497a6a986a9b6b2869286826565b8a9b7a8b6b986))).map Grid.toRows)
private def box12268_7_gram29_run0 : Option (Grid 12) := box12268_7_gram29_run0Rows.map Grid.ofRows
private theorem box12268_7_gram29_run0_eq : (box12268_7_gram27_right.bind (run row12268Orientation.signs 20 0x865353626352321021b9b197b1a491a4a19791a497a6a986a9b6b2869286826565b8a9b7a8b6b986)) = box12268_7_gram29_run0 := by decide +kernel

private theorem box12268_7_gram29_run : box12268_7_gram27_right.bind (run row12268Orientation.signs 20 0x865353626352321021b9b197b1a491a4a19791a497a6a986a9b6b2869286826565b8a9b7a8b6b986) = box12268_7_gram29_run0 :=
  box12268_7_gram29_run0_eq

def box12268_7_gram29 : Tree 12 := .close 20 0x865353626352321021b9b197b1a491a4a19791a497a6a986a9b6b2869286826565b8a9b7a8b6b986
private theorem box12268_7_gram29_checked : box12268_7_gram29.checkToFrom row12268Orientation.signs (fun _ => false) box12268_7_gram27_right = true :=
  Tree.checkToFrom_close_eq box12268_7_gram29_run (by decide +kernel)

def box12268_7_gram27 : Tree 12 := .split 4 0xb28663b7a7b692b6 6 8 (-55945995645505) box12268_7_gram28 box12268_7_gram29
private theorem box12268_7_gram27_checked : box12268_7_gram27.checkToFrom row12268Orientation.signs (fun _ => false) box12268_7_gram26_left = true :=
  Tree.checkToFrom_split_eq box12268_7_gram27_run box12268_7_gram27_left_eq box12268_7_gram27_right_eq box12268_7_gram28_checked box12268_7_gram29_checked

private def box12268_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_7_gram26_right.bind (run row12268Orientation.signs 5 0x87a6826565b8a9b7a7b6))).map Grid.toRows)
private def box12268_7_gram30_run0 : Option (Grid 12) := box12268_7_gram30_run0Rows.map Grid.ofRows
private theorem box12268_7_gram30_run0_eq : (box12268_7_gram26_right.bind (run row12268Orientation.signs 5 0x87a6826565b8a9b7a7b6)) = box12268_7_gram30_run0 := by decide +kernel

private theorem box12268_7_gram30_run : box12268_7_gram26_right.bind (run row12268Orientation.signs 5 0x87a6826565b8a9b7a7b6) = box12268_7_gram30_run0 :=
  box12268_7_gram30_run0_eq

private def box12268_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_7_gram30_run0 0 0 6 11 (-79145591760654) false).map Grid.toRows)
private def box12268_7_gram30_left : Option (Grid 12) := box12268_7_gram30_leftRows.map Grid.ofRows
private theorem box12268_7_gram30_left_eq : splitChild? row12268Orientation.signs box12268_7_gram30_run0 0 0 6 11 (-79145591760654) false = box12268_7_gram30_left := by decide +kernel

private def box12268_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_7_gram30_run0 0 0 6 11 (-79145591760654) true).map Grid.toRows)
private def box12268_7_gram30_right : Option (Grid 12) := box12268_7_gram30_rightRows.map Grid.ofRows
private theorem box12268_7_gram30_right_eq : splitChild? row12268Orientation.signs box12268_7_gram30_run0 0 0 6 11 (-79145591760654) true = box12268_7_gram30_right := by decide +kernel

private def box12268_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_7_gram30_left.bind (run row12268Orientation.signs 25 0x63523210219791a4a132213032107296213032a897a6a2869286826565b8a3b763b7b387a9b6a8b6a7b687b672b6b986b386))).map Grid.toRows)
private def box12268_7_gram31_run0 : Option (Grid 12) := box12268_7_gram31_run0Rows.map Grid.ofRows
private theorem box12268_7_gram31_run0_eq : (box12268_7_gram30_left.bind (run row12268Orientation.signs 25 0x63523210219791a4a132213032107296213032a897a6a2869286826565b8a3b763b7b387a9b6a8b6a7b687b672b6b986b386)) = box12268_7_gram31_run0 := by decide +kernel

private theorem box12268_7_gram31_run : box12268_7_gram30_left.bind (run row12268Orientation.signs 25 0x63523210219791a4a132213032107296213032a897a6a2869286826565b8a3b763b7b387a9b6a8b6a7b687b672b6b986b386) = box12268_7_gram31_run0 :=
  box12268_7_gram31_run0_eq

def box12268_7_gram31 : Tree 12 := .close 25 0x63523210219791a4a132213032107296213032a897a6a2869286826565b8a3b763b7b387a9b6a8b6a7b687b672b6b986b386
private theorem box12268_7_gram31_checked : box12268_7_gram31.checkToFrom row12268Orientation.signs (fun _ => false) box12268_7_gram30_left = true :=
  Tree.checkToFrom_close_eq box12268_7_gram31_run (by decide +kernel)

private def box12268_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_7_gram30_right.bind (run row12268Orientation.signs 21 0x3210219797a691a4a1322130321032a8a9b692868265213065b832a8a9b7a3b7b387a8b6a7b687b672b6))).map Grid.toRows)
private def box12268_7_gram32_run0 : Option (Grid 12) := box12268_7_gram32_run0Rows.map Grid.ofRows
private theorem box12268_7_gram32_run0_eq : (box12268_7_gram30_right.bind (run row12268Orientation.signs 21 0x3210219797a691a4a1322130321032a8a9b692868265213065b832a8a9b7a3b7b387a8b6a7b687b672b6)) = box12268_7_gram32_run0 := by decide +kernel

private theorem box12268_7_gram32_run : box12268_7_gram30_right.bind (run row12268Orientation.signs 21 0x3210219797a691a4a1322130321032a8a9b692868265213065b832a8a9b7a3b7b387a8b6a7b687b672b6) = box12268_7_gram32_run0 :=
  box12268_7_gram32_run0_eq

def box12268_7_gram32 : Tree 12 := .close 21 0x3210219797a691a4a1322130321032a8a9b692868265213065b832a8a9b7a3b7b387a8b6a7b687b672b6
private theorem box12268_7_gram32_checked : box12268_7_gram32.checkToFrom row12268Orientation.signs (fun _ => false) box12268_7_gram30_right = true :=
  Tree.checkToFrom_close_eq box12268_7_gram32_run (by decide +kernel)

def box12268_7_gram30 : Tree 12 := .split 5 0x87a6826565b8a9b7a7b6 6 11 (-79145591760654) box12268_7_gram31 box12268_7_gram32
private theorem box12268_7_gram30_checked : box12268_7_gram30.checkToFrom row12268Orientation.signs (fun _ => false) box12268_7_gram26_right = true :=
  Tree.checkToFrom_split_eq box12268_7_gram30_run box12268_7_gram30_left_eq box12268_7_gram30_right_eq box12268_7_gram31_checked box12268_7_gram32_checked

def box12268_7_gram26 : Tree 12 := .split 1 0xb386 6 11 (-90745389818229) box12268_7_gram27 box12268_7_gram30
private theorem box12268_7_gram26_checked : box12268_7_gram26.checkToFrom row12268Orientation.signs (fun _ => false) box12268_7_gram25_left = true :=
  Tree.checkToFrom_split_eq box12268_7_gram26_run box12268_7_gram26_left_eq box12268_7_gram26_right_eq box12268_7_gram27_checked box12268_7_gram30_checked

private theorem box12268_7_gram33_run : box12268_7_gram25_right.bind (run row12268Orientation.signs 0 0x0) = box12268_7_gram25_right :=
  run_from_zero row12268Orientation.signs 0 box12268_7_gram25_right

private def box12268_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_7_gram25_right 0 0 6 11 (-90745389818229) false).map Grid.toRows)
private def box12268_7_gram33_left : Option (Grid 12) := box12268_7_gram33_leftRows.map Grid.ofRows
private theorem box12268_7_gram33_left_eq : splitChild? row12268Orientation.signs box12268_7_gram25_right 0 0 6 11 (-90745389818229) false = box12268_7_gram33_left := by decide +kernel

private def box12268_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_7_gram25_right 0 0 6 11 (-90745389818229) true).map Grid.toRows)
private def box12268_7_gram33_right : Option (Grid 12) := box12268_7_gram33_rightRows.map Grid.ofRows
private theorem box12268_7_gram33_right_eq : splitChild? row12268Orientation.signs box12268_7_gram25_right 0 0 6 11 (-90745389818229) true = box12268_7_gram33_right := by decide +kernel

private def box12268_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_7_gram33_left.bind (run row12268Orientation.signs 1 0xa7b6))).map Grid.toRows)
private def box12268_7_gram34_run0 : Option (Grid 12) := box12268_7_gram34_run0Rows.map Grid.ofRows
private theorem box12268_7_gram34_run0_eq : (box12268_7_gram33_left.bind (run row12268Orientation.signs 1 0xa7b6)) = box12268_7_gram34_run0 := by decide +kernel

private theorem box12268_7_gram34_run : box12268_7_gram33_left.bind (run row12268Orientation.signs 1 0xa7b6) = box12268_7_gram34_run0 :=
  box12268_7_gram34_run0_eq

private def box12268_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_7_gram34_run0 0 0 6 8 (-32746399530355) false).map Grid.toRows)
private def box12268_7_gram34_left : Option (Grid 12) := box12268_7_gram34_leftRows.map Grid.ofRows
private theorem box12268_7_gram34_left_eq : splitChild? row12268Orientation.signs box12268_7_gram34_run0 0 0 6 8 (-32746399530355) false = box12268_7_gram34_left := by decide +kernel

private def box12268_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_7_gram34_run0 0 0 6 8 (-32746399530355) true).map Grid.toRows)
private def box12268_7_gram34_right : Option (Grid 12) := box12268_7_gram34_rightRows.map Grid.ofRows
private theorem box12268_7_gram34_right_eq : splitChild? row12268Orientation.signs box12268_7_gram34_run0 0 0 6 8 (-32746399530355) true = box12268_7_gram34_right := by decide +kernel

private def box12268_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_7_gram34_left.bind (run row12268Orientation.signs 22 0x21303210b1a491a4a132213032102130a3b7b386a28692863286826565b8a9b763b7a8b6b986a986b386a386))).map Grid.toRows)
private def box12268_7_gram35_run0 : Option (Grid 12) := box12268_7_gram35_run0Rows.map Grid.ofRows
private theorem box12268_7_gram35_run0_eq : (box12268_7_gram34_left.bind (run row12268Orientation.signs 22 0x21303210b1a491a4a132213032102130a3b7b386a28692863286826565b8a9b763b7a8b6b986a986b386a386)) = box12268_7_gram35_run0 := by decide +kernel

private theorem box12268_7_gram35_run : box12268_7_gram34_left.bind (run row12268Orientation.signs 22 0x21303210b1a491a4a132213032102130a3b7b386a28692863286826565b8a9b763b7a8b6b986a986b386a386) = box12268_7_gram35_run0 :=
  box12268_7_gram35_run0_eq

private def box12268_7_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_7_gram35_run0 0 0 6 11 (-102345187875804) false).map Grid.toRows)
private def box12268_7_gram35_left : Option (Grid 12) := box12268_7_gram35_leftRows.map Grid.ofRows
private theorem box12268_7_gram35_left_eq : splitChild? row12268Orientation.signs box12268_7_gram35_run0 0 0 6 11 (-102345187875804) false = box12268_7_gram35_left := by decide +kernel

private def box12268_7_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_7_gram35_run0 0 0 6 11 (-102345187875804) true).map Grid.toRows)
private def box12268_7_gram35_right : Option (Grid 12) := box12268_7_gram35_rightRows.map Grid.ofRows
private theorem box12268_7_gram35_right_eq : splitChild? row12268Orientation.signs box12268_7_gram35_run0 0 0 6 11 (-102345187875804) true = box12268_7_gram35_right := by decide +kernel

private def box12268_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_7_gram35_left.bind (run row12268Orientation.signs 17 0xa17661a4a194617391b2213064a932a863b7b197a9b6a8b6a7b697b6b986b386b286))).map Grid.toRows)
private def box12268_7_gram36_run0 : Option (Grid 12) := box12268_7_gram36_run0Rows.map Grid.ofRows
private theorem box12268_7_gram36_run0_eq : (box12268_7_gram35_left.bind (run row12268Orientation.signs 17 0xa17661a4a194617391b2213064a932a863b7b197a9b6a8b6a7b697b6b986b386b286)) = box12268_7_gram36_run0 := by decide +kernel

private theorem box12268_7_gram36_run : box12268_7_gram35_left.bind (run row12268Orientation.signs 17 0xa17661a4a194617391b2213064a932a863b7b197a9b6a8b6a7b697b6b986b386b286) = box12268_7_gram36_run0 :=
  box12268_7_gram36_run0_eq

def box12268_7_gram36 : Tree 12 := .close 17 0xa17661a4a194617391b2213064a932a863b7b197a9b6a8b6a7b697b6b986b386b286
private theorem box12268_7_gram36_checked : box12268_7_gram36.checkToFrom row12268Orientation.signs (fun _ => false) box12268_7_gram35_left = true :=
  Tree.checkToFrom_close_eq box12268_7_gram36_run (by decide +kernel)

private def box12268_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_7_gram35_right.bind (run row12268Orientation.signs 24 0x21a881b7b19797a687a6a286826591a4a19491b2a132213065b832a8a3b7b197a9b6a8b6a7b697b6b986b386b2863210))).map Grid.toRows)
private def box12268_7_gram37_run0 : Option (Grid 12) := box12268_7_gram37_run0Rows.map Grid.ofRows
private theorem box12268_7_gram37_run0_eq : (box12268_7_gram35_right.bind (run row12268Orientation.signs 24 0x21a881b7b19797a687a6a286826591a4a19491b2a132213065b832a8a3b7b197a9b6a8b6a7b697b6b986b386b2863210)) = box12268_7_gram37_run0 := by decide +kernel

private theorem box12268_7_gram37_run : box12268_7_gram35_right.bind (run row12268Orientation.signs 24 0x21a881b7b19797a687a6a286826591a4a19491b2a132213065b832a8a3b7b197a9b6a8b6a7b697b6b986b386b2863210) = box12268_7_gram37_run0 :=
  box12268_7_gram37_run0_eq

def box12268_7_gram37 : Tree 12 := .close 24 0x21a881b7b19797a687a6a286826591a4a19491b2a132213065b832a8a3b7b197a9b6a8b6a7b697b6b986b386b2863210
private theorem box12268_7_gram37_checked : box12268_7_gram37.checkToFrom row12268Orientation.signs (fun _ => false) box12268_7_gram35_right = true :=
  Tree.checkToFrom_close_eq box12268_7_gram37_run (by decide +kernel)

def box12268_7_gram35 : Tree 12 := .split 22 0x21303210b1a491a4a132213032102130a3b7b386a28692863286826565b8a9b763b7a8b6b986a986b386a386 6 11 (-102345187875804) box12268_7_gram36 box12268_7_gram37
private theorem box12268_7_gram35_checked : box12268_7_gram35.checkToFrom row12268Orientation.signs (fun _ => false) box12268_7_gram34_left = true :=
  Tree.checkToFrom_split_eq box12268_7_gram35_run box12268_7_gram35_left_eq box12268_7_gram35_right_eq box12268_7_gram36_checked box12268_7_gram37_checked

private def box12268_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_7_gram34_right.bind (run row12268Orientation.signs 32 0xa3863286508660522130321063b7b386328663b7b38663b7b38650862130321063b7b38660522130b120321063b7b3863286b086b0a863b7b386a08650866082a052213063b7a986a586b386a28632865086826565b863b7a8b6b386))).map Grid.toRows)
private def box12268_7_gram38_run0 : Option (Grid 12) := box12268_7_gram38_run0Rows.map Grid.ofRows
private theorem box12268_7_gram38_run0_eq : (box12268_7_gram34_right.bind (run row12268Orientation.signs 32 0xa3863286508660522130321063b7b386328663b7b38663b7b38650862130321063b7b38660522130b120321063b7b3863286b086b0a863b7b386a08650866082a052213063b7a986a586b386a28632865086826565b863b7a8b6b386)) = box12268_7_gram38_run0 := by decide +kernel

private def box12268_7_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_7_gram38_run0.bind (run row12268Orientation.signs 14 0xa3863286508660522130321063b7b386328663b7b38663b7b3865086))).map Grid.toRows)
private def box12268_7_gram38_run32 : Option (Grid 12) := box12268_7_gram38_run32Rows.map Grid.ofRows
private theorem box12268_7_gram38_run32_eq : (box12268_7_gram38_run0.bind (run row12268Orientation.signs 14 0xa3863286508660522130321063b7b386328663b7b38663b7b3865086)) = box12268_7_gram38_run32 := by decide +kernel

private theorem box12268_7_gram38_run : box12268_7_gram34_right.bind (run row12268Orientation.signs 46 0xa3863286508660522130321063b7b386328663b7b38663b7b38650862130321063b7b38660522130b120321063b7b3863286b086b0a863b7b386a08650866082a052213063b7a986a586b386a28632865086826565b863b7a8b6b386) = box12268_7_gram38_run32 :=
  run_from_eq row12268Orientation.signs 32 14 0xa3863286508660522130321063b7b386328663b7b38663b7b38650862130321063b7b38660522130b120321063b7b3863286b086b0a863b7b386a08650866082a052213063b7a986a586b386a28632865086826565b863b7a8b6b386 box12268_7_gram38_run0_eq (box12268_7_gram38_run32_eq)

private def box12268_7_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_7_gram38_run32 0 0 6 11 (-102345187875804) false).map Grid.toRows)
private def box12268_7_gram38_left : Option (Grid 12) := box12268_7_gram38_leftRows.map Grid.ofRows
private theorem box12268_7_gram38_left_eq : splitChild? row12268Orientation.signs box12268_7_gram38_run32 0 0 6 11 (-102345187875804) false = box12268_7_gram38_left := by decide +kernel

private def box12268_7_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_7_gram38_run32 0 0 6 11 (-102345187875804) true).map Grid.toRows)
private def box12268_7_gram38_right : Option (Grid 12) := box12268_7_gram38_rightRows.map Grid.ofRows
private theorem box12268_7_gram38_right_eq : splitChild? row12268Orientation.signs box12268_7_gram38_run32 0 0 6 11 (-102345187875804) true = box12268_7_gram38_right := by decide +kernel

private def box12268_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_7_gram38_left.bind (run row12268Orientation.signs 32 0xb1a2b192a142a132927142a02130321072a8b19797a687a64296b286a28692863286a086826591a46052a1322130321064ba64b965b832a8a9b7a3b763b7b387a8b6a7b697b687b672b6b986b3865086605221303210))).map Grid.toRows)
private def box12268_7_gram39_run0 : Option (Grid 12) := box12268_7_gram39_run0Rows.map Grid.ofRows
private theorem box12268_7_gram39_run0_eq : (box12268_7_gram38_left.bind (run row12268Orientation.signs 32 0xb1a2b192a142a132927142a02130321072a8b19797a687a64296b286a28692863286a086826591a46052a1322130321064ba64b965b832a8a9b7a3b763b7b387a8b6a7b697b687b672b6b986b3865086605221303210)) = box12268_7_gram39_run0 := by decide +kernel

private def box12268_7_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_7_gram39_run0.bind (run row12268Orientation.signs 11 0xb1a2b192a142a132927142a02130321072a8b19797a6))).map Grid.toRows)
private def box12268_7_gram39_run32 : Option (Grid 12) := box12268_7_gram39_run32Rows.map Grid.ofRows
private theorem box12268_7_gram39_run32_eq : (box12268_7_gram39_run0.bind (run row12268Orientation.signs 11 0xb1a2b192a142a132927142a02130321072a8b19797a6)) = box12268_7_gram39_run32 := by decide +kernel

private theorem box12268_7_gram39_run : box12268_7_gram38_left.bind (run row12268Orientation.signs 43 0xb1a2b192a142a132927142a02130321072a8b19797a687a64296b286a28692863286a086826591a46052a1322130321064ba64b965b832a8a9b7a3b763b7b387a8b6a7b697b687b672b6b986b3865086605221303210) = box12268_7_gram39_run32 :=
  run_from_eq row12268Orientation.signs 32 11 0xb1a2b192a142a132927142a02130321072a8b19797a687a64296b286a28692863286a086826591a46052a1322130321064ba64b965b832a8a9b7a3b763b7b387a8b6a7b697b687b672b6b986b3865086605221303210 box12268_7_gram39_run0_eq (box12268_7_gram39_run32_eq)

def box12268_7_gram39 : Tree 12 := .close 43 0xb1a2b192a142a132927142a02130321072a8b19797a687a64296b286a28692863286a086826591a46052a1322130321064ba64b965b832a8a9b7a3b763b7b387a8b6a7b697b687b672b6b986b3865086605221303210
private theorem box12268_7_gram39_checked : box12268_7_gram39.checkToFrom row12268Orientation.signs (fun _ => false) box12268_7_gram38_left = true :=
  Tree.checkToFrom_close_eq box12268_7_gram39_run (by decide +kernel)

private def box12268_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_7_gram38_right.bind (run row12268Orientation.signs 19 0x321021b932a8b197b286a2869286a375826591a4a13265b832a8a3b7a9b6a8b6a7b697b6b986))).map Grid.toRows)
private def box12268_7_gram40_run0 : Option (Grid 12) := box12268_7_gram40_run0Rows.map Grid.ofRows
private theorem box12268_7_gram40_run0_eq : (box12268_7_gram38_right.bind (run row12268Orientation.signs 19 0x321021b932a8b197b286a2869286a375826591a4a13265b832a8a3b7a9b6a8b6a7b697b6b986)) = box12268_7_gram40_run0 := by decide +kernel

private theorem box12268_7_gram40_run : box12268_7_gram38_right.bind (run row12268Orientation.signs 19 0x321021b932a8b197b286a2869286a375826591a4a13265b832a8a3b7a9b6a8b6a7b697b6b986) = box12268_7_gram40_run0 :=
  box12268_7_gram40_run0_eq

def box12268_7_gram40 : Tree 12 := .close 19 0x321021b932a8b197b286a2869286a375826591a4a13265b832a8a3b7a9b6a8b6a7b697b6b986
private theorem box12268_7_gram40_checked : box12268_7_gram40.checkToFrom row12268Orientation.signs (fun _ => false) box12268_7_gram38_right = true :=
  Tree.checkToFrom_close_eq box12268_7_gram40_run (by decide +kernel)

def box12268_7_gram38 : Tree 12 := .split 46 0xa3863286508660522130321063b7b386328663b7b38663b7b38650862130321063b7b38660522130b120321063b7b3863286b086b0a863b7b386a08650866082a052213063b7a986a586b386a28632865086826565b863b7a8b6b386 6 11 (-102345187875804) box12268_7_gram39 box12268_7_gram40
private theorem box12268_7_gram38_checked : box12268_7_gram38.checkToFrom row12268Orientation.signs (fun _ => false) box12268_7_gram34_right = true :=
  Tree.checkToFrom_split_eq box12268_7_gram38_run box12268_7_gram38_left_eq box12268_7_gram38_right_eq box12268_7_gram39_checked box12268_7_gram40_checked

def box12268_7_gram34 : Tree 12 := .split 1 0xa7b6 6 8 (-32746399530355) box12268_7_gram35 box12268_7_gram38
private theorem box12268_7_gram34_checked : box12268_7_gram34.checkToFrom row12268Orientation.signs (fun _ => false) box12268_7_gram33_left = true :=
  Tree.checkToFrom_split_eq box12268_7_gram34_run box12268_7_gram34_left_eq box12268_7_gram34_right_eq box12268_7_gram35_checked box12268_7_gram38_checked

private def box12268_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_7_gram33_right.bind (run row12268Orientation.signs 6 0xa375a58665b8a9b7a3b7a7b6))).map Grid.toRows)
private def box12268_7_gram41_run0 : Option (Grid 12) := box12268_7_gram41_run0Rows.map Grid.ofRows
private theorem box12268_7_gram41_run0_eq : (box12268_7_gram33_right.bind (run row12268Orientation.signs 6 0xa375a58665b8a9b7a3b7a7b6)) = box12268_7_gram41_run0 := by decide +kernel

private theorem box12268_7_gram41_run : box12268_7_gram33_right.bind (run row12268Orientation.signs 6 0xa375a58665b8a9b7a3b7a7b6) = box12268_7_gram41_run0 :=
  box12268_7_gram41_run0_eq

private def box12268_7_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_7_gram41_run0 0 0 6 8 (-32746399530355) false).map Grid.toRows)
private def box12268_7_gram41_left : Option (Grid 12) := box12268_7_gram41_leftRows.map Grid.ofRows
private theorem box12268_7_gram41_left_eq : splitChild? row12268Orientation.signs box12268_7_gram41_run0 0 0 6 8 (-32746399530355) false = box12268_7_gram41_left := by decide +kernel

private def box12268_7_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_7_gram41_run0 0 0 6 8 (-32746399530355) true).map Grid.toRows)
private def box12268_7_gram41_right : Option (Grid 12) := box12268_7_gram41_rightRows.map Grid.ofRows
private theorem box12268_7_gram41_right_eq : splitChild? row12268Orientation.signs box12268_7_gram41_run0 0 0 6 8 (-32746399530355) true = box12268_7_gram41_right := by decide +kernel

private def box12268_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_7_gram41_left.bind (run row12268Orientation.signs 32 0xa1b7b1a671a6b196b186b1a491a461a4a194718391a281a2a14242a0613021306320a120321032a8a086a076a37560822130321032a84296a586a28692868265213064b965b832a8a8b687b687a6a986a2868265))).map Grid.toRows)
private def box12268_7_gram42_run0 : Option (Grid 12) := box12268_7_gram42_run0Rows.map Grid.ofRows
private theorem box12268_7_gram42_run0_eq : (box12268_7_gram41_left.bind (run row12268Orientation.signs 32 0xa1b7b1a671a6b196b186b1a491a461a4a194718391a281a2a14242a0613021306320a120321032a8a086a076a37560822130321032a84296a586a28692868265213064b965b832a8a8b687b687a6a986a2868265)) = box12268_7_gram42_run0 := by decide +kernel

private def box12268_7_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_7_gram42_run0.bind (run row12268Orientation.signs 10 0xa1b7b1a671a6b196b186b1a491a461a4a1947183))).map Grid.toRows)
private def box12268_7_gram42_run32 : Option (Grid 12) := box12268_7_gram42_run32Rows.map Grid.ofRows
private theorem box12268_7_gram42_run32_eq : (box12268_7_gram42_run0.bind (run row12268Orientation.signs 10 0xa1b7b1a671a6b196b186b1a491a461a4a1947183)) = box12268_7_gram42_run32 := by decide +kernel

private theorem box12268_7_gram42_run : box12268_7_gram41_left.bind (run row12268Orientation.signs 42 0xa1b7b1a671a6b196b186b1a491a461a4a194718391a281a2a14242a0613021306320a120321032a8a086a076a37560822130321032a84296a586a28692868265213064b965b832a8a8b687b687a6a986a2868265) = box12268_7_gram42_run32 :=
  run_from_eq row12268Orientation.signs 32 10 0xa1b7b1a671a6b196b186b1a491a461a4a194718391a281a2a14242a0613021306320a120321032a8a086a076a37560822130321032a84296a586a28692868265213064b965b832a8a8b687b687a6a986a2868265 box12268_7_gram42_run0_eq (box12268_7_gram42_run32_eq)

def box12268_7_gram42 : Tree 12 := .close 42 0xa1b7b1a671a6b196b186b1a491a461a4a194718391a281a2a14242a0613021306320a120321032a8a086a076a37560822130321032a84296a586a28692868265213064b965b832a8a8b687b687a6a986a2868265
private theorem box12268_7_gram42_checked : box12268_7_gram42.checkToFrom row12268Orientation.signs (fun _ => false) box12268_7_gram41_left = true :=
  Tree.checkToFrom_close_eq box12268_7_gram42_run (by decide +kernel)

private def box12268_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_7_gram41_right.bind (run row12268Orientation.signs 32 0x619491a29172a15261525132729192712130321032a85197a37591a4a194a13221305120321064a932a8a9b672b6a586b286a28692865086a37582656082213065b832a8a9b7a8b697b6b986a986a586a2868265))).map Grid.toRows)
private def box12268_7_gram43_run0 : Option (Grid 12) := box12268_7_gram43_run0Rows.map Grid.ofRows
private theorem box12268_7_gram43_run0_eq : (box12268_7_gram41_right.bind (run row12268Orientation.signs 32 0x619491a29172a15261525132729192712130321032a85197a37591a4a194a13221305120321064a932a8a9b672b6a586b286a28692865086a37582656082213065b832a8a9b7a8b697b6b986a986a586a2868265)) = box12268_7_gram43_run0 := by decide +kernel

private def box12268_7_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_7_gram43_run0.bind (run row12268Orientation.signs 10 0x619491a29172a152615251327291927121303210))).map Grid.toRows)
private def box12268_7_gram43_run32 : Option (Grid 12) := box12268_7_gram43_run32Rows.map Grid.ofRows
private theorem box12268_7_gram43_run32_eq : (box12268_7_gram43_run0.bind (run row12268Orientation.signs 10 0x619491a29172a152615251327291927121303210)) = box12268_7_gram43_run32 := by decide +kernel

private theorem box12268_7_gram43_run : box12268_7_gram41_right.bind (run row12268Orientation.signs 42 0x619491a29172a15261525132729192712130321032a85197a37591a4a194a13221305120321064a932a8a9b672b6a586b286a28692865086a37582656082213065b832a8a9b7a8b697b6b986a986a586a2868265) = box12268_7_gram43_run32 :=
  run_from_eq row12268Orientation.signs 32 10 0x619491a29172a15261525132729192712130321032a85197a37591a4a194a13221305120321064a932a8a9b672b6a586b286a28692865086a37582656082213065b832a8a9b7a8b697b6b986a986a586a2868265 box12268_7_gram43_run0_eq (box12268_7_gram43_run32_eq)

def box12268_7_gram43 : Tree 12 := .close 42 0x619491a29172a15261525132729192712130321032a85197a37591a4a194a13221305120321064a932a8a9b672b6a586b286a28692865086a37582656082213065b832a8a9b7a8b697b6b986a986a586a2868265
private theorem box12268_7_gram43_checked : box12268_7_gram43.checkToFrom row12268Orientation.signs (fun _ => false) box12268_7_gram41_right = true :=
  Tree.checkToFrom_close_eq box12268_7_gram43_run (by decide +kernel)

def box12268_7_gram41 : Tree 12 := .split 6 0xa375a58665b8a9b7a3b7a7b6 6 8 (-32746399530355) box12268_7_gram42 box12268_7_gram43
private theorem box12268_7_gram41_checked : box12268_7_gram41.checkToFrom row12268Orientation.signs (fun _ => false) box12268_7_gram33_right = true :=
  Tree.checkToFrom_split_eq box12268_7_gram41_run box12268_7_gram41_left_eq box12268_7_gram41_right_eq box12268_7_gram42_checked box12268_7_gram43_checked

def box12268_7_gram33 : Tree 12 := .split 0 0x0 6 11 (-90745389818229) box12268_7_gram34 box12268_7_gram41
private theorem box12268_7_gram33_checked : box12268_7_gram33.checkToFrom row12268Orientation.signs (fun _ => false) box12268_7_gram25_right = true :=
  Tree.checkToFrom_split_eq box12268_7_gram33_run box12268_7_gram33_left_eq box12268_7_gram33_right_eq box12268_7_gram34_checked box12268_7_gram41_checked

def box12268_7_gram25 : Tree 12 := .split 0 0x0 6 8 (-44346197587930) box12268_7_gram26 box12268_7_gram33
private theorem box12268_7_gram25_checked : box12268_7_gram25.checkToFrom row12268Orientation.signs (fun _ => false) box12268_7_gram24_left = true :=
  Tree.checkToFrom_split_eq box12268_7_gram25_run box12268_7_gram25_left_eq box12268_7_gram25_right_eq box12268_7_gram26_checked box12268_7_gram33_checked

private def box12268_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_7_gram24_right.bind (run row12268Orientation.signs 32 0x321032a82197a8b672b697a6b29682b591a492712130321032a8a197a9b672b6b296a296b2a591a492712130321032a8a19782659174213074ba74a932a8b6a765a7a9b6a8b6a7b672b697a674a6a375826591a464a9b6a765a7a9b6a7b6a5b6b6a7a7b6b6a7a7b665b8b6a7a7b6a9b7b6a7a7b6))).map Grid.toRows)
private def box12268_7_gram44_run0 : Option (Grid 12) := box12268_7_gram44_run0Rows.map Grid.ofRows
private theorem box12268_7_gram44_run0_eq : (box12268_7_gram24_right.bind (run row12268Orientation.signs 32 0x321032a82197a8b672b697a6b29682b591a492712130321032a8a197a9b672b6b296a296b2a591a492712130321032a8a19782659174213074ba74a932a8b6a765a7a9b6a8b6a7b672b697a674a6a375826591a464a9b6a765a7a9b6a7b6a5b6b6a7a7b6b6a7a7b665b8b6a7a7b6a9b7b6a7a7b6)) = box12268_7_gram44_run0 := by decide +kernel

private def box12268_7_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_7_gram44_run0.bind (run row12268Orientation.signs 26 0x321032a82197a8b672b697a6b29682b591a492712130321032a8a197a9b672b6b296a296b2a591a492712130321032a8a1978265))).map Grid.toRows)
private def box12268_7_gram44_run32 : Option (Grid 12) := box12268_7_gram44_run32Rows.map Grid.ofRows
private theorem box12268_7_gram44_run32_eq : (box12268_7_gram44_run0.bind (run row12268Orientation.signs 26 0x321032a82197a8b672b697a6b29682b591a492712130321032a8a197a9b672b6b296a296b2a591a492712130321032a8a1978265)) = box12268_7_gram44_run32 := by decide +kernel

private theorem box12268_7_gram44_run : box12268_7_gram24_right.bind (run row12268Orientation.signs 58 0x321032a82197a8b672b697a6b29682b591a492712130321032a8a197a9b672b6b296a296b2a591a492712130321032a8a19782659174213074ba74a932a8b6a765a7a9b6a8b6a7b672b697a674a6a375826591a464a9b6a765a7a9b6a7b6a5b6b6a7a7b6b6a7a7b665b8b6a7a7b6a9b7b6a7a7b6) = box12268_7_gram44_run32 :=
  run_from_eq row12268Orientation.signs 32 26 0x321032a82197a8b672b697a6b29682b591a492712130321032a8a197a9b672b6b296a296b2a591a492712130321032a8a19782659174213074ba74a932a8b6a765a7a9b6a8b6a7b672b697a674a6a375826591a464a9b6a765a7a9b6a7b6a5b6b6a7a7b6b6a7a7b665b8b6a7a7b6a9b7b6a7a7b6 box12268_7_gram44_run0_eq (box12268_7_gram44_run32_eq)

def box12268_7_gram44 : Tree 12 := .close 58 0x321032a82197a8b672b697a6b29682b591a492712130321032a8a197a9b672b6b296a296b2a591a492712130321032a8a19782659174213074ba74a932a8b6a765a7a9b6a8b6a7b672b697a674a6a375826591a464a9b6a765a7a9b6a7b6a5b6b6a7a7b6b6a7a7b665b8b6a7a7b6a9b7b6a7a7b6
private theorem box12268_7_gram44_checked : box12268_7_gram44.checkToFrom row12268Orientation.signs (fun _ => false) box12268_7_gram24_right = true :=
  Tree.checkToFrom_close_eq box12268_7_gram44_run (by decide +kernel)

def box12268_7_gram24 : Tree 12 := .split 0 0x0 6 11 (-67545793703079) box12268_7_gram25 box12268_7_gram44
private theorem box12268_7_gram24_checked : box12268_7_gram24.checkToFrom row12268Orientation.signs (fun _ => false) box12268_7_gram14_right = true :=
  Tree.checkToFrom_split_eq box12268_7_gram24_run box12268_7_gram24_left_eq box12268_7_gram24_right_eq box12268_7_gram25_checked box12268_7_gram44_checked

def box12268_7_gram14 : Tree 12 := .split 0 0x0 6 8 (-67545793703079) box12268_7_gram15 box12268_7_gram24
theorem box12268_7_gram14_checked : box12268_7_gram14.checkToFrom row12268Orientation.signs (fun _ => false) box12268_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box12268_7_gram14_run box12268_7_gram14_left_eq box12268_7_gram14_right_eq box12268_7_gram15_checked box12268_7_gram24_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
