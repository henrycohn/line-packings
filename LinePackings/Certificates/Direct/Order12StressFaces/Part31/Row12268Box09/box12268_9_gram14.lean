module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box09.Bounds

/-! # Gram checks for row 12268 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12268_9_gram14_run : box12268_9_gram2_right.bind (run row12268Orientation.signs 0 0x0) = box12268_9_gram2_right :=
  run_from_zero row12268Orientation.signs 0 box12268_9_gram2_right

private def box12268_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_9_gram2_right 0 0 6 8 (-69094882116934) false).map Grid.toRows)
private def box12268_9_gram14_left : Option (Grid 12) := box12268_9_gram14_leftRows.map Grid.ofRows
private theorem box12268_9_gram14_left_eq : splitChild? row12268Orientation.signs box12268_9_gram2_right 0 0 6 8 (-69094882116934) false = box12268_9_gram14_left := by decide +kernel

private def box12268_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_9_gram2_right 0 0 6 8 (-69094882116934) true).map Grid.toRows)
private def box12268_9_gram14_right : Option (Grid 12) := box12268_9_gram14_rightRows.map Grid.ofRows
private theorem box12268_9_gram14_right_eq : splitChild? row12268Orientation.signs box12268_9_gram2_right 0 0 6 8 (-69094882116934) true = box12268_9_gram14_right := by decide +kernel

private theorem box12268_9_gram15_run : box12268_9_gram14_left.bind (run row12268Orientation.signs 0 0x0) = box12268_9_gram14_left :=
  run_from_zero row12268Orientation.signs 0 box12268_9_gram14_left

private def box12268_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_9_gram14_left 0 0 6 11 (-69094882116934) false).map Grid.toRows)
private def box12268_9_gram15_left : Option (Grid 12) := box12268_9_gram15_leftRows.map Grid.ofRows
private theorem box12268_9_gram15_left_eq : splitChild? row12268Orientation.signs box12268_9_gram14_left 0 0 6 11 (-69094882116934) false = box12268_9_gram15_left := by decide +kernel

private def box12268_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_9_gram14_left 0 0 6 11 (-69094882116934) true).map Grid.toRows)
private def box12268_9_gram15_right : Option (Grid 12) := box12268_9_gram15_rightRows.map Grid.ofRows
private theorem box12268_9_gram15_right_eq : splitChild? row12268Orientation.signs box12268_9_gram14_left 0 0 6 11 (-69094882116934) true = box12268_9_gram15_right := by decide +kernel

private def box12268_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_9_gram15_left.bind (run row12268Orientation.signs 1 0xa7b6))).map Grid.toRows)
private def box12268_9_gram16_run0 : Option (Grid 12) := box12268_9_gram16_run0Rows.map Grid.ofRows
private theorem box12268_9_gram16_run0_eq : (box12268_9_gram15_left.bind (run row12268Orientation.signs 1 0xa7b6)) = box12268_9_gram16_run0 := by decide +kernel

private theorem box12268_9_gram16_run : box12268_9_gram15_left.bind (run row12268Orientation.signs 1 0xa7b6) = box12268_9_gram16_run0 :=
  box12268_9_gram16_run0_eq

private def box12268_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_9_gram16_run0 0 0 6 8 (-91983619744444) false).map Grid.toRows)
private def box12268_9_gram16_left : Option (Grid 12) := box12268_9_gram16_leftRows.map Grid.ofRows
private theorem box12268_9_gram16_left_eq : splitChild? row12268Orientation.signs box12268_9_gram16_run0 0 0 6 8 (-91983619744444) false = box12268_9_gram16_left := by decide +kernel

private def box12268_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_9_gram16_run0 0 0 6 8 (-91983619744444) true).map Grid.toRows)
private def box12268_9_gram16_right : Option (Grid 12) := box12268_9_gram16_rightRows.map Grid.ofRows
private theorem box12268_9_gram16_right_eq : splitChild? row12268Orientation.signs box12268_9_gram16_run0 0 0 6 8 (-91983619744444) true = box12268_9_gram16_right := by decide +kernel

private def box12268_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_9_gram16_left.bind (run row12268Orientation.signs 25 0x91a4a18391b2b1a281a2a3212130321032b882b5b285a194a9b291b2213032b8928682b5b285b1838173a3b782b687a6b386))).map Grid.toRows)
private def box12268_9_gram17_run0 : Option (Grid 12) := box12268_9_gram17_run0Rows.map Grid.ofRows
private theorem box12268_9_gram17_run0_eq : (box12268_9_gram16_left.bind (run row12268Orientation.signs 25 0x91a4a18391b2b1a281a2a3212130321032b882b5b285a194a9b291b2213032b8928682b5b285b1838173a3b782b687a6b386)) = box12268_9_gram17_run0 := by decide +kernel

private theorem box12268_9_gram17_run : box12268_9_gram16_left.bind (run row12268Orientation.signs 25 0x91a4a18391b2b1a281a2a3212130321032b882b5b285a194a9b291b2213032b8928682b5b285b1838173a3b782b687a6b386) = box12268_9_gram17_run0 :=
  box12268_9_gram17_run0_eq

def box12268_9_gram17 : Tree 12 := .close 25 0x91a4a18391b2b1a281a2a3212130321032b882b5b285a194a9b291b2213032b8928682b5b285b1838173a3b782b687a6b386
private theorem box12268_9_gram17_checked : box12268_9_gram17.checkToFrom row12268Orientation.signs (fun _ => false) box12268_9_gram16_left = true :=
  Tree.checkToFrom_close_eq box12268_9_gram17_run (by decide +kernel)

private theorem box12268_9_gram18_run : box12268_9_gram16_right.bind (run row12268Orientation.signs 0 0x0) = box12268_9_gram16_right :=
  run_from_zero row12268Orientation.signs 0 box12268_9_gram16_right

private def box12268_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_9_gram16_right 0 0 6 11 (-91983619744444) false).map Grid.toRows)
private def box12268_9_gram18_left : Option (Grid 12) := box12268_9_gram18_leftRows.map Grid.ofRows
private theorem box12268_9_gram18_left_eq : splitChild? row12268Orientation.signs box12268_9_gram16_right 0 0 6 11 (-91983619744444) false = box12268_9_gram18_left := by decide +kernel

private def box12268_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_9_gram16_right 0 0 6 11 (-91983619744444) true).map Grid.toRows)
private def box12268_9_gram18_right : Option (Grid 12) := box12268_9_gram18_rightRows.map Grid.ofRows
private theorem box12268_9_gram18_right_eq : splitChild? row12268Orientation.signs box12268_9_gram16_right 0 0 6 11 (-91983619744444) true = box12268_9_gram18_right := by decide +kernel

private def box12268_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_9_gram18_left.bind (run row12268Orientation.signs 31 0xa194a183a9b291b2b1a281a2b132a3212130321032b8a2b682b5b285a194a9b291b2213032b8928682b5b285b1838173a3b7a9b6a7b687b692b682b6b386))).map Grid.toRows)
private def box12268_9_gram19_run0 : Option (Grid 12) := box12268_9_gram19_run0Rows.map Grid.ofRows
private theorem box12268_9_gram19_run0_eq : (box12268_9_gram18_left.bind (run row12268Orientation.signs 31 0xa194a183a9b291b2b1a281a2b132a3212130321032b8a2b682b5b285a194a9b291b2213032b8928682b5b285b1838173a3b7a9b6a7b687b692b682b6b386)) = box12268_9_gram19_run0 := by decide +kernel

private theorem box12268_9_gram19_run : box12268_9_gram18_left.bind (run row12268Orientation.signs 31 0xa194a183a9b291b2b1a281a2b132a3212130321032b8a2b682b5b285a194a9b291b2213032b8928682b5b285b1838173a3b7a9b6a7b687b692b682b6b386) = box12268_9_gram19_run0 :=
  box12268_9_gram19_run0_eq

def box12268_9_gram19 : Tree 12 := .close 31 0xa194a183a9b291b2b1a281a2b132a3212130321032b8a2b682b5b285a194a9b291b2213032b8928682b5b285b1838173a3b7a9b6a7b687b692b682b6b386
private theorem box12268_9_gram19_checked : box12268_9_gram19.checkToFrom row12268Orientation.signs (fun _ => false) box12268_9_gram18_left = true :=
  Tree.checkToFrom_close_eq box12268_9_gram19_run (by decide +kernel)

private def box12268_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_9_gram18_right.bind (run row12268Orientation.signs 14 0x82b5b296928682b5b296928682b5a9b7a8b6a7b672b6b296b9869286))).map Grid.toRows)
private def box12268_9_gram20_run0 : Option (Grid 12) := box12268_9_gram20_run0Rows.map Grid.ofRows
private theorem box12268_9_gram20_run0_eq : (box12268_9_gram18_right.bind (run row12268Orientation.signs 14 0x82b5b296928682b5b296928682b5a9b7a8b6a7b672b6b296b9869286)) = box12268_9_gram20_run0 := by decide +kernel

private theorem box12268_9_gram20_run : box12268_9_gram18_right.bind (run row12268Orientation.signs 14 0x82b5b296928682b5b296928682b5a9b7a8b6a7b672b6b296b9869286) = box12268_9_gram20_run0 :=
  box12268_9_gram20_run0_eq

private def box12268_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_9_gram20_run0 0 0 6 8 (-80539250930689) false).map Grid.toRows)
private def box12268_9_gram20_left : Option (Grid 12) := box12268_9_gram20_leftRows.map Grid.ofRows
private theorem box12268_9_gram20_left_eq : splitChild? row12268Orientation.signs box12268_9_gram20_run0 0 0 6 8 (-80539250930689) false = box12268_9_gram20_left := by decide +kernel

private def box12268_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_9_gram20_run0 0 0 6 8 (-80539250930689) true).map Grid.toRows)
private def box12268_9_gram20_right : Option (Grid 12) := box12268_9_gram20_rightRows.map Grid.ofRows
private theorem box12268_9_gram20_right_eq : splitChild? row12268Orientation.signs box12268_9_gram20_run0 0 0 6 8 (-80539250930689) true = box12268_9_gram20_right := by decide +kernel

private def box12268_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_9_gram20_left.bind (run row12268Orientation.signs 32 0x63212130321061ba21b932a8b1a7b1979286b186a27682b5b28591a461a4a19482a391b2a1322130321032a8219772969286a27682b5b28591a42130321064a9219797a67296a986928682b5b28591a4b18381736173a3b763b7a9b6a8b687b682b697a6b986a986b386a386))).map Grid.toRows)
private def box12268_9_gram21_run0 : Option (Grid 12) := box12268_9_gram21_run0Rows.map Grid.ofRows
private theorem box12268_9_gram21_run0_eq : (box12268_9_gram20_left.bind (run row12268Orientation.signs 32 0x63212130321061ba21b932a8b1a7b1979286b186a27682b5b28591a461a4a19482a391b2a1322130321032a8219772969286a27682b5b28591a42130321064a9219797a67296a986928682b5b28591a4b18381736173a3b763b7a9b6a8b687b682b697a6b986a986b386a386)) = box12268_9_gram21_run0 := by decide +kernel

private def box12268_9_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_9_gram21_run0.bind (run row12268Orientation.signs 22 0x63212130321061ba21b932a8b1a7b1979286b186a27682b5b28591a461a4a19482a391b2a1322130321032a8))).map Grid.toRows)
private def box12268_9_gram21_run32 : Option (Grid 12) := box12268_9_gram21_run32Rows.map Grid.ofRows
private theorem box12268_9_gram21_run32_eq : (box12268_9_gram21_run0.bind (run row12268Orientation.signs 22 0x63212130321061ba21b932a8b1a7b1979286b186a27682b5b28591a461a4a19482a391b2a1322130321032a8)) = box12268_9_gram21_run32 := by decide +kernel

private theorem box12268_9_gram21_run : box12268_9_gram20_left.bind (run row12268Orientation.signs 54 0x63212130321061ba21b932a8b1a7b1979286b186a27682b5b28591a461a4a19482a391b2a1322130321032a8219772969286a27682b5b28591a42130321064a9219797a67296a986928682b5b28591a4b18381736173a3b763b7a9b6a8b687b682b697a6b986a986b386a386) = box12268_9_gram21_run32 :=
  run_from_eq row12268Orientation.signs 32 22 0x63212130321061ba21b932a8b1a7b1979286b186a27682b5b28591a461a4a19482a391b2a1322130321032a8219772969286a27682b5b28591a42130321064a9219797a67296a986928682b5b28591a4b18381736173a3b763b7a9b6a8b687b682b697a6b986a986b386a386 box12268_9_gram21_run0_eq (box12268_9_gram21_run32_eq)

def box12268_9_gram21 : Tree 12 := .close 54 0x63212130321061ba21b932a8b1a7b1979286b186a27682b5b28591a461a4a19482a391b2a1322130321032a8219772969286a27682b5b28591a42130321064a9219797a67296a986928682b5b28591a4b18381736173a3b763b7a9b6a8b687b682b697a6b986a986b386a386
private theorem box12268_9_gram21_checked : box12268_9_gram21.checkToFrom row12268Orientation.signs (fun _ => false) box12268_9_gram20_left = true :=
  Tree.checkToFrom_close_eq box12268_9_gram21_run (by decide +kernel)

private def box12268_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_9_gram20_right.bind (run row12268Orientation.signs 10 0x729691a497a6a9869286826565b8a9b7a8b6b986))).map Grid.toRows)
private def box12268_9_gram22_run0 : Option (Grid 12) := box12268_9_gram22_run0Rows.map Grid.ofRows
private theorem box12268_9_gram22_run0_eq : (box12268_9_gram20_right.bind (run row12268Orientation.signs 10 0x729691a497a6a9869286826565b8a9b7a8b6b986)) = box12268_9_gram22_run0 := by decide +kernel

private theorem box12268_9_gram22_run : box12268_9_gram20_right.bind (run row12268Orientation.signs 10 0x729691a497a6a9869286826565b8a9b7a8b6b986) = box12268_9_gram22_run0 :=
  box12268_9_gram22_run0_eq

private def box12268_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_9_gram22_run0 0 0 6 11 (-80539250930689) false).map Grid.toRows)
private def box12268_9_gram22_left : Option (Grid 12) := box12268_9_gram22_leftRows.map Grid.ofRows
private theorem box12268_9_gram22_left_eq : splitChild? row12268Orientation.signs box12268_9_gram22_run0 0 0 6 11 (-80539250930689) false = box12268_9_gram22_left := by decide +kernel

private def box12268_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_9_gram22_run0 0 0 6 11 (-80539250930689) true).map Grid.toRows)
private def box12268_9_gram22_right : Option (Grid 12) := box12268_9_gram22_rightRows.map Grid.ofRows
private theorem box12268_9_gram22_right_eq : splitChild? row12268Orientation.signs box12268_9_gram22_run0 0 0 6 11 (-80539250930689) true = box12268_9_gram22_right := by decide +kernel

private def box12268_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_9_gram22_left.bind (run row12268Orientation.signs 13 0xa1949172a13292712130321032a8a3b72197a8b6a7b672b6b386))).map Grid.toRows)
private def box12268_9_gram23_run0 : Option (Grid 12) := box12268_9_gram23_run0Rows.map Grid.ofRows
private theorem box12268_9_gram23_run0_eq : (box12268_9_gram22_left.bind (run row12268Orientation.signs 13 0xa1949172a13292712130321032a8a3b72197a8b6a7b672b6b386)) = box12268_9_gram23_run0 := by decide +kernel

private theorem box12268_9_gram23_run : box12268_9_gram22_left.bind (run row12268Orientation.signs 13 0xa1949172a13292712130321032a8a3b72197a8b6a7b672b6b386) = box12268_9_gram23_run0 :=
  box12268_9_gram23_run0_eq

def box12268_9_gram23 : Tree 12 := .close 13 0xa1949172a13292712130321032a8a3b72197a8b6a7b672b6b386
private theorem box12268_9_gram23_checked : box12268_9_gram23.checkToFrom row12268Orientation.signs (fun _ => false) box12268_9_gram22_left = true :=
  Tree.checkToFrom_close_eq box12268_9_gram23_run (by decide +kernel)

private def box12268_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_9_gram22_right.bind (run row12268Orientation.signs 13 0xa1949172a1322130321032a8a3b72197b387a8b6a7b687b672b6))).map Grid.toRows)
private def box12268_9_gram24_run0 : Option (Grid 12) := box12268_9_gram24_run0Rows.map Grid.ofRows
private theorem box12268_9_gram24_run0_eq : (box12268_9_gram22_right.bind (run row12268Orientation.signs 13 0xa1949172a1322130321032a8a3b72197b387a8b6a7b687b672b6)) = box12268_9_gram24_run0 := by decide +kernel

private theorem box12268_9_gram24_run : box12268_9_gram22_right.bind (run row12268Orientation.signs 13 0xa1949172a1322130321032a8a3b72197b387a8b6a7b687b672b6) = box12268_9_gram24_run0 :=
  box12268_9_gram24_run0_eq

def box12268_9_gram24 : Tree 12 := .close 13 0xa1949172a1322130321032a8a3b72197b387a8b6a7b687b672b6
private theorem box12268_9_gram24_checked : box12268_9_gram24.checkToFrom row12268Orientation.signs (fun _ => false) box12268_9_gram22_right = true :=
  Tree.checkToFrom_close_eq box12268_9_gram24_run (by decide +kernel)

def box12268_9_gram22 : Tree 12 := .split 10 0x729691a497a6a9869286826565b8a9b7a8b6b986 6 11 (-80539250930689) box12268_9_gram23 box12268_9_gram24
private theorem box12268_9_gram22_checked : box12268_9_gram22.checkToFrom row12268Orientation.signs (fun _ => false) box12268_9_gram20_right = true :=
  Tree.checkToFrom_split_eq box12268_9_gram22_run box12268_9_gram22_left_eq box12268_9_gram22_right_eq box12268_9_gram23_checked box12268_9_gram24_checked

def box12268_9_gram20 : Tree 12 := .split 14 0x82b5b296928682b5b296928682b5a9b7a8b6a7b672b6b296b9869286 6 8 (-80539250930689) box12268_9_gram21 box12268_9_gram22
private theorem box12268_9_gram20_checked : box12268_9_gram20.checkToFrom row12268Orientation.signs (fun _ => false) box12268_9_gram18_right = true :=
  Tree.checkToFrom_split_eq box12268_9_gram20_run box12268_9_gram20_left_eq box12268_9_gram20_right_eq box12268_9_gram21_checked box12268_9_gram22_checked

def box12268_9_gram18 : Tree 12 := .split 0 0x0 6 11 (-91983619744444) box12268_9_gram19 box12268_9_gram20
private theorem box12268_9_gram18_checked : box12268_9_gram18.checkToFrom row12268Orientation.signs (fun _ => false) box12268_9_gram16_right = true :=
  Tree.checkToFrom_split_eq box12268_9_gram18_run box12268_9_gram18_left_eq box12268_9_gram18_right_eq box12268_9_gram19_checked box12268_9_gram20_checked

def box12268_9_gram16 : Tree 12 := .split 1 0xa7b6 6 8 (-91983619744444) box12268_9_gram17 box12268_9_gram18
private theorem box12268_9_gram16_checked : box12268_9_gram16.checkToFrom row12268Orientation.signs (fun _ => false) box12268_9_gram15_left = true :=
  Tree.checkToFrom_split_eq box12268_9_gram16_run box12268_9_gram16_left_eq box12268_9_gram16_right_eq box12268_9_gram17_checked box12268_9_gram18_checked

private def box12268_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_9_gram15_right.bind (run row12268Orientation.signs 32 0x829686b582b5b28582a36532927121303210219772b697a67296928682b5b28591a482a3a183817321303210a3b763b7b6a72197a9b6a8b6a7b687b692b672b697a67296b386928682b5b2a591a4a1838173a3b7b6a7a9b6a8b6a7b687b6a5b697a6b38665b8b6a7a9b6a7b6a9b7b6a7a7b6))).map Grid.toRows)
private def box12268_9_gram25_run0 : Option (Grid 12) := box12268_9_gram25_run0Rows.map Grid.ofRows
private theorem box12268_9_gram25_run0_eq : (box12268_9_gram15_right.bind (run row12268Orientation.signs 32 0x829686b582b5b28582a36532927121303210219772b697a67296928682b5b28591a482a3a183817321303210a3b763b7b6a72197a9b6a8b6a7b687b692b672b697a67296b386928682b5b2a591a4a1838173a3b7b6a7a9b6a8b6a7b687b6a5b697a6b38665b8b6a7a9b6a7b6a9b7b6a7a7b6)) = box12268_9_gram25_run0 := by decide +kernel

private def box12268_9_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_9_gram25_run0.bind (run row12268Orientation.signs 25 0x829686b582b5b28582a36532927121303210219772b697a67296928682b5b28591a482a3a183817321303210a3b763b7b6a7))).map Grid.toRows)
private def box12268_9_gram25_run32 : Option (Grid 12) := box12268_9_gram25_run32Rows.map Grid.ofRows
private theorem box12268_9_gram25_run32_eq : (box12268_9_gram25_run0.bind (run row12268Orientation.signs 25 0x829686b582b5b28582a36532927121303210219772b697a67296928682b5b28591a482a3a183817321303210a3b763b7b6a7)) = box12268_9_gram25_run32 := by decide +kernel

private theorem box12268_9_gram25_run : box12268_9_gram15_right.bind (run row12268Orientation.signs 57 0x829686b582b5b28582a36532927121303210219772b697a67296928682b5b28591a482a3a183817321303210a3b763b7b6a72197a9b6a8b6a7b687b692b672b697a67296b386928682b5b2a591a4a1838173a3b7b6a7a9b6a8b6a7b687b6a5b697a6b38665b8b6a7a9b6a7b6a9b7b6a7a7b6) = box12268_9_gram25_run32 :=
  run_from_eq row12268Orientation.signs 32 25 0x829686b582b5b28582a36532927121303210219772b697a67296928682b5b28591a482a3a183817321303210a3b763b7b6a72197a9b6a8b6a7b687b692b672b697a67296b386928682b5b2a591a4a1838173a3b7b6a7a9b6a8b6a7b687b6a5b697a6b38665b8b6a7a9b6a7b6a9b7b6a7a7b6 box12268_9_gram25_run0_eq (box12268_9_gram25_run32_eq)

def box12268_9_gram25 : Tree 12 := .close 57 0x829686b582b5b28582a36532927121303210219772b697a67296928682b5b28591a482a3a183817321303210a3b763b7b6a72197a9b6a8b6a7b687b692b672b697a67296b386928682b5b2a591a4a1838173a3b7b6a7a9b6a8b6a7b687b6a5b697a6b38665b8b6a7a9b6a7b6a9b7b6a7a7b6
private theorem box12268_9_gram25_checked : box12268_9_gram25.checkToFrom row12268Orientation.signs (fun _ => false) box12268_9_gram15_right = true :=
  Tree.checkToFrom_close_eq box12268_9_gram25_run (by decide +kernel)

def box12268_9_gram15 : Tree 12 := .split 0 0x0 6 11 (-69094882116934) box12268_9_gram16 box12268_9_gram25
private theorem box12268_9_gram15_checked : box12268_9_gram15.checkToFrom row12268Orientation.signs (fun _ => false) box12268_9_gram14_left = true :=
  Tree.checkToFrom_split_eq box12268_9_gram15_run box12268_9_gram15_left_eq box12268_9_gram15_right_eq box12268_9_gram16_checked box12268_9_gram25_checked

private theorem box12268_9_gram26_run : box12268_9_gram14_right.bind (run row12268Orientation.signs 0 0x0) = box12268_9_gram14_right :=
  run_from_zero row12268Orientation.signs 0 box12268_9_gram14_right

private def box12268_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_9_gram14_right 0 0 6 11 (-69094882116934) false).map Grid.toRows)
private def box12268_9_gram26_left : Option (Grid 12) := box12268_9_gram26_leftRows.map Grid.ofRows
private theorem box12268_9_gram26_left_eq : splitChild? row12268Orientation.signs box12268_9_gram14_right 0 0 6 11 (-69094882116934) false = box12268_9_gram26_left := by decide +kernel

private def box12268_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_9_gram14_right 0 0 6 11 (-69094882116934) true).map Grid.toRows)
private def box12268_9_gram26_right : Option (Grid 12) := box12268_9_gram26_rightRows.map Grid.ofRows
private theorem box12268_9_gram26_right_eq : splitChild? row12268Orientation.signs box12268_9_gram14_right 0 0 6 11 (-69094882116934) true = box12268_9_gram26_right := by decide +kernel

private def box12268_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_9_gram26_left.bind (run row12268Orientation.signs 1 0x64b9))).map Grid.toRows)
private def box12268_9_gram27_run0 : Option (Grid 12) := box12268_9_gram27_run0Rows.map Grid.ofRows
private theorem box12268_9_gram27_run0_eq : (box12268_9_gram26_left.bind (run row12268Orientation.signs 1 0x64b9)) = box12268_9_gram27_run0 := by decide +kernel

private theorem box12268_9_gram27_run : box12268_9_gram26_left.bind (run row12268Orientation.signs 1 0x64b9) = box12268_9_gram27_run0 :=
  box12268_9_gram27_run0_eq

private def box12268_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_9_gram27_run0 0 0 6 8 (-46206144489424) false).map Grid.toRows)
private def box12268_9_gram27_left : Option (Grid 12) := box12268_9_gram27_leftRows.map Grid.ofRows
private theorem box12268_9_gram27_left_eq : splitChild? row12268Orientation.signs box12268_9_gram27_run0 0 0 6 8 (-46206144489424) false = box12268_9_gram27_left := by decide +kernel

private def box12268_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_9_gram27_run0 0 0 6 8 (-46206144489424) true).map Grid.toRows)
private def box12268_9_gram27_right : Option (Grid 12) := box12268_9_gram27_rightRows.map Grid.ofRows
private theorem box12268_9_gram27_right_eq : splitChild? row12268Orientation.signs box12268_9_gram27_run0 0 0 6 8 (-46206144489424) true = box12268_9_gram27_right := by decide +kernel

private def box12268_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_9_gram27_left.bind (run row12268Orientation.signs 1 0xb386))).map Grid.toRows)
private def box12268_9_gram28_run0 : Option (Grid 12) := box12268_9_gram28_run0Rows.map Grid.ofRows
private theorem box12268_9_gram28_run0_eq : (box12268_9_gram27_left.bind (run row12268Orientation.signs 1 0xb386)) = box12268_9_gram28_run0 := by decide +kernel

private theorem box12268_9_gram28_run : box12268_9_gram27_left.bind (run row12268Orientation.signs 1 0xb386) = box12268_9_gram28_run0 :=
  box12268_9_gram28_run0_eq

private def box12268_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_9_gram28_run0 0 0 6 11 (-91983619744444) false).map Grid.toRows)
private def box12268_9_gram28_left : Option (Grid 12) := box12268_9_gram28_leftRows.map Grid.ofRows
private theorem box12268_9_gram28_left_eq : splitChild? row12268Orientation.signs box12268_9_gram28_run0 0 0 6 11 (-91983619744444) false = box12268_9_gram28_left := by decide +kernel

private def box12268_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_9_gram28_run0 0 0 6 11 (-91983619744444) true).map Grid.toRows)
private def box12268_9_gram28_right : Option (Grid 12) := box12268_9_gram28_rightRows.map Grid.ofRows
private theorem box12268_9_gram28_right_eq : splitChild? row12268Orientation.signs box12268_9_gram28_run0 0 0 6 11 (-91983619744444) true = box12268_9_gram28_right := by decide +kernel

private def box12268_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_9_gram28_left.bind (run row12268Orientation.signs 11 0x82b5b28582b5b285617363b7a7b692b682b672b6b386))).map Grid.toRows)
private def box12268_9_gram29_run0 : Option (Grid 12) := box12268_9_gram29_run0Rows.map Grid.ofRows
private theorem box12268_9_gram29_run0_eq : (box12268_9_gram28_left.bind (run row12268Orientation.signs 11 0x82b5b28582b5b285617363b7a7b692b682b672b6b386)) = box12268_9_gram29_run0 := by decide +kernel

private theorem box12268_9_gram29_run : box12268_9_gram28_left.bind (run row12268Orientation.signs 11 0x82b5b28582b5b285617363b7a7b692b682b672b6b386) = box12268_9_gram29_run0 :=
  box12268_9_gram29_run0_eq

private def box12268_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_9_gram29_run0 0 0 6 8 (-57650513303179) false).map Grid.toRows)
private def box12268_9_gram29_left : Option (Grid 12) := box12268_9_gram29_leftRows.map Grid.ofRows
private theorem box12268_9_gram29_left_eq : splitChild? row12268Orientation.signs box12268_9_gram29_run0 0 0 6 8 (-57650513303179) false = box12268_9_gram29_left := by decide +kernel

private def box12268_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_9_gram29_run0 0 0 6 8 (-57650513303179) true).map Grid.toRows)
private def box12268_9_gram29_right : Option (Grid 12) := box12268_9_gram29_rightRows.map Grid.ofRows
private theorem box12268_9_gram29_right_eq : splitChild? row12268Orientation.signs box12268_9_gram29_run0 0 0 6 8 (-57650513303179) true = box12268_9_gram29_right := by decide +kernel

private def box12268_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_9_gram29_left.bind (run row12268Orientation.signs 32 0x9132934143212130321042a9219772964296938692864286328682b5b28591a4a1322130a3b793b797a6a296a986b386328682b5b28564b9a9b763b7a8b697b682b6b986b386a386))).map Grid.toRows)
private def box12268_9_gram30_run0 : Option (Grid 12) := box12268_9_gram30_run0Rows.map Grid.ofRows
private theorem box12268_9_gram30_run0_eq : (box12268_9_gram29_left.bind (run row12268Orientation.signs 32 0x9132934143212130321042a9219772964296938692864286328682b5b28591a4a1322130a3b793b797a6a296a986b386328682b5b28564b9a9b763b7a8b697b682b6b986b386a386)) = box12268_9_gram30_run0 := by decide +kernel

private def box12268_9_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_9_gram30_run0.bind (run row12268Orientation.signs 4 0x9132934143212130))).map Grid.toRows)
private def box12268_9_gram30_run32 : Option (Grid 12) := box12268_9_gram30_run32Rows.map Grid.ofRows
private theorem box12268_9_gram30_run32_eq : (box12268_9_gram30_run0.bind (run row12268Orientation.signs 4 0x9132934143212130)) = box12268_9_gram30_run32 := by decide +kernel

private theorem box12268_9_gram30_run : box12268_9_gram29_left.bind (run row12268Orientation.signs 36 0x9132934143212130321042a9219772964296938692864286328682b5b28591a4a1322130a3b793b797a6a296a986b386328682b5b28564b9a9b763b7a8b697b682b6b986b386a386) = box12268_9_gram30_run32 :=
  run_from_eq row12268Orientation.signs 32 4 0x9132934143212130321042a9219772964296938692864286328682b5b28591a4a1322130a3b793b797a6a296a986b386328682b5b28564b9a9b763b7a8b697b682b6b986b386a386 box12268_9_gram30_run0_eq (box12268_9_gram30_run32_eq)

def box12268_9_gram30 : Tree 12 := .close 36 0x9132934143212130321042a9219772964296938692864286328682b5b28591a4a1322130a3b793b797a6a296a986b386328682b5b28564b9a9b763b7a8b697b682b6b986b386a386
private theorem box12268_9_gram30_checked : box12268_9_gram30.checkToFrom row12268Orientation.signs (fun _ => false) box12268_9_gram29_left = true :=
  Tree.checkToFrom_close_eq box12268_9_gram30_run (by decide +kernel)

private def box12268_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_9_gram29_right.bind (run row12268Orientation.signs 25 0x91727291927172612130321021b9619891a481b9b197a19791a4b1a2a19791a497a6a986a9b69286826565b8a9b7a8b6b986))).map Grid.toRows)
private def box12268_9_gram31_run0 : Option (Grid 12) := box12268_9_gram31_run0Rows.map Grid.ofRows
private theorem box12268_9_gram31_run0_eq : (box12268_9_gram29_right.bind (run row12268Orientation.signs 25 0x91727291927172612130321021b9619891a481b9b197a19791a4b1a2a19791a497a6a986a9b69286826565b8a9b7a8b6b986)) = box12268_9_gram31_run0 := by decide +kernel

private theorem box12268_9_gram31_run : box12268_9_gram29_right.bind (run row12268Orientation.signs 25 0x91727291927172612130321021b9619891a481b9b197a19791a4b1a2a19791a497a6a986a9b69286826565b8a9b7a8b6b986) = box12268_9_gram31_run0 :=
  box12268_9_gram31_run0_eq

def box12268_9_gram31 : Tree 12 := .close 25 0x91727291927172612130321021b9619891a481b9b197a19791a4b1a2a19791a497a6a986a9b69286826565b8a9b7a8b6b986
private theorem box12268_9_gram31_checked : box12268_9_gram31.checkToFrom row12268Orientation.signs (fun _ => false) box12268_9_gram29_right = true :=
  Tree.checkToFrom_close_eq box12268_9_gram31_run (by decide +kernel)

def box12268_9_gram29 : Tree 12 := .split 11 0x82b5b28582b5b285617363b7a7b692b682b672b6b386 6 8 (-57650513303179) box12268_9_gram30 box12268_9_gram31
private theorem box12268_9_gram29_checked : box12268_9_gram29.checkToFrom row12268Orientation.signs (fun _ => false) box12268_9_gram28_left = true :=
  Tree.checkToFrom_split_eq box12268_9_gram29_run box12268_9_gram29_left_eq box12268_9_gram29_right_eq box12268_9_gram30_checked box12268_9_gram31_checked

private def box12268_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_9_gram28_right.bind (run row12268Orientation.signs 4 0x87a6a3b7a7b672b6))).map Grid.toRows)
private def box12268_9_gram32_run0 : Option (Grid 12) := box12268_9_gram32_run0Rows.map Grid.ofRows
private theorem box12268_9_gram32_run0_eq : (box12268_9_gram28_right.bind (run row12268Orientation.signs 4 0x87a6a3b7a7b672b6)) = box12268_9_gram32_run0 := by decide +kernel

private theorem box12268_9_gram32_run : box12268_9_gram28_right.bind (run row12268Orientation.signs 4 0x87a6a3b7a7b672b6) = box12268_9_gram32_run0 :=
  box12268_9_gram32_run0_eq

private def box12268_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_9_gram32_run0 0 0 6 8 (-57650513303179) false).map Grid.toRows)
private def box12268_9_gram32_left : Option (Grid 12) := box12268_9_gram32_leftRows.map Grid.ofRows
private theorem box12268_9_gram32_left_eq : splitChild? row12268Orientation.signs box12268_9_gram32_run0 0 0 6 8 (-57650513303179) false = box12268_9_gram32_left := by decide +kernel

private def box12268_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_9_gram32_run0 0 0 6 8 (-57650513303179) true).map Grid.toRows)
private def box12268_9_gram32_right : Option (Grid 12) := box12268_9_gram32_rightRows.map Grid.ofRows
private theorem box12268_9_gram32_right_eq : splitChild? row12268Orientation.signs box12268_9_gram32_run0 0 0 6 8 (-57650513303179) true = box12268_9_gram32_right := by decide +kernel

private def box12268_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_9_gram32_left.bind (run row12268Orientation.signs 25 0xa194a18391a281a2a32121303210a19491a2a1949172213032a87296a986a2869286826565b8a9b7a3b7a8b6b986b386a386))).map Grid.toRows)
private def box12268_9_gram33_run0 : Option (Grid 12) := box12268_9_gram33_run0Rows.map Grid.ofRows
private theorem box12268_9_gram33_run0_eq : (box12268_9_gram32_left.bind (run row12268Orientation.signs 25 0xa194a18391a281a2a32121303210a19491a2a1949172213032a87296a986a2869286826565b8a9b7a3b7a8b6b986b386a386)) = box12268_9_gram33_run0 := by decide +kernel

private theorem box12268_9_gram33_run : box12268_9_gram32_left.bind (run row12268Orientation.signs 25 0xa194a18391a281a2a32121303210a19491a2a1949172213032a87296a986a2869286826565b8a9b7a3b7a8b6b986b386a386) = box12268_9_gram33_run0 :=
  box12268_9_gram33_run0_eq

def box12268_9_gram33 : Tree 12 := .close 25 0xa194a18391a281a2a32121303210a19491a2a1949172213032a87296a986a2869286826565b8a9b7a3b7a8b6b986b386a386
private theorem box12268_9_gram33_checked : box12268_9_gram33.checkToFrom row12268Orientation.signs (fun _ => false) box12268_9_gram32_left = true :=
  Tree.checkToFrom_close_eq box12268_9_gram33_run (by decide +kernel)

private def box12268_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_9_gram32_right.bind (run row12268Orientation.signs 32 0x97212130321021b932a8b197b18691a461a4a194b183a183718391a281a2a132a3212130321032a8a19491a2a132a32121303210a19491a2a13221303210a19491a2a13221303210a194917221303210a375213032a87296a586b286a2869286826565b8a9b7a8b687b6b986a986))).map Grid.toRows)
private def box12268_9_gram34_run0 : Option (Grid 12) := box12268_9_gram34_run0Rows.map Grid.ofRows
private theorem box12268_9_gram34_run0_eq : (box12268_9_gram32_right.bind (run row12268Orientation.signs 32 0x97212130321021b932a8b197b18691a461a4a194b183a183718391a281a2a132a3212130321032a8a19491a2a132a32121303210a19491a2a13221303210a19491a2a13221303210a194917221303210a375213032a87296a586b286a2869286826565b8a9b7a8b687b6b986a986)) = box12268_9_gram34_run0 := by decide +kernel

private def box12268_9_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_9_gram34_run0.bind (run row12268Orientation.signs 23 0x97212130321021b932a8b197b18691a461a4a194b183a183718391a281a2a132a3212130321032a8a19491a2a132))).map Grid.toRows)
private def box12268_9_gram34_run32 : Option (Grid 12) := box12268_9_gram34_run32Rows.map Grid.ofRows
private theorem box12268_9_gram34_run32_eq : (box12268_9_gram34_run0.bind (run row12268Orientation.signs 23 0x97212130321021b932a8b197b18691a461a4a194b183a183718391a281a2a132a3212130321032a8a19491a2a132)) = box12268_9_gram34_run32 := by decide +kernel

private theorem box12268_9_gram34_run : box12268_9_gram32_right.bind (run row12268Orientation.signs 55 0x97212130321021b932a8b197b18691a461a4a194b183a183718391a281a2a132a3212130321032a8a19491a2a132a32121303210a19491a2a13221303210a19491a2a13221303210a194917221303210a375213032a87296a586b286a2869286826565b8a9b7a8b687b6b986a986) = box12268_9_gram34_run32 :=
  run_from_eq row12268Orientation.signs 32 23 0x97212130321021b932a8b197b18691a461a4a194b183a183718391a281a2a132a3212130321032a8a19491a2a132a32121303210a19491a2a13221303210a19491a2a13221303210a194917221303210a375213032a87296a586b286a2869286826565b8a9b7a8b687b6b986a986 box12268_9_gram34_run0_eq (box12268_9_gram34_run32_eq)

def box12268_9_gram34 : Tree 12 := .close 55 0x97212130321021b932a8b197b18691a461a4a194b183a183718391a281a2a132a3212130321032a8a19491a2a132a32121303210a19491a2a13221303210a19491a2a13221303210a194917221303210a375213032a87296a586b286a2869286826565b8a9b7a8b687b6b986a986
private theorem box12268_9_gram34_checked : box12268_9_gram34.checkToFrom row12268Orientation.signs (fun _ => false) box12268_9_gram32_right = true :=
  Tree.checkToFrom_close_eq box12268_9_gram34_run (by decide +kernel)

def box12268_9_gram32 : Tree 12 := .split 4 0x87a6a3b7a7b672b6 6 8 (-57650513303179) box12268_9_gram33 box12268_9_gram34
private theorem box12268_9_gram32_checked : box12268_9_gram32.checkToFrom row12268Orientation.signs (fun _ => false) box12268_9_gram28_right = true :=
  Tree.checkToFrom_split_eq box12268_9_gram32_run box12268_9_gram32_left_eq box12268_9_gram32_right_eq box12268_9_gram33_checked box12268_9_gram34_checked

def box12268_9_gram28 : Tree 12 := .split 1 0xb386 6 11 (-91983619744444) box12268_9_gram29 box12268_9_gram32
private theorem box12268_9_gram28_checked : box12268_9_gram28.checkToFrom row12268Orientation.signs (fun _ => false) box12268_9_gram27_left = true :=
  Tree.checkToFrom_split_eq box12268_9_gram28_run box12268_9_gram28_left_eq box12268_9_gram28_right_eq box12268_9_gram29_checked box12268_9_gram32_checked

private theorem box12268_9_gram35_run : box12268_9_gram27_right.bind (run row12268Orientation.signs 0 0x0) = box12268_9_gram27_right :=
  run_from_zero row12268Orientation.signs 0 box12268_9_gram27_right

private def box12268_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_9_gram27_right 0 0 6 11 (-91983619744444) false).map Grid.toRows)
private def box12268_9_gram35_left : Option (Grid 12) := box12268_9_gram35_leftRows.map Grid.ofRows
private theorem box12268_9_gram35_left_eq : splitChild? row12268Orientation.signs box12268_9_gram27_right 0 0 6 11 (-91983619744444) false = box12268_9_gram35_left := by decide +kernel

private def box12268_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_9_gram27_right 0 0 6 11 (-91983619744444) true).map Grid.toRows)
private def box12268_9_gram35_right : Option (Grid 12) := box12268_9_gram35_rightRows.map Grid.ofRows
private theorem box12268_9_gram35_right_eq : splitChild? row12268Orientation.signs box12268_9_gram27_right 0 0 6 11 (-91983619744444) true = box12268_9_gram35_right := by decide +kernel

private def box12268_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_9_gram35_left.bind (run row12268Orientation.signs 2 0x63b7b386))).map Grid.toRows)
private def box12268_9_gram36_run0 : Option (Grid 12) := box12268_9_gram36_run0Rows.map Grid.ofRows
private theorem box12268_9_gram36_run0_eq : (box12268_9_gram35_left.bind (run row12268Orientation.signs 2 0x63b7b386)) = box12268_9_gram36_run0 := by decide +kernel

private theorem box12268_9_gram36_run : box12268_9_gram35_left.bind (run row12268Orientation.signs 2 0x63b7b386) = box12268_9_gram36_run0 :=
  box12268_9_gram36_run0_eq

private def box12268_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_9_gram36_run0 0 0 6 8 (-34761775675669) false).map Grid.toRows)
private def box12268_9_gram36_left : Option (Grid 12) := box12268_9_gram36_leftRows.map Grid.ofRows
private theorem box12268_9_gram36_left_eq : splitChild? row12268Orientation.signs box12268_9_gram36_run0 0 0 6 8 (-34761775675669) false = box12268_9_gram36_left := by decide +kernel

private def box12268_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_9_gram36_run0 0 0 6 8 (-34761775675669) true).map Grid.toRows)
private def box12268_9_gram36_right : Option (Grid 12) := box12268_9_gram36_rightRows.map Grid.ofRows
private theorem box12268_9_gram36_right_eq : splitChild? row12268Orientation.signs box12268_9_gram36_run0 0 0 6 8 (-34761775675669) true = box12268_9_gram36_right := by decide +kernel

private def box12268_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_9_gram36_left.bind (run row12268Orientation.signs 10 0x32102130a2863286826565b863b7a8b6b386a386))).map Grid.toRows)
private def box12268_9_gram37_run0 : Option (Grid 12) := box12268_9_gram37_run0Rows.map Grid.ofRows
private theorem box12268_9_gram37_run0_eq : (box12268_9_gram36_left.bind (run row12268Orientation.signs 10 0x32102130a2863286826565b863b7a8b6b386a386)) = box12268_9_gram37_run0 := by decide +kernel

private theorem box12268_9_gram37_run : box12268_9_gram36_left.bind (run row12268Orientation.signs 10 0x32102130a2863286826565b863b7a8b6b386a386) = box12268_9_gram37_run0 :=
  box12268_9_gram37_run0_eq

private def box12268_9_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_9_gram37_run0 0 0 6 11 (-103427988558199) false).map Grid.toRows)
private def box12268_9_gram37_left : Option (Grid 12) := box12268_9_gram37_leftRows.map Grid.ofRows
private theorem box12268_9_gram37_left_eq : splitChild? row12268Orientation.signs box12268_9_gram37_run0 0 0 6 11 (-103427988558199) false = box12268_9_gram37_left := by decide +kernel

private def box12268_9_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_9_gram37_run0 0 0 6 11 (-103427988558199) true).map Grid.toRows)
private def box12268_9_gram37_right : Option (Grid 12) := box12268_9_gram37_rightRows.map Grid.ofRows
private theorem box12268_9_gram37_right_eq : splitChild? row12268Orientation.signs box12268_9_gram37_run0 0 0 6 11 (-103427988558199) true = box12268_9_gram37_right := by decide +kernel

private def box12268_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_9_gram37_left.bind (run row12268Orientation.signs 32 0x917491b2b1a2a142a132a2412130321074a942a9a3b7b197a19797a674a6a2964296a986b386b286928642863286826591a4a132213064b965b832a8a9b7a3b763b7a8b6a7b697b692b682b6b986b386))).map Grid.toRows)
private def box12268_9_gram38_run0 : Option (Grid 12) := box12268_9_gram38_run0Rows.map Grid.ofRows
private theorem box12268_9_gram38_run0_eq : (box12268_9_gram37_left.bind (run row12268Orientation.signs 32 0x917491b2b1a2a142a132a2412130321074a942a9a3b7b197a19797a674a6a2964296a986b386b286928642863286826591a4a132213064b965b832a8a9b7a3b763b7a8b6a7b697b692b682b6b986b386)) = box12268_9_gram38_run0 := by decide +kernel

private def box12268_9_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_9_gram38_run0.bind (run row12268Orientation.signs 8 0x917491b2b1a2a142a132a24121303210))).map Grid.toRows)
private def box12268_9_gram38_run32 : Option (Grid 12) := box12268_9_gram38_run32Rows.map Grid.ofRows
private theorem box12268_9_gram38_run32_eq : (box12268_9_gram38_run0.bind (run row12268Orientation.signs 8 0x917491b2b1a2a142a132a24121303210)) = box12268_9_gram38_run32 := by decide +kernel

private theorem box12268_9_gram38_run : box12268_9_gram37_left.bind (run row12268Orientation.signs 40 0x917491b2b1a2a142a132a2412130321074a942a9a3b7b197a19797a674a6a2964296a986b386b286928642863286826591a4a132213064b965b832a8a9b7a3b763b7a8b6a7b697b692b682b6b986b386) = box12268_9_gram38_run32 :=
  run_from_eq row12268Orientation.signs 32 8 0x917491b2b1a2a142a132a2412130321074a942a9a3b7b197a19797a674a6a2964296a986b386b286928642863286826591a4a132213064b965b832a8a9b7a3b763b7a8b6a7b697b692b682b6b986b386 box12268_9_gram38_run0_eq (box12268_9_gram38_run32_eq)

def box12268_9_gram38 : Tree 12 := .close 40 0x917491b2b1a2a142a132a2412130321074a942a9a3b7b197a19797a674a6a2964296a986b386b286928642863286826591a4a132213064b965b832a8a9b7a3b763b7a8b6a7b697b692b682b6b986b386
private theorem box12268_9_gram38_checked : box12268_9_gram38.checkToFrom row12268Orientation.signs (fun _ => false) box12268_9_gram37_left = true :=
  Tree.checkToFrom_close_eq box12268_9_gram38_run (by decide +kernel)

private def box12268_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_9_gram37_right.bind (run row12268Orientation.signs 23 0xa19491b2b1a2a132213032a8a3b7b197a9b697a6a386b286a2869286826565b8a9b763b7a8b6a7b697b6b986b386))).map Grid.toRows)
private def box12268_9_gram39_run0 : Option (Grid 12) := box12268_9_gram39_run0Rows.map Grid.ofRows
private theorem box12268_9_gram39_run0_eq : (box12268_9_gram37_right.bind (run row12268Orientation.signs 23 0xa19491b2b1a2a132213032a8a3b7b197a9b697a6a386b286a2869286826565b8a9b763b7a8b6a7b697b6b986b386)) = box12268_9_gram39_run0 := by decide +kernel

private theorem box12268_9_gram39_run : box12268_9_gram37_right.bind (run row12268Orientation.signs 23 0xa19491b2b1a2a132213032a8a3b7b197a9b697a6a386b286a2869286826565b8a9b763b7a8b6a7b697b6b986b386) = box12268_9_gram39_run0 :=
  box12268_9_gram39_run0_eq

def box12268_9_gram39 : Tree 12 := .close 23 0xa19491b2b1a2a132213032a8a3b7b197a9b697a6a386b286a2869286826565b8a9b763b7a8b6a7b697b6b986b386
private theorem box12268_9_gram39_checked : box12268_9_gram39.checkToFrom row12268Orientation.signs (fun _ => false) box12268_9_gram37_right = true :=
  Tree.checkToFrom_close_eq box12268_9_gram39_run (by decide +kernel)

def box12268_9_gram37 : Tree 12 := .split 10 0x32102130a2863286826565b863b7a8b6b386a386 6 11 (-103427988558199) box12268_9_gram38 box12268_9_gram39
private theorem box12268_9_gram37_checked : box12268_9_gram37.checkToFrom row12268Orientation.signs (fun _ => false) box12268_9_gram36_left = true :=
  Tree.checkToFrom_split_eq box12268_9_gram37_run box12268_9_gram37_left_eq box12268_9_gram37_right_eq box12268_9_gram38_checked box12268_9_gram39_checked

private def box12268_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_9_gram36_right.bind (run row12268Orientation.signs 10 0x32102130a986a28632865086826565b8a8b6a386))).map Grid.toRows)
private def box12268_9_gram40_run0 : Option (Grid 12) := box12268_9_gram40_run0Rows.map Grid.ofRows
private theorem box12268_9_gram40_run0_eq : (box12268_9_gram36_right.bind (run row12268Orientation.signs 10 0x32102130a986a28632865086826565b8a8b6a386)) = box12268_9_gram40_run0 := by decide +kernel

private theorem box12268_9_gram40_run : box12268_9_gram36_right.bind (run row12268Orientation.signs 10 0x32102130a986a28632865086826565b8a8b6a386) = box12268_9_gram40_run0 :=
  box12268_9_gram40_run0_eq

private def box12268_9_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_9_gram40_run0 0 0 6 11 (-103427988558199) false).map Grid.toRows)
private def box12268_9_gram40_left : Option (Grid 12) := box12268_9_gram40_leftRows.map Grid.ofRows
private theorem box12268_9_gram40_left_eq : splitChild? row12268Orientation.signs box12268_9_gram40_run0 0 0 6 11 (-103427988558199) false = box12268_9_gram40_left := by decide +kernel

private def box12268_9_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_9_gram40_run0 0 0 6 11 (-103427988558199) true).map Grid.toRows)
private def box12268_9_gram40_right : Option (Grid 12) := box12268_9_gram40_rightRows.map Grid.ofRows
private theorem box12268_9_gram40_right_eq : splitChild? row12268Orientation.signs box12268_9_gram40_run0 0 0 6 11 (-103427988558199) true = box12268_9_gram40_right := by decide +kernel

private def box12268_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_9_gram40_left.bind (run row12268Orientation.signs 30 0x21b9b198b19791a481a2a13221303210a3b7a9b6a986b386b286a286928632868265b1a2a132213065b832a8a3b763b7b387a8b6a7b687b6b986b386))).map Grid.toRows)
private def box12268_9_gram41_run0 : Option (Grid 12) := box12268_9_gram41_run0Rows.map Grid.ofRows
private theorem box12268_9_gram41_run0_eq : (box12268_9_gram40_left.bind (run row12268Orientation.signs 30 0x21b9b198b19791a481a2a13221303210a3b7a9b6a986b386b286a286928632868265b1a2a132213065b832a8a3b763b7b387a8b6a7b687b6b986b386)) = box12268_9_gram41_run0 := by decide +kernel

private theorem box12268_9_gram41_run : box12268_9_gram40_left.bind (run row12268Orientation.signs 30 0x21b9b198b19791a481a2a13221303210a3b7a9b6a986b386b286a286928632868265b1a2a132213065b832a8a3b763b7b387a8b6a7b687b6b986b386) = box12268_9_gram41_run0 :=
  box12268_9_gram41_run0_eq

def box12268_9_gram41 : Tree 12 := .close 30 0x21b9b198b19791a481a2a13221303210a3b7a9b6a986b386b286a286928632868265b1a2a132213065b832a8a3b763b7b387a8b6a7b687b6b986b386
private theorem box12268_9_gram41_checked : box12268_9_gram41.checkToFrom row12268Orientation.signs (fun _ => false) box12268_9_gram40_left = true :=
  Tree.checkToFrom_close_eq box12268_9_gram41_run (by decide +kernel)

private def box12268_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_9_gram40_right.bind (run row12268Orientation.signs 32 0x9174718391b2b1a281a2a142a13242a02130321074a932a8b197a9b697a687a674a64296a386b286a2869286a086a0768265b1a491a460826052a132213074b964b965b832a8a9b7a3b763b7a8b6a7b697b6b986b386))).map Grid.toRows)
private def box12268_9_gram42_run0 : Option (Grid 12) := box12268_9_gram42_run0Rows.map Grid.ofRows
private theorem box12268_9_gram42_run0_eq : (box12268_9_gram40_right.bind (run row12268Orientation.signs 32 0x9174718391b2b1a281a2a142a13242a02130321074a932a8b197a9b697a687a674a64296a386b286a2869286a086a0768265b1a491a460826052a132213074b964b965b832a8a9b7a3b763b7a8b6a7b697b6b986b386)) = box12268_9_gram42_run0 := by decide +kernel

private def box12268_9_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_9_gram42_run0.bind (run row12268Orientation.signs 11 0x9174718391b2b1a281a2a142a13242a02130321074a9))).map Grid.toRows)
private def box12268_9_gram42_run32 : Option (Grid 12) := box12268_9_gram42_run32Rows.map Grid.ofRows
private theorem box12268_9_gram42_run32_eq : (box12268_9_gram42_run0.bind (run row12268Orientation.signs 11 0x9174718391b2b1a281a2a142a13242a02130321074a9)) = box12268_9_gram42_run32 := by decide +kernel

private theorem box12268_9_gram42_run : box12268_9_gram40_right.bind (run row12268Orientation.signs 43 0x9174718391b2b1a281a2a142a13242a02130321074a932a8b197a9b697a687a674a64296a386b286a2869286a086a0768265b1a491a460826052a132213074b964b965b832a8a9b7a3b763b7a8b6a7b697b6b986b386) = box12268_9_gram42_run32 :=
  run_from_eq row12268Orientation.signs 32 11 0x9174718391b2b1a281a2a142a13242a02130321074a932a8b197a9b697a687a674a64296a386b286a2869286a086a0768265b1a491a460826052a132213074b964b965b832a8a9b7a3b763b7a8b6a7b697b6b986b386 box12268_9_gram42_run0_eq (box12268_9_gram42_run32_eq)

def box12268_9_gram42 : Tree 12 := .close 43 0x9174718391b2b1a281a2a142a13242a02130321074a932a8b197a9b697a687a674a64296a386b286a2869286a086a0768265b1a491a460826052a132213074b964b965b832a8a9b7a3b763b7a8b6a7b697b6b986b386
private theorem box12268_9_gram42_checked : box12268_9_gram42.checkToFrom row12268Orientation.signs (fun _ => false) box12268_9_gram40_right = true :=
  Tree.checkToFrom_close_eq box12268_9_gram42_run (by decide +kernel)

def box12268_9_gram40 : Tree 12 := .split 10 0x32102130a986a28632865086826565b8a8b6a386 6 11 (-103427988558199) box12268_9_gram41 box12268_9_gram42
private theorem box12268_9_gram40_checked : box12268_9_gram40.checkToFrom row12268Orientation.signs (fun _ => false) box12268_9_gram36_right = true :=
  Tree.checkToFrom_split_eq box12268_9_gram40_run box12268_9_gram40_left_eq box12268_9_gram40_right_eq box12268_9_gram41_checked box12268_9_gram42_checked

def box12268_9_gram36 : Tree 12 := .split 2 0x63b7b386 6 8 (-34761775675669) box12268_9_gram37 box12268_9_gram40
private theorem box12268_9_gram36_checked : box12268_9_gram36.checkToFrom row12268Orientation.signs (fun _ => false) box12268_9_gram35_left = true :=
  Tree.checkToFrom_split_eq box12268_9_gram36_run box12268_9_gram36_left_eq box12268_9_gram36_right_eq box12268_9_gram37_checked box12268_9_gram40_checked

private def box12268_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_9_gram35_right.bind (run row12268Orientation.signs 5 0x65b8a9b7a3b7a7b672b6))).map Grid.toRows)
private def box12268_9_gram43_run0 : Option (Grid 12) := box12268_9_gram43_run0Rows.map Grid.ofRows
private theorem box12268_9_gram43_run0_eq : (box12268_9_gram35_right.bind (run row12268Orientation.signs 5 0x65b8a9b7a3b7a7b672b6)) = box12268_9_gram43_run0 := by decide +kernel

private theorem box12268_9_gram43_run : box12268_9_gram35_right.bind (run row12268Orientation.signs 5 0x65b8a9b7a3b7a7b672b6) = box12268_9_gram43_run0 :=
  box12268_9_gram43_run0_eq

private def box12268_9_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_9_gram43_run0 0 0 6 8 (-34761775675669) false).map Grid.toRows)
private def box12268_9_gram43_left : Option (Grid 12) := box12268_9_gram43_leftRows.map Grid.ofRows
private theorem box12268_9_gram43_left_eq : splitChild? row12268Orientation.signs box12268_9_gram43_run0 0 0 6 8 (-34761775675669) false = box12268_9_gram43_left := by decide +kernel

private def box12268_9_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_9_gram43_run0 0 0 6 8 (-34761775675669) true).map Grid.toRows)
private def box12268_9_gram43_right : Option (Grid 12) := box12268_9_gram43_rightRows.map Grid.ofRows
private theorem box12268_9_gram43_right_eq : splitChild? row12268Orientation.signs box12268_9_gram43_run0 0 0 6 8 (-34761775675669) true = box12268_9_gram43_right := by decide +kernel

private def box12268_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_9_gram43_left.bind (run row12268Orientation.signs 32 0xa2102196a17691a461a4a194718391a281a2615292712130a120321032a851975186a08691a4a194619491a281a26052a3212130a1206120321032a8508691a4a19491a2a321a19491a2a14242a02130a1203210a08691b260522130b1203210b197b0865086605221305120321032a8b0a6a0865086a076a3756082213032a872964296a586b286a2869286a375826565b8a8b687b687a6a986a586))).map Grid.toRows)
private def box12268_9_gram44_run0 : Option (Grid 12) := box12268_9_gram44_run0Rows.map Grid.ofRows
private theorem box12268_9_gram44_run0_eq : (box12268_9_gram43_left.bind (run row12268Orientation.signs 32 0xa2102196a17691a461a4a194718391a281a2615292712130a120321032a851975186a08691a4a194619491a281a26052a3212130a1206120321032a8508691a4a19491a2a321a19491a2a14242a02130a1203210a08691b260522130b1203210b197b0865086605221305120321032a8b0a6a0865086a076a3756082213032a872964296a586b286a2869286a375826565b8a8b687b687a6a986a586)) = box12268_9_gram44_run0 := by decide +kernel

private def box12268_9_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_9_gram44_run0.bind (run row12268Orientation.signs 32 0xa2102196a17691a461a4a194718391a281a2615292712130a120321032a851975186a08691a4a194619491a281a26052a3212130a1206120321032a8508691a4a19491a2a321a19491a2a14242a02130a1203210a08691b260522130))).map Grid.toRows)
private def box12268_9_gram44_run32 : Option (Grid 12) := box12268_9_gram44_run32Rows.map Grid.ofRows
private theorem box12268_9_gram44_run32_eq : (box12268_9_gram44_run0.bind (run row12268Orientation.signs 32 0xa2102196a17691a461a4a194718391a281a2615292712130a120321032a851975186a08691a4a194619491a281a26052a3212130a1206120321032a8508691a4a19491a2a321a19491a2a14242a02130a1203210a08691b260522130)) = box12268_9_gram44_run32 := by decide +kernel

private def box12268_9_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_9_gram44_run32.bind (run row12268Orientation.signs 14 0xa2102196a17691a461a4a194718391a281a2615292712130a1203210))).map Grid.toRows)
private def box12268_9_gram44_run64 : Option (Grid 12) := box12268_9_gram44_run64Rows.map Grid.ofRows
private theorem box12268_9_gram44_run64_eq : (box12268_9_gram44_run32.bind (run row12268Orientation.signs 14 0xa2102196a17691a461a4a194718391a281a2615292712130a1203210)) = box12268_9_gram44_run64 := by decide +kernel

private theorem box12268_9_gram44_run : box12268_9_gram43_left.bind (run row12268Orientation.signs 78 0xa2102196a17691a461a4a194718391a281a2615292712130a120321032a851975186a08691a4a194619491a281a26052a3212130a1206120321032a8508691a4a19491a2a321a19491a2a14242a02130a1203210a08691b260522130b1203210b197b0865086605221305120321032a8b0a6a0865086a076a3756082213032a872964296a586b286a2869286a375826565b8a8b687b687a6a986a586) = box12268_9_gram44_run64 :=
  run_from_eq row12268Orientation.signs 32 46 0xa2102196a17691a461a4a194718391a281a2615292712130a120321032a851975186a08691a4a194619491a281a26052a3212130a1206120321032a8508691a4a19491a2a321a19491a2a14242a02130a1203210a08691b260522130b1203210b197b0865086605221305120321032a8b0a6a0865086a076a3756082213032a872964296a586b286a2869286a375826565b8a8b687b687a6a986a586 box12268_9_gram44_run0_eq (run_from_eq row12268Orientation.signs 32 14 0xa2102196a17691a461a4a194718391a281a2615292712130a120321032a851975186a08691a4a194619491a281a26052a3212130a1206120321032a8508691a4a19491a2a321a19491a2a14242a02130a1203210a08691b260522130 box12268_9_gram44_run32_eq (box12268_9_gram44_run64_eq))

def box12268_9_gram44 : Tree 12 := .close 78 0xa2102196a17691a461a4a194718391a281a2615292712130a120321032a851975186a08691a4a194619491a281a26052a3212130a1206120321032a8508691a4a19491a2a321a19491a2a14242a02130a1203210a08691b260522130b1203210b197b0865086605221305120321032a8b0a6a0865086a076a3756082213032a872964296a586b286a2869286a375826565b8a8b687b687a6a986a586
private theorem box12268_9_gram44_checked : box12268_9_gram44.checkToFrom row12268Orientation.signs (fun _ => false) box12268_9_gram43_left = true :=
  Tree.checkToFrom_close_eq box12268_9_gram44_run (by decide +kernel)

private def box12268_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_9_gram43_right.bind (run row12268Orientation.signs 32 0x8653536263526532632032102196619491b261525197b1965186b17691a4619491b261522130a1203210b1975197518691a4619491b281a22130a12061203210b197b1a491a42130a1205120321032a8a0865086a076a3756082213032a8a586b286a2869286a375826564b965b8a9b7a8b697b6b986a586))).map Grid.toRows)
private def box12268_9_gram45_run0 : Option (Grid 12) := box12268_9_gram45_run0Rows.map Grid.ofRows
private theorem box12268_9_gram45_run0_eq : (box12268_9_gram43_right.bind (run row12268Orientation.signs 32 0x8653536263526532632032102196619491b261525197b1965186b17691a4619491b261522130a1203210b1975197518691a4619491b281a22130a12061203210b197b1a491a42130a1205120321032a8a0865086a076a3756082213032a8a586b286a2869286a375826564b965b8a9b7a8b697b6b986a586)) = box12268_9_gram45_run0 := by decide +kernel

private def box12268_9_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_9_gram45_run0.bind (run row12268Orientation.signs 28 0x8653536263526532632032102196619491b261525197b1965186b17691a4619491b261522130a1203210b1975197518691a4619491b281a2))).map Grid.toRows)
private def box12268_9_gram45_run32 : Option (Grid 12) := box12268_9_gram45_run32Rows.map Grid.ofRows
private theorem box12268_9_gram45_run32_eq : (box12268_9_gram45_run0.bind (run row12268Orientation.signs 28 0x8653536263526532632032102196619491b261525197b1965186b17691a4619491b261522130a1203210b1975197518691a4619491b281a2)) = box12268_9_gram45_run32 := by decide +kernel

private theorem box12268_9_gram45_run : box12268_9_gram43_right.bind (run row12268Orientation.signs 60 0x8653536263526532632032102196619491b261525197b1965186b17691a4619491b261522130a1203210b1975197518691a4619491b281a22130a12061203210b197b1a491a42130a1205120321032a8a0865086a076a3756082213032a8a586b286a2869286a375826564b965b8a9b7a8b697b6b986a586) = box12268_9_gram45_run32 :=
  run_from_eq row12268Orientation.signs 32 28 0x8653536263526532632032102196619491b261525197b1965186b17691a4619491b261522130a1203210b1975197518691a4619491b281a22130a12061203210b197b1a491a42130a1205120321032a8a0865086a076a3756082213032a8a586b286a2869286a375826564b965b8a9b7a8b697b6b986a586 box12268_9_gram45_run0_eq (box12268_9_gram45_run32_eq)

def box12268_9_gram45 : Tree 12 := .close 60 0x8653536263526532632032102196619491b261525197b1965186b17691a4619491b261522130a1203210b1975197518691a4619491b281a22130a12061203210b197b1a491a42130a1205120321032a8a0865086a076a3756082213032a8a586b286a2869286a375826564b965b8a9b7a8b697b6b986a586
private theorem box12268_9_gram45_checked : box12268_9_gram45.checkToFrom row12268Orientation.signs (fun _ => false) box12268_9_gram43_right = true :=
  Tree.checkToFrom_close_eq box12268_9_gram45_run (by decide +kernel)

def box12268_9_gram43 : Tree 12 := .split 5 0x65b8a9b7a3b7a7b672b6 6 8 (-34761775675669) box12268_9_gram44 box12268_9_gram45
private theorem box12268_9_gram43_checked : box12268_9_gram43.checkToFrom row12268Orientation.signs (fun _ => false) box12268_9_gram35_right = true :=
  Tree.checkToFrom_split_eq box12268_9_gram43_run box12268_9_gram43_left_eq box12268_9_gram43_right_eq box12268_9_gram44_checked box12268_9_gram45_checked

def box12268_9_gram35 : Tree 12 := .split 0 0x0 6 11 (-91983619744444) box12268_9_gram36 box12268_9_gram43
private theorem box12268_9_gram35_checked : box12268_9_gram35.checkToFrom row12268Orientation.signs (fun _ => false) box12268_9_gram27_right = true :=
  Tree.checkToFrom_split_eq box12268_9_gram35_run box12268_9_gram35_left_eq box12268_9_gram35_right_eq box12268_9_gram36_checked box12268_9_gram43_checked

def box12268_9_gram27 : Tree 12 := .split 1 0x64b9 6 8 (-46206144489424) box12268_9_gram28 box12268_9_gram35
private theorem box12268_9_gram27_checked : box12268_9_gram27.checkToFrom row12268Orientation.signs (fun _ => false) box12268_9_gram26_left = true :=
  Tree.checkToFrom_split_eq box12268_9_gram27_run box12268_9_gram27_left_eq box12268_9_gram27_right_eq box12268_9_gram28_checked box12268_9_gram35_checked

private def box12268_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_9_gram26_right.bind (run row12268Orientation.signs 11 0xa7b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6))).map Grid.toRows)
private def box12268_9_gram46_run0 : Option (Grid 12) := box12268_9_gram46_run0Rows.map Grid.ofRows
private theorem box12268_9_gram46_run0_eq : (box12268_9_gram26_right.bind (run row12268Orientation.signs 11 0xa7b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6)) = box12268_9_gram46_run0 := by decide +kernel

private theorem box12268_9_gram46_run : box12268_9_gram26_right.bind (run row12268Orientation.signs 11 0xa7b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6) = box12268_9_gram46_run0 :=
  box12268_9_gram46_run0_eq

def box12268_9_gram46 : Tree 12 := .close 11 0xa7b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6
private theorem box12268_9_gram46_checked : box12268_9_gram46.checkToFrom row12268Orientation.signs (fun _ => false) box12268_9_gram26_right = true :=
  Tree.checkToFrom_close_eq box12268_9_gram46_run (by decide +kernel)

def box12268_9_gram26 : Tree 12 := .split 0 0x0 6 11 (-69094882116934) box12268_9_gram27 box12268_9_gram46
private theorem box12268_9_gram26_checked : box12268_9_gram26.checkToFrom row12268Orientation.signs (fun _ => false) box12268_9_gram14_right = true :=
  Tree.checkToFrom_split_eq box12268_9_gram26_run box12268_9_gram26_left_eq box12268_9_gram26_right_eq box12268_9_gram27_checked box12268_9_gram46_checked

def box12268_9_gram14 : Tree 12 := .split 0 0x0 6 8 (-69094882116934) box12268_9_gram15 box12268_9_gram26
theorem box12268_9_gram14_checked : box12268_9_gram14.checkToFrom row12268Orientation.signs (fun _ => false) box12268_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box12268_9_gram14_run box12268_9_gram14_left_eq box12268_9_gram14_right_eq box12268_9_gram15_checked box12268_9_gram26_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
