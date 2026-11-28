module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box14.Bounds

/-! # Gram checks for row 12268 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12268_14_gram13_run : box12268_14_gram12_left.bind (run row12268Orientation.signs 0 0x0) = box12268_14_gram12_left :=
  run_from_zero row12268Orientation.signs 0 box12268_14_gram12_left

private def box12268_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_14_gram12_left 0 0 6 11 (-71794378605327) false).map Grid.toRows)
private def box12268_14_gram13_left : Option (Grid 12) := box12268_14_gram13_leftRows.map Grid.ofRows
private theorem box12268_14_gram13_left_eq : splitChild? row12268Orientation.signs box12268_14_gram12_left 0 0 6 11 (-71794378605327) false = box12268_14_gram13_left := by decide +kernel

private def box12268_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_14_gram12_left 0 0 6 11 (-71794378605327) true).map Grid.toRows)
private def box12268_14_gram13_right : Option (Grid 12) := box12268_14_gram13_rightRows.map Grid.ofRows
private theorem box12268_14_gram13_right_eq : splitChild? row12268Orientation.signs box12268_14_gram12_left 0 0 6 11 (-71794378605327) true = box12268_14_gram13_right := by decide +kernel

private def box12268_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram13_left.bind (run row12268Orientation.signs 9 0x82b5b28582b5b28582b5b28592b682b6b386))).map Grid.toRows)
private def box12268_14_gram14_run0 : Option (Grid 12) := box12268_14_gram14_run0Rows.map Grid.ofRows
private theorem box12268_14_gram14_run0_eq : (box12268_14_gram13_left.bind (run row12268Orientation.signs 9 0x82b5b28582b5b28582b5b28592b682b6b386)) = box12268_14_gram14_run0 := by decide +kernel

private theorem box12268_14_gram14_run : box12268_14_gram13_left.bind (run row12268Orientation.signs 9 0x82b5b28582b5b28582b5b28592b682b6b386) = box12268_14_gram14_run0 :=
  box12268_14_gram14_run0_eq

private def box12268_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_14_gram14_run0 0 0 6 8 (-93654743833776) false).map Grid.toRows)
private def box12268_14_gram14_left : Option (Grid 12) := box12268_14_gram14_leftRows.map Grid.ofRows
private theorem box12268_14_gram14_left_eq : splitChild? row12268Orientation.signs box12268_14_gram14_run0 0 0 6 8 (-93654743833776) false = box12268_14_gram14_left := by decide +kernel

private def box12268_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_14_gram14_run0 0 0 6 8 (-93654743833776) true).map Grid.toRows)
private def box12268_14_gram14_right : Option (Grid 12) := box12268_14_gram14_rightRows.map Grid.ofRows
private theorem box12268_14_gram14_right_eq : splitChild? row12268Orientation.signs box12268_14_gram14_run0 0 0 6 8 (-93654743833776) true = box12268_14_gram14_right := by decide +kernel

private def box12268_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram14_left.bind (run row12268Orientation.signs 22 0xa231a32121303210a3b7a7b6a194a9b291b2b682213032b8928682b5b285b183b173817382b687a6a986b386))).map Grid.toRows)
private def box12268_14_gram15_run0 : Option (Grid 12) := box12268_14_gram15_run0Rows.map Grid.ofRows
private theorem box12268_14_gram15_run0_eq : (box12268_14_gram14_left.bind (run row12268Orientation.signs 22 0xa231a32121303210a3b7a7b6a194a9b291b2b682213032b8928682b5b285b183b173817382b687a6a986b386)) = box12268_14_gram15_run0 := by decide +kernel

private theorem box12268_14_gram15_run : box12268_14_gram14_left.bind (run row12268Orientation.signs 22 0xa231a32121303210a3b7a7b6a194a9b291b2b682213032b8928682b5b285b183b173817382b687a6a986b386) = box12268_14_gram15_run0 :=
  box12268_14_gram15_run0_eq

def box12268_14_gram15 : Tree 12 := .close 22 0xa231a32121303210a3b7a7b6a194a9b291b2b682213032b8928682b5b285b183b173817382b687a6a986b386
private theorem box12268_14_gram15_checked : box12268_14_gram15.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box12268_14_gram15_run (by decide +kernel)

private theorem box12268_14_gram16_run : box12268_14_gram14_right.bind (run row12268Orientation.signs 0 0x0) = box12268_14_gram14_right :=
  run_from_zero row12268Orientation.signs 0 box12268_14_gram14_right

private def box12268_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_14_gram14_right 0 0 6 11 (-93302386778635) false).map Grid.toRows)
private def box12268_14_gram16_left : Option (Grid 12) := box12268_14_gram16_leftRows.map Grid.ofRows
private theorem box12268_14_gram16_left_eq : splitChild? row12268Orientation.signs box12268_14_gram14_right 0 0 6 11 (-93302386778635) false = box12268_14_gram16_left := by decide +kernel

private def box12268_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_14_gram14_right 0 0 6 11 (-93302386778635) true).map Grid.toRows)
private def box12268_14_gram16_right : Option (Grid 12) := box12268_14_gram16_rightRows.map Grid.ofRows
private theorem box12268_14_gram16_right_eq : splitChild? row12268Orientation.signs box12268_14_gram14_right 0 0 6 11 (-93302386778635) true = box12268_14_gram16_right := by decide +kernel

private def box12268_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram16_left.bind (run row12268Orientation.signs 32 0x21ba21a7b19797a671a6a986a276b28591a461a4a194a9b2a8b291b2b982a1326132213032b8a2b672b67296928682b5b285b1838173617364b9a3b763b7a7b687b692b682b6b386))).map Grid.toRows)
private def box12268_14_gram17_run0 : Option (Grid 12) := box12268_14_gram17_run0Rows.map Grid.ofRows
private theorem box12268_14_gram17_run0_eq : (box12268_14_gram16_left.bind (run row12268Orientation.signs 32 0x21ba21a7b19797a671a6a986a276b28591a461a4a194a9b2a8b291b2b982a1326132213032b8a2b672b67296928682b5b285b1838173617364b9a3b763b7a7b687b692b682b6b386)) = box12268_14_gram17_run0 := by decide +kernel

private def box12268_14_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram17_run0.bind (run row12268Orientation.signs 4 0x21ba21a7b19797a6))).map Grid.toRows)
private def box12268_14_gram17_run32 : Option (Grid 12) := box12268_14_gram17_run32Rows.map Grid.ofRows
private theorem box12268_14_gram17_run32_eq : (box12268_14_gram17_run0.bind (run row12268Orientation.signs 4 0x21ba21a7b19797a6)) = box12268_14_gram17_run32 := by decide +kernel

private theorem box12268_14_gram17_run : box12268_14_gram16_left.bind (run row12268Orientation.signs 36 0x21ba21a7b19797a671a6a986a276b28591a461a4a194a9b2a8b291b2b982a1326132213032b8a2b672b67296928682b5b285b1838173617364b9a3b763b7a7b687b692b682b6b386) = box12268_14_gram17_run32 :=
  run_from_eq row12268Orientation.signs 32 4 0x21ba21a7b19797a671a6a986a276b28591a461a4a194a9b2a8b291b2b982a1326132213032b8a2b672b67296928682b5b285b1838173617364b9a3b763b7a7b687b692b682b6b386 box12268_14_gram17_run0_eq (box12268_14_gram17_run32_eq)

def box12268_14_gram17 : Tree 12 := .close 36 0x21ba21a7b19797a671a6a986a276b28591a461a4a194a9b2a8b291b2b982a1326132213032b8a2b672b67296928682b5b285b1838173617364b9a3b763b7a7b687b692b682b6b386
private theorem box12268_14_gram17_checked : box12268_14_gram17.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram16_left = true :=
  Tree.checkToFrom_close_eq box12268_14_gram17_run (by decide +kernel)

private def box12268_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram16_right.bind (run row12268Orientation.signs 2 0xa3b7a7b6))).map Grid.toRows)
private def box12268_14_gram18_run0 : Option (Grid 12) := box12268_14_gram18_run0Rows.map Grid.ofRows
private theorem box12268_14_gram18_run0_eq : (box12268_14_gram16_right.bind (run row12268Orientation.signs 2 0xa3b7a7b6)) = box12268_14_gram18_run0 := by decide +kernel

private theorem box12268_14_gram18_run : box12268_14_gram16_right.bind (run row12268Orientation.signs 2 0xa3b7a7b6) = box12268_14_gram18_run0 :=
  box12268_14_gram18_run0_eq

private def box12268_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_14_gram18_run0 0 0 6 8 (-82842013571265) false).map Grid.toRows)
private def box12268_14_gram18_left : Option (Grid 12) := box12268_14_gram18_leftRows.map Grid.ofRows
private theorem box12268_14_gram18_left_eq : splitChild? row12268Orientation.signs box12268_14_gram18_run0 0 0 6 8 (-82842013571265) false = box12268_14_gram18_left := by decide +kernel

private def box12268_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_14_gram18_run0 0 0 6 8 (-82842013571265) true).map Grid.toRows)
private def box12268_14_gram18_right : Option (Grid 12) := box12268_14_gram18_rightRows.map Grid.ofRows
private theorem box12268_14_gram18_right_eq : splitChild? row12268Orientation.signs box12268_14_gram18_run0 0 0 6 8 (-82842013571265) true = box12268_14_gram18_right := by decide +kernel

private def box12268_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram18_left.bind (run row12268Orientation.signs 28 0x21a332a1a2312130321032b8a27682b5b285a19491b2213032b8a9b672b67296a986928682b5b285b1838173a9b797b687b682b6b986b386))).map Grid.toRows)
private def box12268_14_gram19_run0 : Option (Grid 12) := box12268_14_gram19_run0Rows.map Grid.ofRows
private theorem box12268_14_gram19_run0_eq : (box12268_14_gram18_left.bind (run row12268Orientation.signs 28 0x21a332a1a2312130321032b8a27682b5b285a19491b2213032b8a9b672b67296a986928682b5b285b1838173a9b797b687b682b6b986b386)) = box12268_14_gram19_run0 := by decide +kernel

private theorem box12268_14_gram19_run : box12268_14_gram18_left.bind (run row12268Orientation.signs 28 0x21a332a1a2312130321032b8a27682b5b285a19491b2213032b8a9b672b67296a986928682b5b285b1838173a9b797b687b682b6b986b386) = box12268_14_gram19_run0 :=
  box12268_14_gram19_run0_eq

def box12268_14_gram19 : Tree 12 := .close 28 0x21a332a1a2312130321032b8a27682b5b285a19491b2213032b8a9b672b67296a986928682b5b285b1838173a9b797b687b682b6b986b386
private theorem box12268_14_gram19_checked : box12268_14_gram19.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram18_left = true :=
  Tree.checkToFrom_close_eq box12268_14_gram19_run (by decide +kernel)

private def box12268_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram18_right.bind (run row12268Orientation.signs 2 0xa9b7b986))).map Grid.toRows)
private def box12268_14_gram20_run0 : Option (Grid 12) := box12268_14_gram20_run0Rows.map Grid.ofRows
private theorem box12268_14_gram20_run0_eq : (box12268_14_gram18_right.bind (run row12268Orientation.signs 2 0xa9b7b986)) = box12268_14_gram20_run0 := by decide +kernel

private theorem box12268_14_gram20_run : box12268_14_gram18_right.bind (run row12268Orientation.signs 2 0xa9b7b986) = box12268_14_gram20_run0 :=
  box12268_14_gram20_run0_eq

private def box12268_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_14_gram20_run0 0 0 6 11 (-82548382691981) false).map Grid.toRows)
private def box12268_14_gram20_left : Option (Grid 12) := box12268_14_gram20_leftRows.map Grid.ofRows
private theorem box12268_14_gram20_left_eq : splitChild? row12268Orientation.signs box12268_14_gram20_run0 0 0 6 11 (-82548382691981) false = box12268_14_gram20_left := by decide +kernel

private def box12268_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_14_gram20_run0 0 0 6 11 (-82548382691981) true).map Grid.toRows)
private def box12268_14_gram20_right : Option (Grid 12) := box12268_14_gram20_rightRows.map Grid.ofRows
private theorem box12268_14_gram20_right_eq : splitChild? row12268Orientation.signs box12268_14_gram20_run0 0 0 6 11 (-82548382691981) true = box12268_14_gram20_right := by decide +kernel

private def box12268_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram20_left.bind (run row12268Orientation.signs 24 0x312032a8a3b7219772b697a6a296a986b386928682b5b285826591a4a183817365b8a3b7a9b6a8b6a7b687b692b682b6))).map Grid.toRows)
private def box12268_14_gram21_run0 : Option (Grid 12) := box12268_14_gram21_run0Rows.map Grid.ofRows
private theorem box12268_14_gram21_run0_eq : (box12268_14_gram20_left.bind (run row12268Orientation.signs 24 0x312032a8a3b7219772b697a6a296a986b386928682b5b285826591a4a183817365b8a3b7a9b6a8b6a7b687b692b682b6)) = box12268_14_gram21_run0 := by decide +kernel

private theorem box12268_14_gram21_run : box12268_14_gram20_left.bind (run row12268Orientation.signs 24 0x312032a8a3b7219772b697a6a296a986b386928682b5b285826591a4a183817365b8a3b7a9b6a8b6a7b687b692b682b6) = box12268_14_gram21_run0 :=
  box12268_14_gram21_run0_eq

def box12268_14_gram21 : Tree 12 := .close 24 0x312032a8a3b7219772b697a6a296a986b386928682b5b285826591a4a183817365b8a3b7a9b6a8b6a7b687b692b682b6
private theorem box12268_14_gram21_checked : box12268_14_gram21.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram20_left = true :=
  Tree.checkToFrom_close_eq box12268_14_gram21_run (by decide +kernel)

private def box12268_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram20_right.bind (run row12268Orientation.signs 19 0x321032a8219772b697a69286826591a4a1838173213065b832a8a3b7b387a9b6a8b6a7b687b6))).map Grid.toRows)
private def box12268_14_gram22_run0 : Option (Grid 12) := box12268_14_gram22_run0Rows.map Grid.ofRows
private theorem box12268_14_gram22_run0_eq : (box12268_14_gram20_right.bind (run row12268Orientation.signs 19 0x321032a8219772b697a69286826591a4a1838173213065b832a8a3b7b387a9b6a8b6a7b687b6)) = box12268_14_gram22_run0 := by decide +kernel

private theorem box12268_14_gram22_run : box12268_14_gram20_right.bind (run row12268Orientation.signs 19 0x321032a8219772b697a69286826591a4a1838173213065b832a8a3b7b387a9b6a8b6a7b687b6) = box12268_14_gram22_run0 :=
  box12268_14_gram22_run0_eq

def box12268_14_gram22 : Tree 12 := .close 19 0x321032a8219772b697a69286826591a4a1838173213065b832a8a3b7b387a9b6a8b6a7b687b6
private theorem box12268_14_gram22_checked : box12268_14_gram22.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram20_right = true :=
  Tree.checkToFrom_close_eq box12268_14_gram22_run (by decide +kernel)

def box12268_14_gram20 : Tree 12 := .split 2 0xa9b7b986 6 11 (-82548382691981) box12268_14_gram21 box12268_14_gram22
private theorem box12268_14_gram20_checked : box12268_14_gram20.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram18_right = true :=
  Tree.checkToFrom_split_eq box12268_14_gram20_run box12268_14_gram20_left_eq box12268_14_gram20_right_eq box12268_14_gram21_checked box12268_14_gram22_checked

def box12268_14_gram18 : Tree 12 := .split 2 0xa3b7a7b6 6 8 (-82842013571265) box12268_14_gram19 box12268_14_gram20
private theorem box12268_14_gram18_checked : box12268_14_gram18.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram16_right = true :=
  Tree.checkToFrom_split_eq box12268_14_gram18_run box12268_14_gram18_left_eq box12268_14_gram18_right_eq box12268_14_gram19_checked box12268_14_gram20_checked

def box12268_14_gram16 : Tree 12 := .split 0 0x0 6 11 (-93302386778635) box12268_14_gram17 box12268_14_gram18
private theorem box12268_14_gram16_checked : box12268_14_gram16.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram14_right = true :=
  Tree.checkToFrom_split_eq box12268_14_gram16_run box12268_14_gram16_left_eq box12268_14_gram16_right_eq box12268_14_gram17_checked box12268_14_gram18_checked

def box12268_14_gram14 : Tree 12 := .split 9 0x82b5b28582b5b28582b5b28592b682b6b386 6 8 (-93654743833776) box12268_14_gram15 box12268_14_gram16
private theorem box12268_14_gram14_checked : box12268_14_gram14.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram13_left = true :=
  Tree.checkToFrom_split_eq box12268_14_gram14_run box12268_14_gram14_left_eq box12268_14_gram14_right_eq box12268_14_gram15_checked box12268_14_gram16_checked

private def box12268_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram13_right.bind (run row12268Orientation.signs 2 0xa6b7a7b6))).map Grid.toRows)
private def box12268_14_gram23_run0 : Option (Grid 12) := box12268_14_gram23_run0Rows.map Grid.ofRows
private theorem box12268_14_gram23_run0_eq : (box12268_14_gram13_right.bind (run row12268Orientation.signs 2 0xa6b7a7b6)) = box12268_14_gram23_run0 := by decide +kernel

private theorem box12268_14_gram23_run : box12268_14_gram13_right.bind (run row12268Orientation.signs 2 0xa6b7a7b6) = box12268_14_gram23_run0 :=
  box12268_14_gram23_run0_eq

def box12268_14_gram23 : Tree 12 := .close 2 0xa6b7a7b6
private theorem box12268_14_gram23_checked : box12268_14_gram23.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram13_right = true :=
  Tree.checkToFrom_close_eq box12268_14_gram23_run (by decide +kernel)

def box12268_14_gram13 : Tree 12 := .split 0 0x0 6 11 (-71794378605327) box12268_14_gram14 box12268_14_gram23
theorem box12268_14_gram13_checked : box12268_14_gram13.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram12_left = true :=
  Tree.checkToFrom_split_eq box12268_14_gram13_run box12268_14_gram13_left_eq box12268_14_gram13_right_eq box12268_14_gram14_checked box12268_14_gram23_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
