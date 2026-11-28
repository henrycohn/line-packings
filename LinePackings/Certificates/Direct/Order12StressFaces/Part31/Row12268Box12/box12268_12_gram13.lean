module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box12.Bounds

/-! # Gram checks for row 12268 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12268_12_gram13_run : box12268_12_gram12_left.bind (run row12268Orientation.signs 0 0x0) = box12268_12_gram12_left :=
  run_from_zero row12268Orientation.signs 0 box12268_12_gram12_left

private def box12268_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_12_gram12_left 0 0 6 11 (-70861200318567) false).map Grid.toRows)
private def box12268_12_gram13_left : Option (Grid 12) := box12268_12_gram13_leftRows.map Grid.ofRows
private theorem box12268_12_gram13_left_eq : splitChild? row12268Orientation.signs box12268_12_gram12_left 0 0 6 11 (-70861200318567) false = box12268_12_gram13_left := by decide +kernel

private def box12268_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_12_gram12_left 0 0 6 11 (-70861200318567) true).map Grid.toRows)
private def box12268_12_gram13_right : Option (Grid 12) := box12268_12_gram13_rightRows.map Grid.ofRows
private theorem box12268_12_gram13_right_eq : splitChild? row12268Orientation.signs box12268_12_gram12_left 0 0 6 11 (-70861200318567) true = box12268_12_gram13_right := by decide +kernel

private def box12268_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram13_left.bind (run row12268Orientation.signs 3 0xa3b7a7b6b386))).map Grid.toRows)
private def box12268_12_gram14_run0 : Option (Grid 12) := box12268_12_gram14_run0Rows.map Grid.ofRows
private theorem box12268_12_gram14_run0_eq : (box12268_12_gram13_left.bind (run row12268Orientation.signs 3 0xa3b7a7b6b386)) = box12268_12_gram14_run0 := by decide +kernel

private theorem box12268_12_gram14_run : box12268_12_gram13_left.bind (run row12268Orientation.signs 3 0xa3b7a7b6b386) = box12268_12_gram14_run0 :=
  box12268_12_gram14_run0_eq

private def box12268_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_12_gram14_run0 0 0 6 8 (-92997719735622) false).map Grid.toRows)
private def box12268_12_gram14_left : Option (Grid 12) := box12268_12_gram14_leftRows.map Grid.ofRows
private theorem box12268_12_gram14_left_eq : splitChild? row12268Orientation.signs box12268_12_gram14_run0 0 0 6 8 (-92997719735622) false = box12268_12_gram14_left := by decide +kernel

private def box12268_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_12_gram14_run0 0 0 6 8 (-92997719735622) true).map Grid.toRows)
private def box12268_12_gram14_right : Option (Grid 12) := box12268_12_gram14_rightRows.map Grid.ofRows
private theorem box12268_12_gram14_right_eq : splitChild? row12268Orientation.signs box12268_12_gram14_run0 0 0 6 8 (-92997719735622) true = box12268_12_gram14_right := by decide +kernel

private def box12268_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram14_left.bind (run row12268Orientation.signs 24 0x91a4a18391b2b1a281a2a3212130321032b882b5b285a194a9b291b2213032b8928682b5b285b183817382b687a6b386))).map Grid.toRows)
private def box12268_12_gram15_run0 : Option (Grid 12) := box12268_12_gram15_run0Rows.map Grid.ofRows
private theorem box12268_12_gram15_run0_eq : (box12268_12_gram14_left.bind (run row12268Orientation.signs 24 0x91a4a18391b2b1a281a2a3212130321032b882b5b285a194a9b291b2213032b8928682b5b285b183817382b687a6b386)) = box12268_12_gram15_run0 := by decide +kernel

private theorem box12268_12_gram15_run : box12268_12_gram14_left.bind (run row12268Orientation.signs 24 0x91a4a18391b2b1a281a2a3212130321032b882b5b285a194a9b291b2213032b8928682b5b285b183817382b687a6b386) = box12268_12_gram15_run0 :=
  box12268_12_gram15_run0_eq

def box12268_12_gram15 : Tree 12 := .close 24 0x91a4a18391b2b1a281a2a3212130321032b882b5b285a194a9b291b2213032b8928682b5b285b183817382b687a6b386
private theorem box12268_12_gram15_checked : box12268_12_gram15.checkToFrom row12268Orientation.signs (fun _ => false) box12268_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box12268_12_gram15_run (by decide +kernel)

private def box12268_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram14_right.bind (run row12268Orientation.signs 6 0x82b5b296928682b5b2969286))).map Grid.toRows)
private def box12268_12_gram16_run0 : Option (Grid 12) := box12268_12_gram16_run0Rows.map Grid.ofRows
private theorem box12268_12_gram16_run0_eq : (box12268_12_gram14_right.bind (run row12268Orientation.signs 6 0x82b5b296928682b5b2969286)) = box12268_12_gram16_run0 := by decide +kernel

private theorem box12268_12_gram16_run : box12268_12_gram14_right.bind (run row12268Orientation.signs 6 0x82b5b296928682b5b2969286) = box12268_12_gram16_run0 :=
  box12268_12_gram16_run0_eq

private def box12268_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_12_gram16_run0 0 0 6 11 (-92997719735622) false).map Grid.toRows)
private def box12268_12_gram16_left : Option (Grid 12) := box12268_12_gram16_leftRows.map Grid.ofRows
private theorem box12268_12_gram16_left_eq : splitChild? row12268Orientation.signs box12268_12_gram16_run0 0 0 6 11 (-92997719735622) false = box12268_12_gram16_left := by decide +kernel

private def box12268_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_12_gram16_run0 0 0 6 11 (-92997719735622) true).map Grid.toRows)
private def box12268_12_gram16_right : Option (Grid 12) := box12268_12_gram16_rightRows.map Grid.ofRows
private theorem box12268_12_gram16_right_eq : splitChild? row12268Orientation.signs box12268_12_gram16_run0 0 0 6 11 (-92997719735622) true = box12268_12_gram16_right := by decide +kernel

private def box12268_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram16_left.bind (run row12268Orientation.signs 25 0xa231a3212130321032b882b5b285a194a9b291b2213032b8a2b6928682b5b285b183b1738173a3b7a7b687b692b682b6b386))).map Grid.toRows)
private def box12268_12_gram17_run0 : Option (Grid 12) := box12268_12_gram17_run0Rows.map Grid.ofRows
private theorem box12268_12_gram17_run0_eq : (box12268_12_gram16_left.bind (run row12268Orientation.signs 25 0xa231a3212130321032b882b5b285a194a9b291b2213032b8a2b6928682b5b285b183b1738173a3b7a7b687b692b682b6b386)) = box12268_12_gram17_run0 := by decide +kernel

private theorem box12268_12_gram17_run : box12268_12_gram16_left.bind (run row12268Orientation.signs 25 0xa231a3212130321032b882b5b285a194a9b291b2213032b8a2b6928682b5b285b183b1738173a3b7a7b687b692b682b6b386) = box12268_12_gram17_run0 :=
  box12268_12_gram17_run0_eq

def box12268_12_gram17 : Tree 12 := .close 25 0xa231a3212130321032b882b5b285a194a9b291b2213032b8a2b6928682b5b285b183b1738173a3b7a7b687b692b682b6b386
private theorem box12268_12_gram17_checked : box12268_12_gram17.checkToFrom row12268Orientation.signs (fun _ => false) box12268_12_gram16_left = true :=
  Tree.checkToFrom_close_eq box12268_12_gram17_run (by decide +kernel)

private def box12268_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram16_right.bind (run row12268Orientation.signs 5 0x82b5b285a3b7a7b682b6))).map Grid.toRows)
private def box12268_12_gram18_run0 : Option (Grid 12) := box12268_12_gram18_run0Rows.map Grid.ofRows
private theorem box12268_12_gram18_run0_eq : (box12268_12_gram16_right.bind (run row12268Orientation.signs 5 0x82b5b285a3b7a7b682b6)) = box12268_12_gram18_run0 := by decide +kernel

private theorem box12268_12_gram18_run : box12268_12_gram16_right.bind (run row12268Orientation.signs 5 0x82b5b285a3b7a7b682b6) = box12268_12_gram18_run0 :=
  box12268_12_gram18_run0_eq

private def box12268_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_12_gram18_run0 0 0 6 8 (-81929460027095) false).map Grid.toRows)
private def box12268_12_gram18_left : Option (Grid 12) := box12268_12_gram18_leftRows.map Grid.ofRows
private theorem box12268_12_gram18_left_eq : splitChild? row12268Orientation.signs box12268_12_gram18_run0 0 0 6 8 (-81929460027095) false = box12268_12_gram18_left := by decide +kernel

private def box12268_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_12_gram18_run0 0 0 6 8 (-81929460027095) true).map Grid.toRows)
private def box12268_12_gram18_right : Option (Grid 12) := box12268_12_gram18_rightRows.map Grid.ofRows
private theorem box12268_12_gram18_right_eq : splitChild? row12268Orientation.signs box12268_12_gram18_run0 0 0 6 8 (-81929460027095) true = box12268_12_gram18_right := by decide +kernel

private def box12268_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram18_left.bind (run row12268Orientation.signs 32 0xa194a18391b2b1a281a2a132a3212130321032b8219772b67296928682b5b28591a4a19491b2213032b897a6a986928682b5b285b1838173a9b7a8b687b682b6b986b386))).map Grid.toRows)
private def box12268_12_gram19_run0 : Option (Grid 12) := box12268_12_gram19_run0Rows.map Grid.ofRows
private theorem box12268_12_gram19_run0_eq : (box12268_12_gram18_left.bind (run row12268Orientation.signs 32 0xa194a18391b2b1a281a2a132a3212130321032b8219772b67296928682b5b28591a4a19491b2213032b897a6a986928682b5b285b1838173a9b7a8b687b682b6b986b386)) = box12268_12_gram19_run0 := by decide +kernel

private def box12268_12_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram19_run0.bind (run row12268Orientation.signs 2 0xa194a183))).map Grid.toRows)
private def box12268_12_gram19_run32 : Option (Grid 12) := box12268_12_gram19_run32Rows.map Grid.ofRows
private theorem box12268_12_gram19_run32_eq : (box12268_12_gram19_run0.bind (run row12268Orientation.signs 2 0xa194a183)) = box12268_12_gram19_run32 := by decide +kernel

private theorem box12268_12_gram19_run : box12268_12_gram18_left.bind (run row12268Orientation.signs 34 0xa194a18391b2b1a281a2a132a3212130321032b8219772b67296928682b5b28591a4a19491b2213032b897a6a986928682b5b285b1838173a9b7a8b687b682b6b986b386) = box12268_12_gram19_run32 :=
  run_from_eq row12268Orientation.signs 32 2 0xa194a18391b2b1a281a2a132a3212130321032b8219772b67296928682b5b28591a4a19491b2213032b897a6a986928682b5b285b1838173a9b7a8b687b682b6b986b386 box12268_12_gram19_run0_eq (box12268_12_gram19_run32_eq)

def box12268_12_gram19 : Tree 12 := .close 34 0xa194a18391b2b1a281a2a132a3212130321032b8219772b67296928682b5b28591a4a19491b2213032b897a6a986928682b5b285b1838173a9b7a8b687b682b6b986b386
private theorem box12268_12_gram19_checked : box12268_12_gram19.checkToFrom row12268Orientation.signs (fun _ => false) box12268_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box12268_12_gram19_run (by decide +kernel)

private def box12268_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram18_right.bind (run row12268Orientation.signs 2 0xa9b7b986))).map Grid.toRows)
private def box12268_12_gram20_run0 : Option (Grid 12) := box12268_12_gram20_run0Rows.map Grid.ofRows
private theorem box12268_12_gram20_run0_eq : (box12268_12_gram18_right.bind (run row12268Orientation.signs 2 0xa9b7b986)) = box12268_12_gram20_run0 := by decide +kernel

private theorem box12268_12_gram20_run : box12268_12_gram18_right.bind (run row12268Orientation.signs 2 0xa9b7b986) = box12268_12_gram20_run0 :=
  box12268_12_gram20_run0_eq

private def box12268_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_12_gram20_run0 0 0 6 11 (-81929460027095) false).map Grid.toRows)
private def box12268_12_gram20_left : Option (Grid 12) := box12268_12_gram20_leftRows.map Grid.ofRows
private theorem box12268_12_gram20_left_eq : splitChild? row12268Orientation.signs box12268_12_gram20_run0 0 0 6 11 (-81929460027095) false = box12268_12_gram20_left := by decide +kernel

private def box12268_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_12_gram20_run0 0 0 6 11 (-81929460027095) true).map Grid.toRows)
private def box12268_12_gram20_right : Option (Grid 12) := box12268_12_gram20_rightRows.map Grid.ofRows
private theorem box12268_12_gram20_right_eq : splitChild? row12268Orientation.signs box12268_12_gram20_run0 0 0 6 11 (-81929460027095) true = box12268_12_gram20_right := by decide +kernel

private def box12268_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram20_left.bind (run row12268Orientation.signs 21 0x312032a8a3b7219772b697a6a2967296a986b386928682b5b28591a4a187a9b6a8b6a7b687b692b682b6))).map Grid.toRows)
private def box12268_12_gram21_run0 : Option (Grid 12) := box12268_12_gram21_run0Rows.map Grid.ofRows
private theorem box12268_12_gram21_run0_eq : (box12268_12_gram20_left.bind (run row12268Orientation.signs 21 0x312032a8a3b7219772b697a6a2967296a986b386928682b5b28591a4a187a9b6a8b6a7b687b692b682b6)) = box12268_12_gram21_run0 := by decide +kernel

private theorem box12268_12_gram21_run : box12268_12_gram20_left.bind (run row12268Orientation.signs 21 0x312032a8a3b7219772b697a6a2967296a986b386928682b5b28591a4a187a9b6a8b6a7b687b692b682b6) = box12268_12_gram21_run0 :=
  box12268_12_gram21_run0_eq

def box12268_12_gram21 : Tree 12 := .close 21 0x312032a8a3b7219772b697a6a2967296a986b386928682b5b28591a4a187a9b6a8b6a7b687b692b682b6
private theorem box12268_12_gram21_checked : box12268_12_gram21.checkToFrom row12268Orientation.signs (fun _ => false) box12268_12_gram20_left = true :=
  Tree.checkToFrom_close_eq box12268_12_gram21_run (by decide +kernel)

private def box12268_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram20_right.bind (run row12268Orientation.signs 18 0x321021b932a8b197b285826591a4b183a183817365b8a3b7b387a9b6a8b6a7b687b6b986))).map Grid.toRows)
private def box12268_12_gram22_run0 : Option (Grid 12) := box12268_12_gram22_run0Rows.map Grid.ofRows
private theorem box12268_12_gram22_run0_eq : (box12268_12_gram20_right.bind (run row12268Orientation.signs 18 0x321021b932a8b197b285826591a4b183a183817365b8a3b7b387a9b6a8b6a7b687b6b986)) = box12268_12_gram22_run0 := by decide +kernel

private theorem box12268_12_gram22_run : box12268_12_gram20_right.bind (run row12268Orientation.signs 18 0x321021b932a8b197b285826591a4b183a183817365b8a3b7b387a9b6a8b6a7b687b6b986) = box12268_12_gram22_run0 :=
  box12268_12_gram22_run0_eq

def box12268_12_gram22 : Tree 12 := .close 18 0x321021b932a8b197b285826591a4b183a183817365b8a3b7b387a9b6a8b6a7b687b6b986
private theorem box12268_12_gram22_checked : box12268_12_gram22.checkToFrom row12268Orientation.signs (fun _ => false) box12268_12_gram20_right = true :=
  Tree.checkToFrom_close_eq box12268_12_gram22_run (by decide +kernel)

def box12268_12_gram20 : Tree 12 := .split 2 0xa9b7b986 6 11 (-81929460027095) box12268_12_gram21 box12268_12_gram22
private theorem box12268_12_gram20_checked : box12268_12_gram20.checkToFrom row12268Orientation.signs (fun _ => false) box12268_12_gram18_right = true :=
  Tree.checkToFrom_split_eq box12268_12_gram20_run box12268_12_gram20_left_eq box12268_12_gram20_right_eq box12268_12_gram21_checked box12268_12_gram22_checked

def box12268_12_gram18 : Tree 12 := .split 5 0x82b5b285a3b7a7b682b6 6 8 (-81929460027095) box12268_12_gram19 box12268_12_gram20
private theorem box12268_12_gram18_checked : box12268_12_gram18.checkToFrom row12268Orientation.signs (fun _ => false) box12268_12_gram16_right = true :=
  Tree.checkToFrom_split_eq box12268_12_gram18_run box12268_12_gram18_left_eq box12268_12_gram18_right_eq box12268_12_gram19_checked box12268_12_gram20_checked

def box12268_12_gram16 : Tree 12 := .split 6 0x82b5b296928682b5b2969286 6 11 (-92997719735622) box12268_12_gram17 box12268_12_gram18
private theorem box12268_12_gram16_checked : box12268_12_gram16.checkToFrom row12268Orientation.signs (fun _ => false) box12268_12_gram14_right = true :=
  Tree.checkToFrom_split_eq box12268_12_gram16_run box12268_12_gram16_left_eq box12268_12_gram16_right_eq box12268_12_gram17_checked box12268_12_gram18_checked

def box12268_12_gram14 : Tree 12 := .split 3 0xa3b7a7b6b386 6 8 (-92997719735622) box12268_12_gram15 box12268_12_gram16
private theorem box12268_12_gram14_checked : box12268_12_gram14.checkToFrom row12268Orientation.signs (fun _ => false) box12268_12_gram13_left = true :=
  Tree.checkToFrom_split_eq box12268_12_gram14_run box12268_12_gram14_left_eq box12268_12_gram14_right_eq box12268_12_gram15_checked box12268_12_gram16_checked

private def box12268_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram13_right.bind (run row12268Orientation.signs 4 0xa6b7a7b6b6a7a7b6))).map Grid.toRows)
private def box12268_12_gram23_run0 : Option (Grid 12) := box12268_12_gram23_run0Rows.map Grid.ofRows
private theorem box12268_12_gram23_run0_eq : (box12268_12_gram13_right.bind (run row12268Orientation.signs 4 0xa6b7a7b6b6a7a7b6)) = box12268_12_gram23_run0 := by decide +kernel

private theorem box12268_12_gram23_run : box12268_12_gram13_right.bind (run row12268Orientation.signs 4 0xa6b7a7b6b6a7a7b6) = box12268_12_gram23_run0 :=
  box12268_12_gram23_run0_eq

def box12268_12_gram23 : Tree 12 := .close 4 0xa6b7a7b6b6a7a7b6
private theorem box12268_12_gram23_checked : box12268_12_gram23.checkToFrom row12268Orientation.signs (fun _ => false) box12268_12_gram13_right = true :=
  Tree.checkToFrom_close_eq box12268_12_gram23_run (by decide +kernel)

def box12268_12_gram13 : Tree 12 := .split 0 0x0 6 11 (-70861200318567) box12268_12_gram14 box12268_12_gram23
theorem box12268_12_gram13_checked : box12268_12_gram13.checkToFrom row12268Orientation.signs (fun _ => false) box12268_12_gram12_left = true :=
  Tree.checkToFrom_split_eq box12268_12_gram13_run box12268_12_gram13_left_eq box12268_12_gram13_right_eq box12268_12_gram14_checked box12268_12_gram23_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
