module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5375Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5375Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5375 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5375_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5375Pattern row5375Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box5375_2_start : Option (Grid 12) := box5375_2_startRows.map Grid.ofRows
private theorem box5375_2_start_eq : (some (angleStart row5375Pattern row5375Cuts (204526754952379, 204896190859312))) = box5375_2_start := by decide +kernel

private def box5375_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_2_start.bind (run row5375Orientation.signs 8 0xb4a874a8ba87a194b07351633261403121305120))).map Grid.toRows)
private def box5375_2_gram0_run0 : Option (Grid 12) := box5375_2_gram0_run0Rows.map Grid.ofRows
private theorem box5375_2_gram0_run0_eq : (box5375_2_start.bind (run row5375Orientation.signs 8 0xb4a874a8ba87a194b07351633261403121305120)) = box5375_2_gram0_run0 := by decide +kernel

private def box5375_2_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_2_gram0_run0.bind (run row5375Orientation.signs 2 0xb4a874a8))).map Grid.toRows)
private def box5375_2_gram0_run8 : Option (Grid 12) := box5375_2_gram0_run8Rows.map Grid.ofRows
private theorem box5375_2_gram0_run8_eq : (box5375_2_gram0_run0.bind (run row5375Orientation.signs 2 0xb4a874a8)) = box5375_2_gram0_run8 := by decide +kernel

private theorem box5375_2_gram0_run : box5375_2_start.bind (run row5375Orientation.signs 10 0xb4a874a8ba87a194b07351633261403121305120) = box5375_2_gram0_run8 :=
  run_from_eq row5375Orientation.signs 8 2 0xb4a874a8ba87a194b07351633261403121305120 box5375_2_gram0_run0_eq (box5375_2_gram0_run8_eq)

private def box5375_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_2_gram0_run8 0 0 6 8 (-110324860391599) false).map Grid.toRows)
private def box5375_2_gram0_left : Option (Grid 12) := box5375_2_gram0_leftRows.map Grid.ofRows
private theorem box5375_2_gram0_left_eq : splitChild? row5375Orientation.signs box5375_2_gram0_run8 0 0 6 8 (-110324860391599) false = box5375_2_gram0_left := by decide +kernel

private def box5375_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_2_gram0_run8 0 0 6 8 (-110324860391599) true).map Grid.toRows)
private def box5375_2_gram0_right : Option (Grid 12) := box5375_2_gram0_rightRows.map Grid.ofRows
private theorem box5375_2_gram0_right_eq : splitChild? row5375Orientation.signs box5375_2_gram0_run8 0 0 6 8 (-110324860391599) true = box5375_2_gram0_right := by decide +kernel

private def box5375_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_2_gram0_left.bind (run row5375Orientation.signs 8 0x65a7a687b376762060323210213032612130321076b32130321032612130321032612130321064b8))).map Grid.toRows)
private def box5375_2_gram1_run0 : Option (Grid 12) := box5375_2_gram1_run0Rows.map Grid.ofRows
private theorem box5375_2_gram1_run0_eq : (box5375_2_gram0_left.bind (run row5375Orientation.signs 8 0x65a7a687b376762060323210213032612130321076b32130321032612130321032612130321064b8)) = box5375_2_gram1_run0 := by decide +kernel

private def box5375_2_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_2_gram1_run0.bind (run row5375Orientation.signs 8 0x65a7a687b376762060323210213032612130321076b32130))).map Grid.toRows)
private def box5375_2_gram1_run8 : Option (Grid 12) := box5375_2_gram1_run8Rows.map Grid.ofRows
private theorem box5375_2_gram1_run8_eq : (box5375_2_gram1_run0.bind (run row5375Orientation.signs 8 0x65a7a687b376762060323210213032612130321076b32130)) = box5375_2_gram1_run8 := by decide +kernel

private def box5375_2_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_2_gram1_run8.bind (run row5375Orientation.signs 4 0x65a7a687b3767620))).map Grid.toRows)
private def box5375_2_gram1_run16 : Option (Grid 12) := box5375_2_gram1_run16Rows.map Grid.ofRows
private theorem box5375_2_gram1_run16_eq : (box5375_2_gram1_run8.bind (run row5375Orientation.signs 4 0x65a7a687b3767620)) = box5375_2_gram1_run16 := by decide +kernel

private theorem box5375_2_gram1_run : box5375_2_gram0_left.bind (run row5375Orientation.signs 20 0x65a7a687b376762060323210213032612130321076b32130321032612130321032612130321064b8) = box5375_2_gram1_run16 :=
  run_from_eq row5375Orientation.signs 8 12 0x65a7a687b376762060323210213032612130321076b32130321032612130321032612130321064b8 box5375_2_gram1_run0_eq (run_from_eq row5375Orientation.signs 8 4 0x65a7a687b376762060323210213032612130321076b32130 box5375_2_gram1_run8_eq (box5375_2_gram1_run16_eq))

private def box5375_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_2_gram1_run16 0 0 10 11 (-104780219089212) false).map Grid.toRows)
private def box5375_2_gram1_left : Option (Grid 12) := box5375_2_gram1_leftRows.map Grid.ofRows
private theorem box5375_2_gram1_left_eq : splitChild? row5375Orientation.signs box5375_2_gram1_run16 0 0 10 11 (-104780219089212) false = box5375_2_gram1_left := by decide +kernel

private def box5375_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_2_gram1_run16 0 0 10 11 (-104780219089212) true).map Grid.toRows)
private def box5375_2_gram1_right : Option (Grid 12) := box5375_2_gram1_rightRows.map Grid.ofRows
private theorem box5375_2_gram1_right_eq : splitChild? row5375Orientation.signs box5375_2_gram1_run16 0 0 10 11 (-104780219089212) true = box5375_2_gram1_right := by decide +kernel

private def box5375_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_2_gram1_left.bind (run row5375Orientation.signs 8 0x603232414210438742a5403174a854a843b574a5a4b9b4a9b5a8b4a8))).map Grid.toRows)
private def box5375_2_gram2_run0 : Option (Grid 12) := box5375_2_gram2_run0Rows.map Grid.ofRows
private theorem box5375_2_gram2_run0_eq : (box5375_2_gram1_left.bind (run row5375Orientation.signs 8 0x603232414210438742a5403174a854a843b574a5a4b9b4a9b5a8b4a8)) = box5375_2_gram2_run0 := by decide +kernel

private def box5375_2_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_2_gram2_run0.bind (run row5375Orientation.signs 6 0x603232414210438742a54031))).map Grid.toRows)
private def box5375_2_gram2_run8 : Option (Grid 12) := box5375_2_gram2_run8Rows.map Grid.ofRows
private theorem box5375_2_gram2_run8_eq : (box5375_2_gram2_run0.bind (run row5375Orientation.signs 6 0x603232414210438742a54031)) = box5375_2_gram2_run8 := by decide +kernel

private theorem box5375_2_gram2_run : box5375_2_gram1_left.bind (run row5375Orientation.signs 14 0x603232414210438742a5403174a854a843b574a5a4b9b4a9b5a8b4a8) = box5375_2_gram2_run8 :=
  run_from_eq row5375Orientation.signs 8 6 0x603232414210438742a5403174a854a843b574a5a4b9b4a9b5a8b4a8 box5375_2_gram2_run0_eq (box5375_2_gram2_run8_eq)

def box5375_2_gram2 : Tree 12 := .close 14 0x603232414210438742a5403174a854a843b574a5a4b9b4a9b5a8b4a8
private theorem box5375_2_gram2_checked : box5375_2_gram2.checkToFrom row5375Orientation.signs (fun _ => false) box5375_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box5375_2_gram2_run (by decide +kernel)

private def box5375_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_2_gram1_right.bind (run row5375Orientation.signs 8 0x50435062603253414031326043505130431065b886a740656072b570a6b77685b063512064a865a7b37676855062a6b865b8b5a7))).map Grid.toRows)
private def box5375_2_gram3_run0 : Option (Grid 12) := box5375_2_gram3_run0Rows.map Grid.ofRows
private theorem box5375_2_gram3_run0_eq : (box5375_2_gram1_right.bind (run row5375Orientation.signs 8 0x50435062603253414031326043505130431065b886a740656072b570a6b77685b063512064a865a7b37676855062a6b865b8b5a7)) = box5375_2_gram3_run0 := by decide +kernel

private def box5375_2_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_2_gram3_run0.bind (run row5375Orientation.signs 8 0x50435062603253414031326043505130431065b886a740656072b570a6b77685b0635120))).map Grid.toRows)
private def box5375_2_gram3_run8 : Option (Grid 12) := box5375_2_gram3_run8Rows.map Grid.ofRows
private theorem box5375_2_gram3_run8_eq : (box5375_2_gram3_run0.bind (run row5375Orientation.signs 8 0x50435062603253414031326043505130431065b886a740656072b570a6b77685b0635120)) = box5375_2_gram3_run8 := by decide +kernel

private def box5375_2_gram3_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_2_gram3_run8.bind (run row5375Orientation.signs 8 0x50435062603253414031326043505130431065b8))).map Grid.toRows)
private def box5375_2_gram3_run16 : Option (Grid 12) := box5375_2_gram3_run16Rows.map Grid.ofRows
private theorem box5375_2_gram3_run16_eq : (box5375_2_gram3_run8.bind (run row5375Orientation.signs 8 0x50435062603253414031326043505130431065b8)) = box5375_2_gram3_run16 := by decide +kernel

private def box5375_2_gram3_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_2_gram3_run16.bind (run row5375Orientation.signs 2 0x50435062))).map Grid.toRows)
private def box5375_2_gram3_run24 : Option (Grid 12) := box5375_2_gram3_run24Rows.map Grid.ofRows
private theorem box5375_2_gram3_run24_eq : (box5375_2_gram3_run16.bind (run row5375Orientation.signs 2 0x50435062)) = box5375_2_gram3_run24 := by decide +kernel

private theorem box5375_2_gram3_run : box5375_2_gram1_right.bind (run row5375Orientation.signs 26 0x50435062603253414031326043505130431065b886a740656072b570a6b77685b063512064a865a7b37676855062a6b865b8b5a7) = box5375_2_gram3_run24 :=
  run_from_eq row5375Orientation.signs 8 18 0x50435062603253414031326043505130431065b886a740656072b570a6b77685b063512064a865a7b37676855062a6b865b8b5a7 box5375_2_gram3_run0_eq (run_from_eq row5375Orientation.signs 8 10 0x50435062603253414031326043505130431065b886a740656072b570a6b77685b0635120 box5375_2_gram3_run8_eq (run_from_eq row5375Orientation.signs 8 2 0x50435062603253414031326043505130431065b8 box5375_2_gram3_run16_eq (box5375_2_gram3_run24_eq)))

def box5375_2_gram3 : Tree 12 := .close 26 0x50435062603253414031326043505130431065b886a740656072b570a6b77685b063512064a865a7b37676855062a6b865b8b5a7
private theorem box5375_2_gram3_checked : box5375_2_gram3.checkToFrom row5375Orientation.signs (fun _ => false) box5375_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box5375_2_gram3_run (by decide +kernel)

def box5375_2_gram1 : Tree 12 := .split 20 0x65a7a687b376762060323210213032612130321076b32130321032612130321032612130321064b8 10 11 (-104780219089212) box5375_2_gram2 box5375_2_gram3
private theorem box5375_2_gram1_checked : box5375_2_gram1.checkToFrom row5375Orientation.signs (fun _ => false) box5375_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box5375_2_gram1_run box5375_2_gram1_left_eq box5375_2_gram1_right_eq box5375_2_gram2_checked box5375_2_gram3_checked

private def box5375_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_2_gram0_right.bind (run row5375Orientation.signs 8 0x321065722130762071636032326121303210b37676b3213076203210b37676b3603232612130762032106032326121303210326121303210))).map Grid.toRows)
private def box5375_2_gram4_run0 : Option (Grid 12) := box5375_2_gram4_run0Rows.map Grid.ofRows
private theorem box5375_2_gram4_run0_eq : (box5375_2_gram0_right.bind (run row5375Orientation.signs 8 0x321065722130762071636032326121303210b37676b3213076203210b37676b3603232612130762032106032326121303210326121303210)) = box5375_2_gram4_run0 := by decide +kernel

private def box5375_2_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_2_gram4_run0.bind (run row5375Orientation.signs 8 0x321065722130762071636032326121303210b37676b3213076203210b37676b36032326121307620))).map Grid.toRows)
private def box5375_2_gram4_run8 : Option (Grid 12) := box5375_2_gram4_run8Rows.map Grid.ofRows
private theorem box5375_2_gram4_run8_eq : (box5375_2_gram4_run0.bind (run row5375Orientation.signs 8 0x321065722130762071636032326121303210b37676b3213076203210b37676b36032326121307620)) = box5375_2_gram4_run8 := by decide +kernel

private def box5375_2_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_2_gram4_run8.bind (run row5375Orientation.signs 8 0x321065722130762071636032326121303210b37676b32130))).map Grid.toRows)
private def box5375_2_gram4_run16 : Option (Grid 12) := box5375_2_gram4_run16Rows.map Grid.ofRows
private theorem box5375_2_gram4_run16_eq : (box5375_2_gram4_run8.bind (run row5375Orientation.signs 8 0x321065722130762071636032326121303210b37676b32130)) = box5375_2_gram4_run16 := by decide +kernel

private def box5375_2_gram4_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_2_gram4_run16.bind (run row5375Orientation.signs 4 0x3210657221307620))).map Grid.toRows)
private def box5375_2_gram4_run24 : Option (Grid 12) := box5375_2_gram4_run24Rows.map Grid.ofRows
private theorem box5375_2_gram4_run24_eq : (box5375_2_gram4_run16.bind (run row5375Orientation.signs 4 0x3210657221307620)) = box5375_2_gram4_run24 := by decide +kernel

private theorem box5375_2_gram4_run : box5375_2_gram0_right.bind (run row5375Orientation.signs 28 0x321065722130762071636032326121303210b37676b3213076203210b37676b3603232612130762032106032326121303210326121303210) = box5375_2_gram4_run24 :=
  run_from_eq row5375Orientation.signs 8 20 0x321065722130762071636032326121303210b37676b3213076203210b37676b3603232612130762032106032326121303210326121303210 box5375_2_gram4_run0_eq (run_from_eq row5375Orientation.signs 8 12 0x321065722130762071636032326121303210b37676b3213076203210b37676b36032326121307620 box5375_2_gram4_run8_eq (run_from_eq row5375Orientation.signs 8 4 0x321065722130762071636032326121303210b37676b32130 box5375_2_gram4_run16_eq (box5375_2_gram4_run24_eq)))

private def box5375_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_2_gram4_run24 0 0 10 11 (-104780219089212) false).map Grid.toRows)
private def box5375_2_gram4_left : Option (Grid 12) := box5375_2_gram4_leftRows.map Grid.ofRows
private theorem box5375_2_gram4_left_eq : splitChild? row5375Orientation.signs box5375_2_gram4_run24 0 0 10 11 (-104780219089212) false = box5375_2_gram4_left := by decide +kernel

private def box5375_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_2_gram4_run24 0 0 10 11 (-104780219089212) true).map Grid.toRows)
private def box5375_2_gram4_right : Option (Grid 12) := box5375_2_gram4_rightRows.map Grid.ofRows
private theorem box5375_2_gram4_right_eq : splitChild? row5375Orientation.signs box5375_2_gram4_run24 0 0 10 11 (-104780219089212) true = box5375_2_gram4_right := by decide +kernel

private def box5375_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_2_gram4_left.bind (run row5375Orientation.signs 8 0x603232414210438742a5403174a854a843b574a5a4b9b4a9b5a8b4a8))).map Grid.toRows)
private def box5375_2_gram5_run0 : Option (Grid 12) := box5375_2_gram5_run0Rows.map Grid.ofRows
private theorem box5375_2_gram5_run0_eq : (box5375_2_gram4_left.bind (run row5375Orientation.signs 8 0x603232414210438742a5403174a854a843b574a5a4b9b4a9b5a8b4a8)) = box5375_2_gram5_run0 := by decide +kernel

private def box5375_2_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_2_gram5_run0.bind (run row5375Orientation.signs 6 0x603232414210438742a54031))).map Grid.toRows)
private def box5375_2_gram5_run8 : Option (Grid 12) := box5375_2_gram5_run8Rows.map Grid.ofRows
private theorem box5375_2_gram5_run8_eq : (box5375_2_gram5_run0.bind (run row5375Orientation.signs 6 0x603232414210438742a54031)) = box5375_2_gram5_run8 := by decide +kernel

private theorem box5375_2_gram5_run : box5375_2_gram4_left.bind (run row5375Orientation.signs 14 0x603232414210438742a5403174a854a843b574a5a4b9b4a9b5a8b4a8) = box5375_2_gram5_run8 :=
  run_from_eq row5375Orientation.signs 8 6 0x603232414210438742a5403174a854a843b574a5a4b9b4a9b5a8b4a8 box5375_2_gram5_run0_eq (box5375_2_gram5_run8_eq)

def box5375_2_gram5 : Tree 12 := .close 14 0x603232414210438742a5403174a854a843b574a5a4b9b4a9b5a8b4a8
private theorem box5375_2_gram5_checked : box5375_2_gram5.checkToFrom row5375Orientation.signs (fun _ => false) box5375_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box5375_2_gram5_run (by decide +kernel)

private theorem box5375_2_gram6_run : box5375_2_gram4_right.bind (run row5375Orientation.signs 0 0x0) = box5375_2_gram4_right :=
  run_from_zero row5375Orientation.signs 0 box5375_2_gram4_right

private def box5375_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_2_gram4_right 0 0 6 8 (-63039195157743) false).map Grid.toRows)
private def box5375_2_gram6_left : Option (Grid 12) := box5375_2_gram6_leftRows.map Grid.ofRows
private theorem box5375_2_gram6_left_eq : splitChild? row5375Orientation.signs box5375_2_gram4_right 0 0 6 8 (-63039195157743) false = box5375_2_gram6_left := by decide +kernel

private def box5375_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_2_gram4_right 0 0 6 8 (-63039195157743) true).map Grid.toRows)
private def box5375_2_gram6_right : Option (Grid 12) := box5375_2_gram6_rightRows.map Grid.ofRows
private theorem box5375_2_gram6_right_eq : splitChild? row5375Orientation.signs box5375_2_gram4_right 0 0 6 8 (-63039195157743) true = box5375_2_gram6_right := by decide +kernel

private def box5375_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_2_gram6_left.bind (run row5375Orientation.signs 1 0xa687))).map Grid.toRows)
private def box5375_2_gram7_run0 : Option (Grid 12) := box5375_2_gram7_run0Rows.map Grid.ofRows
private theorem box5375_2_gram7_run0_eq : (box5375_2_gram6_left.bind (run row5375Orientation.signs 1 0xa687)) = box5375_2_gram7_run0 := by decide +kernel

private theorem box5375_2_gram7_run : box5375_2_gram6_left.bind (run row5375Orientation.signs 1 0xa687) = box5375_2_gram7_run0 :=
  box5375_2_gram7_run0_eq

private def box5375_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_2_gram7_run0 0 0 10 11 (-60266874506549) false).map Grid.toRows)
private def box5375_2_gram7_left : Option (Grid 12) := box5375_2_gram7_leftRows.map Grid.ofRows
private theorem box5375_2_gram7_left_eq : splitChild? row5375Orientation.signs box5375_2_gram7_run0 0 0 10 11 (-60266874506549) false = box5375_2_gram7_left := by decide +kernel

private def box5375_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_2_gram7_run0 0 0 10 11 (-60266874506549) true).map Grid.toRows)
private def box5375_2_gram7_right : Option (Grid 12) := box5375_2_gram7_rightRows.map Grid.ofRows
private theorem box5375_2_gram7_right_eq : splitChild? row5375Orientation.signs box5375_2_gram7_run0 0 0 10 11 (-60266874506549) true = box5375_2_gram7_right := by decide +kernel

private def box5375_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_2_gram7_left.bind (run row5375Orientation.signs 8 0x71858175718481748154745051305162506265b8b5a8b5a7))).map Grid.toRows)
private def box5375_2_gram8_run0 : Option (Grid 12) := box5375_2_gram8_run0Rows.map Grid.ofRows
private theorem box5375_2_gram8_run0_eq : (box5375_2_gram7_left.bind (run row5375Orientation.signs 8 0x71858175718481748154745051305162506265b8b5a8b5a7)) = box5375_2_gram8_run0 := by decide +kernel

private def box5375_2_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_2_gram8_run0.bind (run row5375Orientation.signs 4 0x7185817571848174))).map Grid.toRows)
private def box5375_2_gram8_run8 : Option (Grid 12) := box5375_2_gram8_run8Rows.map Grid.ofRows
private theorem box5375_2_gram8_run8_eq : (box5375_2_gram8_run0.bind (run row5375Orientation.signs 4 0x7185817571848174)) = box5375_2_gram8_run8 := by decide +kernel

private theorem box5375_2_gram8_run : box5375_2_gram7_left.bind (run row5375Orientation.signs 12 0x71858175718481748154745051305162506265b8b5a8b5a7) = box5375_2_gram8_run8 :=
  run_from_eq row5375Orientation.signs 8 4 0x71858175718481748154745051305162506265b8b5a8b5a7 box5375_2_gram8_run0_eq (box5375_2_gram8_run8_eq)

def box5375_2_gram8 : Tree 12 := .close 12 0x71858175718481748154745051305162506265b8b5a8b5a7
private theorem box5375_2_gram8_checked : box5375_2_gram8.checkToFrom row5375Orientation.signs (fun _ => false) box5375_2_gram7_left = true :=
  Tree.checkToFrom_close_eq box5375_2_gram8_run (by decide +kernel)

private def box5375_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_2_gram7_right.bind (run row5375Orientation.signs 8 0x5310518781a6a685a153715351625062605265b8b5a8b5a7))).map Grid.toRows)
private def box5375_2_gram9_run0 : Option (Grid 12) := box5375_2_gram9_run0Rows.map Grid.ofRows
private theorem box5375_2_gram9_run0_eq : (box5375_2_gram7_right.bind (run row5375Orientation.signs 8 0x5310518781a6a685a153715351625062605265b8b5a8b5a7)) = box5375_2_gram9_run0 := by decide +kernel

private def box5375_2_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_2_gram9_run0.bind (run row5375Orientation.signs 4 0x5310518781a6a685))).map Grid.toRows)
private def box5375_2_gram9_run8 : Option (Grid 12) := box5375_2_gram9_run8Rows.map Grid.ofRows
private theorem box5375_2_gram9_run8_eq : (box5375_2_gram9_run0.bind (run row5375Orientation.signs 4 0x5310518781a6a685)) = box5375_2_gram9_run8 := by decide +kernel

private theorem box5375_2_gram9_run : box5375_2_gram7_right.bind (run row5375Orientation.signs 12 0x5310518781a6a685a153715351625062605265b8b5a8b5a7) = box5375_2_gram9_run8 :=
  run_from_eq row5375Orientation.signs 8 4 0x5310518781a6a685a153715351625062605265b8b5a8b5a7 box5375_2_gram9_run0_eq (box5375_2_gram9_run8_eq)

def box5375_2_gram9 : Tree 12 := .close 12 0x5310518781a6a685a153715351625062605265b8b5a8b5a7
private theorem box5375_2_gram9_checked : box5375_2_gram9.checkToFrom row5375Orientation.signs (fun _ => false) box5375_2_gram7_right = true :=
  Tree.checkToFrom_close_eq box5375_2_gram9_run (by decide +kernel)

def box5375_2_gram7 : Tree 12 := .split 1 0xa687 10 11 (-60266874506549) box5375_2_gram8 box5375_2_gram9
private theorem box5375_2_gram7_checked : box5375_2_gram7.checkToFrom row5375Orientation.signs (fun _ => false) box5375_2_gram6_left = true :=
  Tree.checkToFrom_split_eq box5375_2_gram7_run box5375_2_gram7_left_eq box5375_2_gram7_right_eq box5375_2_gram8_checked box5375_2_gram9_checked

private def box5375_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_2_gram6_right.bind (run row5375Orientation.signs 1 0x8261))).map Grid.toRows)
private def box5375_2_gram10_run0 : Option (Grid 12) := box5375_2_gram10_run0Rows.map Grid.ofRows
private theorem box5375_2_gram10_run0_eq : (box5375_2_gram6_right.bind (run row5375Orientation.signs 1 0x8261)) = box5375_2_gram10_run0 := by decide +kernel

private theorem box5375_2_gram10_run : box5375_2_gram6_right.bind (run row5375Orientation.signs 1 0x8261) = box5375_2_gram10_run0 :=
  box5375_2_gram10_run0_eq

private def box5375_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_2_gram10_run0 0 0 10 11 (-60266874506549) false).map Grid.toRows)
private def box5375_2_gram10_left : Option (Grid 12) := box5375_2_gram10_leftRows.map Grid.ofRows
private theorem box5375_2_gram10_left_eq : splitChild? row5375Orientation.signs box5375_2_gram10_run0 0 0 10 11 (-60266874506549) false = box5375_2_gram10_left := by decide +kernel

private def box5375_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_2_gram10_run0 0 0 10 11 (-60266874506549) true).map Grid.toRows)
private def box5375_2_gram10_right : Option (Grid 12) := box5375_2_gram10_rightRows.map Grid.ofRows
private theorem box5375_2_gram10_right_eq : splitChild? row5375Orientation.signs box5375_2_gram10_run0 0 0 10 11 (-60266874506549) true = box5375_2_gram10_right := by decide +kernel

private def box5375_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_2_gram10_left.bind (run row5375Orientation.signs 8 0x816296b782b597baa4b965b8b7a8b5a8b4a8b5a7))).map Grid.toRows)
private def box5375_2_gram11_run0 : Option (Grid 12) := box5375_2_gram11_run0Rows.map Grid.ofRows
private theorem box5375_2_gram11_run0_eq : (box5375_2_gram10_left.bind (run row5375Orientation.signs 8 0x816296b782b597baa4b965b8b7a8b5a8b4a8b5a7)) = box5375_2_gram11_run0 := by decide +kernel

private def box5375_2_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_2_gram11_run0.bind (run row5375Orientation.signs 2 0x816296b7))).map Grid.toRows)
private def box5375_2_gram11_run8 : Option (Grid 12) := box5375_2_gram11_run8Rows.map Grid.ofRows
private theorem box5375_2_gram11_run8_eq : (box5375_2_gram11_run0.bind (run row5375Orientation.signs 2 0x816296b7)) = box5375_2_gram11_run8 := by decide +kernel

private theorem box5375_2_gram11_run : box5375_2_gram10_left.bind (run row5375Orientation.signs 10 0x816296b782b597baa4b965b8b7a8b5a8b4a8b5a7) = box5375_2_gram11_run8 :=
  run_from_eq row5375Orientation.signs 8 2 0x816296b782b597baa4b965b8b7a8b5a8b4a8b5a7 box5375_2_gram11_run0_eq (box5375_2_gram11_run8_eq)

private def box5375_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_2_gram11_run8 0 0 6 8 (-39396362540815) false).map Grid.toRows)
private def box5375_2_gram11_left : Option (Grid 12) := box5375_2_gram11_leftRows.map Grid.ofRows
private theorem box5375_2_gram11_left_eq : splitChild? row5375Orientation.signs box5375_2_gram11_run8 0 0 6 8 (-39396362540815) false = box5375_2_gram11_left := by decide +kernel

private def box5375_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_2_gram11_run8 0 0 6 8 (-39396362540815) true).map Grid.toRows)
private def box5375_2_gram11_right : Option (Grid 12) := box5375_2_gram11_rightRows.map Grid.ofRows
private theorem box5375_2_gram11_right_eq : splitChild? row5375Orientation.signs box5375_2_gram11_run8 0 0 6 8 (-39396362540815) true = box5375_2_gram11_right := by decide +kernel

private def box5375_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_2_gram11_left.bind (run row5375Orientation.signs 8 0x723171b02130321021b6b184b4a1a186a194b184a682a172b162816271b091b7b285a28572858265b072b162b0628261a6b865b8b186a685b285b18481628261))).map Grid.toRows)
private def box5375_2_gram12_run0 : Option (Grid 12) := box5375_2_gram12_run0Rows.map Grid.ofRows
private theorem box5375_2_gram12_run0_eq : (box5375_2_gram11_left.bind (run row5375Orientation.signs 8 0x723171b02130321021b6b184b4a1a186a194b184a682a172b162816271b091b7b285a28572858265b072b162b0628261a6b865b8b186a685b285b18481628261)) = box5375_2_gram12_run0 := by decide +kernel

private def box5375_2_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_2_gram12_run0.bind (run row5375Orientation.signs 8 0x723171b02130321021b6b184b4a1a186a194b184a682a172b162816271b091b7b285a28572858265b072b162b0628261))).map Grid.toRows)
private def box5375_2_gram12_run8 : Option (Grid 12) := box5375_2_gram12_run8Rows.map Grid.ofRows
private theorem box5375_2_gram12_run8_eq : (box5375_2_gram12_run0.bind (run row5375Orientation.signs 8 0x723171b02130321021b6b184b4a1a186a194b184a682a172b162816271b091b7b285a28572858265b072b162b0628261)) = box5375_2_gram12_run8 := by decide +kernel

private def box5375_2_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_2_gram12_run8.bind (run row5375Orientation.signs 8 0x723171b02130321021b6b184b4a1a186a194b184a682a172b162816271b091b7))).map Grid.toRows)
private def box5375_2_gram12_run16 : Option (Grid 12) := box5375_2_gram12_run16Rows.map Grid.ofRows
private theorem box5375_2_gram12_run16_eq : (box5375_2_gram12_run8.bind (run row5375Orientation.signs 8 0x723171b02130321021b6b184b4a1a186a194b184a682a172b162816271b091b7)) = box5375_2_gram12_run16 := by decide +kernel

private def box5375_2_gram12_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_2_gram12_run16.bind (run row5375Orientation.signs 8 0x723171b02130321021b6b184b4a1a186))).map Grid.toRows)
private def box5375_2_gram12_run24 : Option (Grid 12) := box5375_2_gram12_run24Rows.map Grid.ofRows
private theorem box5375_2_gram12_run24_eq : (box5375_2_gram12_run16.bind (run row5375Orientation.signs 8 0x723171b02130321021b6b184b4a1a186)) = box5375_2_gram12_run24 := by decide +kernel

private theorem box5375_2_gram12_run : box5375_2_gram11_left.bind (run row5375Orientation.signs 32 0x723171b02130321021b6b184b4a1a186a194b184a682a172b162816271b091b7b285a28572858265b072b162b0628261a6b865b8b186a685b285b18481628261) = box5375_2_gram12_run24 :=
  run_from_eq row5375Orientation.signs 8 24 0x723171b02130321021b6b184b4a1a186a194b184a682a172b162816271b091b7b285a28572858265b072b162b0628261a6b865b8b186a685b285b18481628261 box5375_2_gram12_run0_eq (run_from_eq row5375Orientation.signs 8 16 0x723171b02130321021b6b184b4a1a186a194b184a682a172b162816271b091b7b285a28572858265b072b162b0628261 box5375_2_gram12_run8_eq (run_from_eq row5375Orientation.signs 8 8 0x723171b02130321021b6b184b4a1a186a194b184a682a172b162816271b091b7 box5375_2_gram12_run16_eq (box5375_2_gram12_run24_eq)))

def box5375_2_gram12 : Tree 12 := .close 32 0x723171b02130321021b6b184b4a1a186a194b184a682a172b162816271b091b7b285a28572858265b072b162b0628261a6b865b8b186a685b285b18481628261
private theorem box5375_2_gram12_checked : box5375_2_gram12.checkToFrom row5375Orientation.signs (fun _ => false) box5375_2_gram11_left = true :=
  Tree.checkToFrom_close_eq box5375_2_gram12_run (by decide +kernel)

private def box5375_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_2_gram11_right.bind (run row5375Orientation.signs 8 0xb19491849172b1628162b470213092b732b7b376768572858265b072b06265b898b692b6b286b186728582658261))).map Grid.toRows)
private def box5375_2_gram13_run0 : Option (Grid 12) := box5375_2_gram13_run0Rows.map Grid.ofRows
private theorem box5375_2_gram13_run0_eq : (box5375_2_gram11_right.bind (run row5375Orientation.signs 8 0xb19491849172b1628162b470213092b732b7b376768572858265b072b06265b898b692b6b286b186728582658261)) = box5375_2_gram13_run0 := by decide +kernel

private def box5375_2_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_2_gram13_run0.bind (run row5375Orientation.signs 8 0xb19491849172b1628162b470213092b732b7b376768572858265b072b062))).map Grid.toRows)
private def box5375_2_gram13_run8 : Option (Grid 12) := box5375_2_gram13_run8Rows.map Grid.ofRows
private theorem box5375_2_gram13_run8_eq : (box5375_2_gram13_run0.bind (run row5375Orientation.signs 8 0xb19491849172b1628162b470213092b732b7b376768572858265b072b062)) = box5375_2_gram13_run8 := by decide +kernel

private def box5375_2_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_2_gram13_run8.bind (run row5375Orientation.signs 7 0xb19491849172b1628162b4702130))).map Grid.toRows)
private def box5375_2_gram13_run16 : Option (Grid 12) := box5375_2_gram13_run16Rows.map Grid.ofRows
private theorem box5375_2_gram13_run16_eq : (box5375_2_gram13_run8.bind (run row5375Orientation.signs 7 0xb19491849172b1628162b4702130)) = box5375_2_gram13_run16 := by decide +kernel

private theorem box5375_2_gram13_run : box5375_2_gram11_right.bind (run row5375Orientation.signs 23 0xb19491849172b1628162b470213092b732b7b376768572858265b072b06265b898b692b6b286b186728582658261) = box5375_2_gram13_run16 :=
  run_from_eq row5375Orientation.signs 8 15 0xb19491849172b1628162b470213092b732b7b376768572858265b072b06265b898b692b6b286b186728582658261 box5375_2_gram13_run0_eq (run_from_eq row5375Orientation.signs 8 7 0xb19491849172b1628162b470213092b732b7b376768572858265b072b062 box5375_2_gram13_run8_eq (box5375_2_gram13_run16_eq))

def box5375_2_gram13 : Tree 12 := .close 23 0xb19491849172b1628162b470213092b732b7b376768572858265b072b06265b898b692b6b286b186728582658261
private theorem box5375_2_gram13_checked : box5375_2_gram13.checkToFrom row5375Orientation.signs (fun _ => false) box5375_2_gram11_right = true :=
  Tree.checkToFrom_close_eq box5375_2_gram13_run (by decide +kernel)

def box5375_2_gram11 : Tree 12 := .split 10 0x816296b782b597baa4b965b8b7a8b5a8b4a8b5a7 6 8 (-39396362540815) box5375_2_gram12 box5375_2_gram13
private theorem box5375_2_gram11_checked : box5375_2_gram11.checkToFrom row5375Orientation.signs (fun _ => false) box5375_2_gram10_left = true :=
  Tree.checkToFrom_split_eq box5375_2_gram11_run box5375_2_gram11_left_eq box5375_2_gram11_right_eq box5375_2_gram12_checked box5375_2_gram13_checked

private def box5375_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_2_gram10_right.bind (run row5375Orientation.signs 8 0x321021b6b184816282b5b495b285b5a8b5a7))).map Grid.toRows)
private def box5375_2_gram14_run0 : Option (Grid 12) := box5375_2_gram14_run0Rows.map Grid.ofRows
private theorem box5375_2_gram14_run0_eq : (box5375_2_gram10_right.bind (run row5375Orientation.signs 8 0x321021b6b184816282b5b495b285b5a8b5a7)) = box5375_2_gram14_run0 := by decide +kernel

private def box5375_2_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_2_gram14_run0.bind (run row5375Orientation.signs 1 0x3210))).map Grid.toRows)
private def box5375_2_gram14_run8 : Option (Grid 12) := box5375_2_gram14_run8Rows.map Grid.ofRows
private theorem box5375_2_gram14_run8_eq : (box5375_2_gram14_run0.bind (run row5375Orientation.signs 1 0x3210)) = box5375_2_gram14_run8 := by decide +kernel

private theorem box5375_2_gram14_run : box5375_2_gram10_right.bind (run row5375Orientation.signs 9 0x321021b6b184816282b5b495b285b5a8b5a7) = box5375_2_gram14_run8 :=
  run_from_eq row5375Orientation.signs 8 1 0x321021b6b184816282b5b495b285b5a8b5a7 box5375_2_gram14_run0_eq (box5375_2_gram14_run8_eq)

def box5375_2_gram14 : Tree 12 := .close 9 0x321021b6b184816282b5b495b285b5a8b5a7
private theorem box5375_2_gram14_checked : box5375_2_gram14.checkToFrom row5375Orientation.signs (fun _ => false) box5375_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box5375_2_gram14_run (by decide +kernel)

def box5375_2_gram10 : Tree 12 := .split 1 0x8261 10 11 (-60266874506549) box5375_2_gram11 box5375_2_gram14
private theorem box5375_2_gram10_checked : box5375_2_gram10.checkToFrom row5375Orientation.signs (fun _ => false) box5375_2_gram6_right = true :=
  Tree.checkToFrom_split_eq box5375_2_gram10_run box5375_2_gram10_left_eq box5375_2_gram10_right_eq box5375_2_gram11_checked box5375_2_gram14_checked

def box5375_2_gram6 : Tree 12 := .split 0 0x0 6 8 (-63039195157743) box5375_2_gram7 box5375_2_gram10
private theorem box5375_2_gram6_checked : box5375_2_gram6.checkToFrom row5375Orientation.signs (fun _ => false) box5375_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box5375_2_gram6_run box5375_2_gram6_left_eq box5375_2_gram6_right_eq box5375_2_gram7_checked box5375_2_gram10_checked

def box5375_2_gram4 : Tree 12 := .split 28 0x321065722130762071636032326121303210b37676b3213076203210b37676b3603232612130762032106032326121303210326121303210 10 11 (-104780219089212) box5375_2_gram5 box5375_2_gram6
private theorem box5375_2_gram4_checked : box5375_2_gram4.checkToFrom row5375Orientation.signs (fun _ => false) box5375_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box5375_2_gram4_run box5375_2_gram4_left_eq box5375_2_gram4_right_eq box5375_2_gram5_checked box5375_2_gram6_checked

def box5375_2_gram0 : Tree 12 := .split 10 0xb4a874a8ba87a194b07351633261403121305120 6 8 (-110324860391599) box5375_2_gram1 box5375_2_gram4
private theorem box5375_2_gram0_checked : box5375_2_gram0.checkToFrom row5375Orientation.signs (fun _ => false) box5375_2_start = true :=
  Tree.checkToFrom_split_eq box5375_2_gram0_run box5375_2_gram0_left_eq box5375_2_gram0_right_eq box5375_2_gram1_checked box5375_2_gram4_checked

def box5375_2 : CoherenceTree 12 := .box box5375_2_gram0

theorem box5375_2_checked : box5375_2.withAngles row5375Pattern row5375Orientation.signs row5375Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5375Pattern) (s := row5375Orientation.signs) (cuts := row5375Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box5375_2_gram0)
    box5375_2_start_eq box5375_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
