module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5375Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5375Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5375 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5375_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5375Pattern row5375Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box5375_4_start : Option (Grid 12) := box5375_4_startRows.map Grid.ofRows
private theorem box5375_4_start_eq : (some (angleStart row5375Pattern row5375Cuts (205265626766245, 205635062673177))) = box5375_4_start := by decide +kernel

private def box5375_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_4_start.bind (run row5375Orientation.signs 8 0x326121303210326121303210326121303210326121303210b4a874a8ba8751633261403121305120))).map Grid.toRows)
private def box5375_4_gram0_run0 : Option (Grid 12) := box5375_4_gram0_run0Rows.map Grid.ofRows
private theorem box5375_4_gram0_run0_eq : (box5375_4_start.bind (run row5375Orientation.signs 8 0x326121303210326121303210326121303210326121303210b4a874a8ba8751633261403121305120)) = box5375_4_gram0_run0 := by decide +kernel

private def box5375_4_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_4_gram0_run0.bind (run row5375Orientation.signs 8 0x326121303210326121303210326121303210326121303210))).map Grid.toRows)
private def box5375_4_gram0_run8 : Option (Grid 12) := box5375_4_gram0_run8Rows.map Grid.ofRows
private theorem box5375_4_gram0_run8_eq : (box5375_4_gram0_run0.bind (run row5375Orientation.signs 8 0x326121303210326121303210326121303210326121303210)) = box5375_4_gram0_run8 := by decide +kernel

private def box5375_4_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_4_gram0_run8.bind (run row5375Orientation.signs 4 0x3261213032103261))).map Grid.toRows)
private def box5375_4_gram0_run16 : Option (Grid 12) := box5375_4_gram0_run16Rows.map Grid.ofRows
private theorem box5375_4_gram0_run16_eq : (box5375_4_gram0_run8.bind (run row5375Orientation.signs 4 0x3261213032103261)) = box5375_4_gram0_run16 := by decide +kernel

private theorem box5375_4_gram0_run : box5375_4_start.bind (run row5375Orientation.signs 20 0x326121303210326121303210326121303210326121303210b4a874a8ba8751633261403121305120) = box5375_4_gram0_run16 :=
  run_from_eq row5375Orientation.signs 8 12 0x326121303210326121303210326121303210326121303210b4a874a8ba8751633261403121305120 box5375_4_gram0_run0_eq (run_from_eq row5375Orientation.signs 8 4 0x326121303210326121303210326121303210326121303210 box5375_4_gram0_run8_eq (box5375_4_gram0_run16_eq))

private def box5375_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_4_gram0_run16 0 0 6 8 (-111770001300544) false).map Grid.toRows)
private def box5375_4_gram0_left : Option (Grid 12) := box5375_4_gram0_leftRows.map Grid.ofRows
private theorem box5375_4_gram0_left_eq : splitChild? row5375Orientation.signs box5375_4_gram0_run16 0 0 6 8 (-111770001300544) false = box5375_4_gram0_left := by decide +kernel

private def box5375_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_4_gram0_run16 0 0 6 8 (-111770001300544) true).map Grid.toRows)
private def box5375_4_gram0_right : Option (Grid 12) := box5375_4_gram0_rightRows.map Grid.ofRows
private theorem box5375_4_gram0_right_eq : splitChild? row5375Orientation.signs box5375_4_gram0_run16 0 0 6 8 (-111770001300544) true = box5375_4_gram0_right := by decide +kernel

private def box5375_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_4_gram0_left.bind (run row5375Orientation.signs 8 0xa687b37676b376206032321083b6b37676b3))).map Grid.toRows)
private def box5375_4_gram1_run0 : Option (Grid 12) := box5375_4_gram1_run0Rows.map Grid.ofRows
private theorem box5375_4_gram1_run0_eq : (box5375_4_gram0_left.bind (run row5375Orientation.signs 8 0xa687b37676b376206032321083b6b37676b3)) = box5375_4_gram1_run0 := by decide +kernel

private def box5375_4_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_4_gram1_run0.bind (run row5375Orientation.signs 1 0xa687))).map Grid.toRows)
private def box5375_4_gram1_run8 : Option (Grid 12) := box5375_4_gram1_run8Rows.map Grid.ofRows
private theorem box5375_4_gram1_run8_eq : (box5375_4_gram1_run0.bind (run row5375Orientation.signs 1 0xa687)) = box5375_4_gram1_run8 := by decide +kernel

private theorem box5375_4_gram1_run : box5375_4_gram0_left.bind (run row5375Orientation.signs 9 0xa687b37676b376206032321083b6b37676b3) = box5375_4_gram1_run8 :=
  run_from_eq row5375Orientation.signs 8 1 0xa687b37676b376206032321083b6b37676b3 box5375_4_gram1_run0_eq (box5375_4_gram1_run8_eq)

private def box5375_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_4_gram1_run8 0 0 10 11 (-104443885639363) false).map Grid.toRows)
private def box5375_4_gram1_left : Option (Grid 12) := box5375_4_gram1_leftRows.map Grid.ofRows
private theorem box5375_4_gram1_left_eq : splitChild? row5375Orientation.signs box5375_4_gram1_run8 0 0 10 11 (-104443885639363) false = box5375_4_gram1_left := by decide +kernel

private def box5375_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_4_gram1_run8 0 0 10 11 (-104443885639363) true).map Grid.toRows)
private def box5375_4_gram1_right : Option (Grid 12) := box5375_4_gram1_rightRows.map Grid.ofRows
private theorem box5375_4_gram1_right_eq : splitChild? row5375Orientation.signs box5375_4_gram1_run8 0 0 10 11 (-104443885639363) true = box5375_4_gram1_right := by decide +kernel

private def box5375_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_4_gram1_left.bind (run row5375Orientation.signs 8 0x5143437243525142425132414310421043874275518481747163403174a854a843a8a3b783a743b574a5a4b9b7a9b4a9b5a8b4a8a3b7))).map Grid.toRows)
private def box5375_4_gram2_run0 : Option (Grid 12) := box5375_4_gram2_run0Rows.map Grid.ofRows
private theorem box5375_4_gram2_run0_eq : (box5375_4_gram1_left.bind (run row5375Orientation.signs 8 0x5143437243525142425132414310421043874275518481747163403174a854a843a8a3b783a743b574a5a4b9b7a9b4a9b5a8b4a8a3b7)) = box5375_4_gram2_run0 := by decide +kernel

private def box5375_4_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_4_gram2_run0.bind (run row5375Orientation.signs 8 0x5143437243525142425132414310421043874275518481747163403174a854a843a8a3b783a7))).map Grid.toRows)
private def box5375_4_gram2_run8 : Option (Grid 12) := box5375_4_gram2_run8Rows.map Grid.ofRows
private theorem box5375_4_gram2_run8_eq : (box5375_4_gram2_run0.bind (run row5375Orientation.signs 8 0x5143437243525142425132414310421043874275518481747163403174a854a843a8a3b783a7)) = box5375_4_gram2_run8 := by decide +kernel

private def box5375_4_gram2_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_4_gram2_run8.bind (run row5375Orientation.signs 8 0x51434372435251424251324143104210438742755184))).map Grid.toRows)
private def box5375_4_gram2_run16 : Option (Grid 12) := box5375_4_gram2_run16Rows.map Grid.ofRows
private theorem box5375_4_gram2_run16_eq : (box5375_4_gram2_run8.bind (run row5375Orientation.signs 8 0x51434372435251424251324143104210438742755184)) = box5375_4_gram2_run16 := by decide +kernel

private def box5375_4_gram2_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_4_gram2_run16.bind (run row5375Orientation.signs 3 0x514343724352))).map Grid.toRows)
private def box5375_4_gram2_run24 : Option (Grid 12) := box5375_4_gram2_run24Rows.map Grid.ofRows
private theorem box5375_4_gram2_run24_eq : (box5375_4_gram2_run16.bind (run row5375Orientation.signs 3 0x514343724352)) = box5375_4_gram2_run24 := by decide +kernel

private theorem box5375_4_gram2_run : box5375_4_gram1_left.bind (run row5375Orientation.signs 27 0x5143437243525142425132414310421043874275518481747163403174a854a843a8a3b783a743b574a5a4b9b7a9b4a9b5a8b4a8a3b7) = box5375_4_gram2_run24 :=
  run_from_eq row5375Orientation.signs 8 19 0x5143437243525142425132414310421043874275518481747163403174a854a843a8a3b783a743b574a5a4b9b7a9b4a9b5a8b4a8a3b7 box5375_4_gram2_run0_eq (run_from_eq row5375Orientation.signs 8 11 0x5143437243525142425132414310421043874275518481747163403174a854a843a8a3b783a7 box5375_4_gram2_run8_eq (run_from_eq row5375Orientation.signs 8 3 0x51434372435251424251324143104210438742755184 box5375_4_gram2_run16_eq (box5375_4_gram2_run24_eq)))

def box5375_4_gram2 : Tree 12 := .close 27 0x5143437243525142425132414310421043874275518481747163403174a854a843a8a3b783a743b574a5a4b9b7a9b4a9b5a8b4a8a3b7
private theorem box5375_4_gram2_checked : box5375_4_gram2.checkToFrom row5375Orientation.signs (fun _ => false) box5375_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box5375_4_gram2_run (by decide +kernel)

private def box5375_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_4_gram1_right.bind (run row5375Orientation.signs 2 0x65b8b5a7))).map Grid.toRows)
private def box5375_4_gram3_run0 : Option (Grid 12) := box5375_4_gram3_run0Rows.map Grid.ofRows
private theorem box5375_4_gram3_run0_eq : (box5375_4_gram1_right.bind (run row5375Orientation.signs 2 0x65b8b5a7)) = box5375_4_gram3_run0 := by decide +kernel

private theorem box5375_4_gram3_run : box5375_4_gram1_right.bind (run row5375Orientation.signs 2 0x65b8b5a7) = box5375_4_gram3_run0 :=
  box5375_4_gram3_run0_eq

private def box5375_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_4_gram3_run0 0 0 6 8 (-158702531986861) false).map Grid.toRows)
private def box5375_4_gram3_left : Option (Grid 12) := box5375_4_gram3_leftRows.map Grid.ofRows
private theorem box5375_4_gram3_left_eq : splitChild? row5375Orientation.signs box5375_4_gram3_run0 0 0 6 8 (-158702531986861) false = box5375_4_gram3_left := by decide +kernel

private def box5375_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_4_gram3_run0 0 0 6 8 (-158702531986861) true).map Grid.toRows)
private def box5375_4_gram3_right : Option (Grid 12) := box5375_4_gram3_rightRows.map Grid.ofRows
private theorem box5375_4_gram3_right_eq : splitChild? row5375Orientation.signs box5375_4_gram3_run0 0 0 6 8 (-158702531986861) true = box5375_4_gram3_right := by decide +kernel

private def box5375_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_4_gram3_left.bind (run row5375Orientation.signs 4 0x65b865a7a6877685))).map Grid.toRows)
private def box5375_4_gram4_run0 : Option (Grid 12) := box5375_4_gram4_run0Rows.map Grid.ofRows
private theorem box5375_4_gram4_run0_eq : (box5375_4_gram3_left.bind (run row5375Orientation.signs 4 0x65b865a7a6877685)) = box5375_4_gram4_run0 := by decide +kernel

private theorem box5375_4_gram4_run : box5375_4_gram3_left.bind (run row5375Orientation.signs 4 0x65b865a7a6877685) = box5375_4_gram4_run0 :=
  box5375_4_gram4_run0_eq

def box5375_4_gram4 : Tree 12 := .close 4 0x65b865a7a6877685
private theorem box5375_4_gram4_checked : box5375_4_gram4.checkToFrom row5375Orientation.signs (fun _ => false) box5375_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box5375_4_gram4_run (by decide +kernel)

private def box5375_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_4_gram3_right.bind (run row5375Orientation.signs 8 0x50646054645360724031435043107685406565a864a85062a6b865b864b8))).map Grid.toRows)
private def box5375_4_gram5_run0 : Option (Grid 12) := box5375_4_gram5_run0Rows.map Grid.ofRows
private theorem box5375_4_gram5_run0_eq : (box5375_4_gram3_right.bind (run row5375Orientation.signs 8 0x50646054645360724031435043107685406565a864a85062a6b865b864b8)) = box5375_4_gram5_run0 := by decide +kernel

private def box5375_4_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_4_gram5_run0.bind (run row5375Orientation.signs 7 0x5064605464536072403143504310))).map Grid.toRows)
private def box5375_4_gram5_run8 : Option (Grid 12) := box5375_4_gram5_run8Rows.map Grid.ofRows
private theorem box5375_4_gram5_run8_eq : (box5375_4_gram5_run0.bind (run row5375Orientation.signs 7 0x5064605464536072403143504310)) = box5375_4_gram5_run8 := by decide +kernel

private theorem box5375_4_gram5_run : box5375_4_gram3_right.bind (run row5375Orientation.signs 15 0x50646054645360724031435043107685406565a864a85062a6b865b864b8) = box5375_4_gram5_run8 :=
  run_from_eq row5375Orientation.signs 8 7 0x50646054645360724031435043107685406565a864a85062a6b865b864b8 box5375_4_gram5_run0_eq (box5375_4_gram5_run8_eq)

def box5375_4_gram5 : Tree 12 := .close 15 0x50646054645360724031435043107685406565a864a85062a6b865b864b8
private theorem box5375_4_gram5_checked : box5375_4_gram5.checkToFrom row5375Orientation.signs (fun _ => false) box5375_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box5375_4_gram5_run (by decide +kernel)

def box5375_4_gram3 : Tree 12 := .split 2 0x65b8b5a7 6 8 (-158702531986861) box5375_4_gram4 box5375_4_gram5
private theorem box5375_4_gram3_checked : box5375_4_gram3.checkToFrom row5375Orientation.signs (fun _ => false) box5375_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box5375_4_gram3_run box5375_4_gram3_left_eq box5375_4_gram3_right_eq box5375_4_gram4_checked box5375_4_gram5_checked

def box5375_4_gram1 : Tree 12 := .split 9 0xa687b37676b376206032321083b6b37676b3 10 11 (-104443885639363) box5375_4_gram2 box5375_4_gram3
private theorem box5375_4_gram1_checked : box5375_4_gram1.checkToFrom row5375Orientation.signs (fun _ => false) box5375_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box5375_4_gram1_run box5375_4_gram1_left_eq box5375_4_gram1_right_eq box5375_4_gram2_checked box5375_4_gram3_checked

private def box5375_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_4_gram0_right.bind (run row5375Orientation.signs 8 0x6572b37676b37620b3767163603221307620321076b36032326121303210326121303210326121303210b376326121303210))).map Grid.toRows)
private def box5375_4_gram6_run0 : Option (Grid 12) := box5375_4_gram6_run0Rows.map Grid.ofRows
private theorem box5375_4_gram6_run0_eq : (box5375_4_gram0_right.bind (run row5375Orientation.signs 8 0x6572b37676b37620b3767163603221307620321076b36032326121303210326121303210326121303210b376326121303210)) = box5375_4_gram6_run0 := by decide +kernel

private def box5375_4_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_4_gram6_run0.bind (run row5375Orientation.signs 8 0x6572b37676b37620b3767163603221307620321076b3603232612130321032612130))).map Grid.toRows)
private def box5375_4_gram6_run8 : Option (Grid 12) := box5375_4_gram6_run8Rows.map Grid.ofRows
private theorem box5375_4_gram6_run8_eq : (box5375_4_gram6_run0.bind (run row5375Orientation.signs 8 0x6572b37676b37620b3767163603221307620321076b3603232612130321032612130)) = box5375_4_gram6_run8 := by decide +kernel

private def box5375_4_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_4_gram6_run8.bind (run row5375Orientation.signs 8 0x6572b37676b37620b3767163603221307620))).map Grid.toRows)
private def box5375_4_gram6_run16 : Option (Grid 12) := box5375_4_gram6_run16Rows.map Grid.ofRows
private theorem box5375_4_gram6_run16_eq : (box5375_4_gram6_run8.bind (run row5375Orientation.signs 8 0x6572b37676b37620b3767163603221307620)) = box5375_4_gram6_run16 := by decide +kernel

private def box5375_4_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_4_gram6_run16.bind (run row5375Orientation.signs 1 0x6572))).map Grid.toRows)
private def box5375_4_gram6_run24 : Option (Grid 12) := box5375_4_gram6_run24Rows.map Grid.ofRows
private theorem box5375_4_gram6_run24_eq : (box5375_4_gram6_run16.bind (run row5375Orientation.signs 1 0x6572)) = box5375_4_gram6_run24 := by decide +kernel

private theorem box5375_4_gram6_run : box5375_4_gram0_right.bind (run row5375Orientation.signs 25 0x6572b37676b37620b3767163603221307620321076b36032326121303210326121303210326121303210b376326121303210) = box5375_4_gram6_run24 :=
  run_from_eq row5375Orientation.signs 8 17 0x6572b37676b37620b3767163603221307620321076b36032326121303210326121303210326121303210b376326121303210 box5375_4_gram6_run0_eq (run_from_eq row5375Orientation.signs 8 9 0x6572b37676b37620b3767163603221307620321076b3603232612130321032612130 box5375_4_gram6_run8_eq (run_from_eq row5375Orientation.signs 8 1 0x6572b37676b37620b3767163603221307620 box5375_4_gram6_run16_eq (box5375_4_gram6_run24_eq)))

private def box5375_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_4_gram6_run24 0 0 10 11 (-104443885639363) false).map Grid.toRows)
private def box5375_4_gram6_left : Option (Grid 12) := box5375_4_gram6_leftRows.map Grid.ofRows
private theorem box5375_4_gram6_left_eq : splitChild? row5375Orientation.signs box5375_4_gram6_run24 0 0 10 11 (-104443885639363) false = box5375_4_gram6_left := by decide +kernel

private def box5375_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_4_gram6_run24 0 0 10 11 (-104443885639363) true).map Grid.toRows)
private def box5375_4_gram6_right : Option (Grid 12) := box5375_4_gram6_rightRows.map Grid.ofRows
private theorem box5375_4_gram6_right_eq : splitChild? row5375Orientation.signs box5375_4_gram6_run24 0 0 10 11 (-104443885639363) true = box5375_4_gram6_right := by decide +kernel

private def box5375_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_4_gram6_left.bind (run row5375Orientation.signs 8 0x5143437243525142425132414310421074a854a8438742a5518481744031a4b974a854a843b574a5ba84a4b9b4a9b5a8b4a8))).map Grid.toRows)
private def box5375_4_gram7_run0 : Option (Grid 12) := box5375_4_gram7_run0Rows.map Grid.ofRows
private theorem box5375_4_gram7_run0_eq : (box5375_4_gram6_left.bind (run row5375Orientation.signs 8 0x5143437243525142425132414310421074a854a8438742a5518481744031a4b974a854a843b574a5ba84a4b9b4a9b5a8b4a8)) = box5375_4_gram7_run0 := by decide +kernel

private def box5375_4_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_4_gram7_run0.bind (run row5375Orientation.signs 8 0x5143437243525142425132414310421074a854a8438742a5518481744031a4b974a8))).map Grid.toRows)
private def box5375_4_gram7_run8 : Option (Grid 12) := box5375_4_gram7_run8Rows.map Grid.ofRows
private theorem box5375_4_gram7_run8_eq : (box5375_4_gram7_run0.bind (run row5375Orientation.signs 8 0x5143437243525142425132414310421074a854a8438742a5518481744031a4b974a8)) = box5375_4_gram7_run8 := by decide +kernel

private def box5375_4_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_4_gram7_run8.bind (run row5375Orientation.signs 8 0x5143437243525142425132414310421074a8))).map Grid.toRows)
private def box5375_4_gram7_run16 : Option (Grid 12) := box5375_4_gram7_run16Rows.map Grid.ofRows
private theorem box5375_4_gram7_run16_eq : (box5375_4_gram7_run8.bind (run row5375Orientation.signs 8 0x5143437243525142425132414310421074a8)) = box5375_4_gram7_run16 := by decide +kernel

private def box5375_4_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_4_gram7_run16.bind (run row5375Orientation.signs 1 0x5143))).map Grid.toRows)
private def box5375_4_gram7_run24 : Option (Grid 12) := box5375_4_gram7_run24Rows.map Grid.ofRows
private theorem box5375_4_gram7_run24_eq : (box5375_4_gram7_run16.bind (run row5375Orientation.signs 1 0x5143)) = box5375_4_gram7_run24 := by decide +kernel

private theorem box5375_4_gram7_run : box5375_4_gram6_left.bind (run row5375Orientation.signs 25 0x5143437243525142425132414310421074a854a8438742a5518481744031a4b974a854a843b574a5ba84a4b9b4a9b5a8b4a8) = box5375_4_gram7_run24 :=
  run_from_eq row5375Orientation.signs 8 17 0x5143437243525142425132414310421074a854a8438742a5518481744031a4b974a854a843b574a5ba84a4b9b4a9b5a8b4a8 box5375_4_gram7_run0_eq (run_from_eq row5375Orientation.signs 8 9 0x5143437243525142425132414310421074a854a8438742a5518481744031a4b974a8 box5375_4_gram7_run8_eq (run_from_eq row5375Orientation.signs 8 1 0x5143437243525142425132414310421074a8 box5375_4_gram7_run16_eq (box5375_4_gram7_run24_eq)))

def box5375_4_gram7 : Tree 12 := .close 25 0x5143437243525142425132414310421074a854a8438742a5518481744031a4b974a854a843b574a5ba84a4b9b4a9b5a8b4a8
private theorem box5375_4_gram7_checked : box5375_4_gram7.checkToFrom row5375Orientation.signs (fun _ => false) box5375_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box5375_4_gram7_run (by decide +kernel)

private theorem box5375_4_gram8_run : box5375_4_gram6_right.bind (run row5375Orientation.signs 0 0x0) = box5375_4_gram6_right :=
  run_from_zero row5375Orientation.signs 0 box5375_4_gram6_right

private def box5375_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_4_gram6_right 0 0 6 8 (-64837470614227) false).map Grid.toRows)
private def box5375_4_gram8_left : Option (Grid 12) := box5375_4_gram8_leftRows.map Grid.ofRows
private theorem box5375_4_gram8_left_eq : splitChild? row5375Orientation.signs box5375_4_gram6_right 0 0 6 8 (-64837470614227) false = box5375_4_gram8_left := by decide +kernel

private def box5375_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_4_gram6_right 0 0 6 8 (-64837470614227) true).map Grid.toRows)
private def box5375_4_gram8_right : Option (Grid 12) := box5375_4_gram8_rightRows.map Grid.ofRows
private theorem box5375_4_gram8_right_eq : splitChild? row5375Orientation.signs box5375_4_gram6_right 0 0 6 8 (-64837470614227) true = box5375_4_gram8_right := by decide +kernel

private theorem box5375_4_gram9_run : box5375_4_gram8_left.bind (run row5375Orientation.signs 0 0x0) = box5375_4_gram8_left :=
  run_from_zero row5375Orientation.signs 0 box5375_4_gram8_left

private def box5375_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_4_gram8_left 0 0 10 11 (-61174412783637) false).map Grid.toRows)
private def box5375_4_gram9_left : Option (Grid 12) := box5375_4_gram9_leftRows.map Grid.ofRows
private theorem box5375_4_gram9_left_eq : splitChild? row5375Orientation.signs box5375_4_gram8_left 0 0 10 11 (-61174412783637) false = box5375_4_gram9_left := by decide +kernel

private def box5375_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_4_gram8_left 0 0 10 11 (-61174412783637) true).map Grid.toRows)
private def box5375_4_gram9_right : Option (Grid 12) := box5375_4_gram9_rightRows.map Grid.ofRows
private theorem box5375_4_gram9_right_eq : splitChild? row5375Orientation.signs box5375_4_gram8_left 0 0 10 11 (-61174412783637) true = box5375_4_gram9_right := by decide +kernel

private def box5375_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_4_gram9_left.bind (run row5375Orientation.signs 8 0x518771858175518781a6a17371535130a6b8a685a1545162506265b8b5a8a6b7a3b7b5a7a4b9b7a8b4a8))).map Grid.toRows)
private def box5375_4_gram10_run0 : Option (Grid 12) := box5375_4_gram10_run0Rows.map Grid.ofRows
private theorem box5375_4_gram10_run0_eq : (box5375_4_gram9_left.bind (run row5375Orientation.signs 8 0x518771858175518781a6a17371535130a6b8a685a1545162506265b8b5a8a6b7a3b7b5a7a4b9b7a8b4a8)) = box5375_4_gram10_run0 := by decide +kernel

private def box5375_4_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_4_gram10_run0.bind (run row5375Orientation.signs 8 0x518771858175518781a6a17371535130a6b8a685a15451625062))).map Grid.toRows)
private def box5375_4_gram10_run8 : Option (Grid 12) := box5375_4_gram10_run8Rows.map Grid.ofRows
private theorem box5375_4_gram10_run8_eq : (box5375_4_gram10_run0.bind (run row5375Orientation.signs 8 0x518771858175518781a6a17371535130a6b8a685a15451625062)) = box5375_4_gram10_run8 := by decide +kernel

private def box5375_4_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_4_gram10_run8.bind (run row5375Orientation.signs 5 0x518771858175518781a6))).map Grid.toRows)
private def box5375_4_gram10_run16 : Option (Grid 12) := box5375_4_gram10_run16Rows.map Grid.ofRows
private theorem box5375_4_gram10_run16_eq : (box5375_4_gram10_run8.bind (run row5375Orientation.signs 5 0x518771858175518781a6)) = box5375_4_gram10_run16 := by decide +kernel

private theorem box5375_4_gram10_run : box5375_4_gram9_left.bind (run row5375Orientation.signs 21 0x518771858175518781a6a17371535130a6b8a685a1545162506265b8b5a8a6b7a3b7b5a7a4b9b7a8b4a8) = box5375_4_gram10_run16 :=
  run_from_eq row5375Orientation.signs 8 13 0x518771858175518781a6a17371535130a6b8a685a1545162506265b8b5a8a6b7a3b7b5a7a4b9b7a8b4a8 box5375_4_gram10_run0_eq (run_from_eq row5375Orientation.signs 8 5 0x518771858175518781a6a17371535130a6b8a685a15451625062 box5375_4_gram10_run8_eq (box5375_4_gram10_run16_eq))

def box5375_4_gram10 : Tree 12 := .close 21 0x518771858175518781a6a17371535130a6b8a685a1545162506265b8b5a8a6b7a3b7b5a7a4b9b7a8b4a8
private theorem box5375_4_gram10_checked : box5375_4_gram10.checkToFrom row5375Orientation.signs (fun _ => false) box5375_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box5375_4_gram10_run (by decide +kernel)

private def box5375_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_4_gram9_right.bind (run row5375Orientation.signs 8 0x437074504350431054b8b49540755062605265b8b5a8b5a7))).map Grid.toRows)
private def box5375_4_gram11_run0 : Option (Grid 12) := box5375_4_gram11_run0Rows.map Grid.ofRows
private theorem box5375_4_gram11_run0_eq : (box5375_4_gram9_right.bind (run row5375Orientation.signs 8 0x437074504350431054b8b49540755062605265b8b5a8b5a7)) = box5375_4_gram11_run0 := by decide +kernel

private def box5375_4_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_4_gram11_run0.bind (run row5375Orientation.signs 4 0x4370745043504310))).map Grid.toRows)
private def box5375_4_gram11_run8 : Option (Grid 12) := box5375_4_gram11_run8Rows.map Grid.ofRows
private theorem box5375_4_gram11_run8_eq : (box5375_4_gram11_run0.bind (run row5375Orientation.signs 4 0x4370745043504310)) = box5375_4_gram11_run8 := by decide +kernel

private theorem box5375_4_gram11_run : box5375_4_gram9_right.bind (run row5375Orientation.signs 12 0x437074504350431054b8b49540755062605265b8b5a8b5a7) = box5375_4_gram11_run8 :=
  run_from_eq row5375Orientation.signs 8 4 0x437074504350431054b8b49540755062605265b8b5a8b5a7 box5375_4_gram11_run0_eq (box5375_4_gram11_run8_eq)

def box5375_4_gram11 : Tree 12 := .close 12 0x437074504350431054b8b49540755062605265b8b5a8b5a7
private theorem box5375_4_gram11_checked : box5375_4_gram11.checkToFrom row5375Orientation.signs (fun _ => false) box5375_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box5375_4_gram11_run (by decide +kernel)

def box5375_4_gram9 : Tree 12 := .split 0 0x0 10 11 (-61174412783637) box5375_4_gram10 box5375_4_gram11
private theorem box5375_4_gram9_checked : box5375_4_gram9.checkToFrom row5375Orientation.signs (fun _ => false) box5375_4_gram8_left = true :=
  Tree.checkToFrom_split_eq box5375_4_gram9_run box5375_4_gram9_left_eq box5375_4_gram9_right_eq box5375_4_gram10_checked box5375_4_gram11_checked

private def box5375_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_4_gram8_right.bind (run row5375Orientation.signs 1 0x8261))).map Grid.toRows)
private def box5375_4_gram12_run0 : Option (Grid 12) := box5375_4_gram12_run0Rows.map Grid.ofRows
private theorem box5375_4_gram12_run0_eq : (box5375_4_gram8_right.bind (run row5375Orientation.signs 1 0x8261)) = box5375_4_gram12_run0 := by decide +kernel

private theorem box5375_4_gram12_run : box5375_4_gram8_right.bind (run row5375Orientation.signs 1 0x8261) = box5375_4_gram12_run0 :=
  box5375_4_gram12_run0_eq

private def box5375_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_4_gram12_run0 0 0 10 11 (-61174412783637) false).map Grid.toRows)
private def box5375_4_gram12_left : Option (Grid 12) := box5375_4_gram12_leftRows.map Grid.ofRows
private theorem box5375_4_gram12_left_eq : splitChild? row5375Orientation.signs box5375_4_gram12_run0 0 0 10 11 (-61174412783637) false = box5375_4_gram12_left := by decide +kernel

private def box5375_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_4_gram12_run0 0 0 10 11 (-61174412783637) true).map Grid.toRows)
private def box5375_4_gram12_right : Option (Grid 12) := box5375_4_gram12_rightRows.map Grid.ofRows
private theorem box5375_4_gram12_right_eq : splitChild? row5375Orientation.signs box5375_4_gram12_run0 0 0 10 11 (-61174412783637) true = box5375_4_gram12_right := by decide +kernel

private def box5375_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_4_gram12_left.bind (run row5375Orientation.signs 5 0xb5a8b5a7a4b9b7a8b4a8))).map Grid.toRows)
private def box5375_4_gram13_run0 : Option (Grid 12) := box5375_4_gram13_run0Rows.map Grid.ofRows
private theorem box5375_4_gram13_run0_eq : (box5375_4_gram12_left.bind (run row5375Orientation.signs 5 0xb5a8b5a7a4b9b7a8b4a8)) = box5375_4_gram13_run0 := by decide +kernel

private theorem box5375_4_gram13_run : box5375_4_gram12_left.bind (run row5375Orientation.signs 5 0xb5a8b5a7a4b9b7a8b4a8) = box5375_4_gram13_run0 :=
  box5375_4_gram13_run0_eq

private def box5375_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_4_gram13_run0 0 0 6 8 (-41371205271069) false).map Grid.toRows)
private def box5375_4_gram13_left : Option (Grid 12) := box5375_4_gram13_leftRows.map Grid.ofRows
private theorem box5375_4_gram13_left_eq : splitChild? row5375Orientation.signs box5375_4_gram13_run0 0 0 6 8 (-41371205271069) false = box5375_4_gram13_left := by decide +kernel

private def box5375_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_4_gram13_run0 0 0 6 8 (-41371205271069) true).map Grid.toRows)
private def box5375_4_gram13_right : Option (Grid 12) := box5375_4_gram13_rightRows.map Grid.ofRows
private theorem box5375_4_gram13_right_eq : splitChild? row5375Orientation.signs box5375_4_gram13_run0 0 0 6 8 (-41371205271069) true = box5375_4_gram13_right := by decide +kernel

private def box5375_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_4_gram13_left.bind (run row5375Orientation.signs 8 0x512050b7b072b062b2858261816282655163506265b8a685))).map Grid.toRows)
private def box5375_4_gram14_run0 : Option (Grid 12) := box5375_4_gram14_run0Rows.map Grid.ofRows
private theorem box5375_4_gram14_run0_eq : (box5375_4_gram13_left.bind (run row5375Orientation.signs 8 0x512050b7b072b062b2858261816282655163506265b8a685)) = box5375_4_gram14_run0 := by decide +kernel

private def box5375_4_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_4_gram14_run0.bind (run row5375Orientation.signs 4 0x512050b7b072b062))).map Grid.toRows)
private def box5375_4_gram14_run8 : Option (Grid 12) := box5375_4_gram14_run8Rows.map Grid.ofRows
private theorem box5375_4_gram14_run8_eq : (box5375_4_gram14_run0.bind (run row5375Orientation.signs 4 0x512050b7b072b062)) = box5375_4_gram14_run8 := by decide +kernel

private theorem box5375_4_gram14_run : box5375_4_gram13_left.bind (run row5375Orientation.signs 12 0x512050b7b072b062b2858261816282655163506265b8a685) = box5375_4_gram14_run8 :=
  run_from_eq row5375Orientation.signs 8 4 0x512050b7b072b062b2858261816282655163506265b8a685 box5375_4_gram14_run0_eq (box5375_4_gram14_run8_eq)

private def box5375_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_4_gram14_run8 0 0 10 11 (-82809149211500) false).map Grid.toRows)
private def box5375_4_gram14_left : Option (Grid 12) := box5375_4_gram14_leftRows.map Grid.ofRows
private theorem box5375_4_gram14_left_eq : splitChild? row5375Orientation.signs box5375_4_gram14_run8 0 0 10 11 (-82809149211500) false = box5375_4_gram14_left := by decide +kernel

private def box5375_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_4_gram14_run8 0 0 10 11 (-82809149211500) true).map Grid.toRows)
private def box5375_4_gram14_right : Option (Grid 12) := box5375_4_gram14_rightRows.map Grid.ofRows
private theorem box5375_4_gram14_right_eq : splitChild? row5375Orientation.signs box5375_4_gram14_run8 0 0 10 11 (-82809149211500) true = box5375_4_gram14_right := by decide +kernel

private def box5375_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_4_gram14_left.bind (run row5375Orientation.signs 8 0x61546473514242515120431042b876a8b4a874a864a850b740b574a5a4b9a6b865b864b8b5a8b4a8))).map Grid.toRows)
private def box5375_4_gram15_run0 : Option (Grid 12) := box5375_4_gram15_run0Rows.map Grid.ofRows
private theorem box5375_4_gram15_run0_eq : (box5375_4_gram14_left.bind (run row5375Orientation.signs 8 0x61546473514242515120431042b876a8b4a874a864a850b740b574a5a4b9a6b865b864b8b5a8b4a8)) = box5375_4_gram15_run0 := by decide +kernel

private def box5375_4_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_4_gram15_run0.bind (run row5375Orientation.signs 8 0x61546473514242515120431042b876a8b4a874a864a850b7))).map Grid.toRows)
private def box5375_4_gram15_run8 : Option (Grid 12) := box5375_4_gram15_run8Rows.map Grid.ofRows
private theorem box5375_4_gram15_run8_eq : (box5375_4_gram15_run0.bind (run row5375Orientation.signs 8 0x61546473514242515120431042b876a8b4a874a864a850b7)) = box5375_4_gram15_run8 := by decide +kernel

private def box5375_4_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_4_gram15_run8.bind (run row5375Orientation.signs 4 0x6154647351424251))).map Grid.toRows)
private def box5375_4_gram15_run16 : Option (Grid 12) := box5375_4_gram15_run16Rows.map Grid.ofRows
private theorem box5375_4_gram15_run16_eq : (box5375_4_gram15_run8.bind (run row5375Orientation.signs 4 0x6154647351424251)) = box5375_4_gram15_run16 := by decide +kernel

private theorem box5375_4_gram15_run : box5375_4_gram14_left.bind (run row5375Orientation.signs 20 0x61546473514242515120431042b876a8b4a874a864a850b740b574a5a4b9a6b865b864b8b5a8b4a8) = box5375_4_gram15_run16 :=
  run_from_eq row5375Orientation.signs 8 12 0x61546473514242515120431042b876a8b4a874a864a850b740b574a5a4b9a6b865b864b8b5a8b4a8 box5375_4_gram15_run0_eq (run_from_eq row5375Orientation.signs 8 4 0x61546473514242515120431042b876a8b4a874a864a850b7 box5375_4_gram15_run8_eq (box5375_4_gram15_run16_eq))

def box5375_4_gram15 : Tree 12 := .close 20 0x61546473514242515120431042b876a8b4a874a864a850b740b574a5a4b9a6b865b864b8b5a8b4a8
private theorem box5375_4_gram15_checked : box5375_4_gram15.checkToFrom row5375Orientation.signs (fun _ => false) box5375_4_gram14_left = true :=
  Tree.checkToFrom_close_eq box5375_4_gram15_run (by decide +kernel)

private def box5375_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_4_gram14_right.bind (run row5375Orientation.signs 8 0xa186a154a17371535162a6b865b854b8b5a8a3b7))).map Grid.toRows)
private def box5375_4_gram16_run0 : Option (Grid 12) := box5375_4_gram16_run0Rows.map Grid.ofRows
private theorem box5375_4_gram16_run0_eq : (box5375_4_gram14_right.bind (run row5375Orientation.signs 8 0xa186a154a17371535162a6b865b854b8b5a8a3b7)) = box5375_4_gram16_run0 := by decide +kernel

private def box5375_4_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_4_gram16_run0.bind (run row5375Orientation.signs 2 0xa186a154))).map Grid.toRows)
private def box5375_4_gram16_run8 : Option (Grid 12) := box5375_4_gram16_run8Rows.map Grid.ofRows
private theorem box5375_4_gram16_run8_eq : (box5375_4_gram16_run0.bind (run row5375Orientation.signs 2 0xa186a154)) = box5375_4_gram16_run8 := by decide +kernel

private theorem box5375_4_gram16_run : box5375_4_gram14_right.bind (run row5375Orientation.signs 10 0xa186a154a17371535162a6b865b854b8b5a8a3b7) = box5375_4_gram16_run8 :=
  run_from_eq row5375Orientation.signs 8 2 0xa186a154a17371535162a6b865b854b8b5a8a3b7 box5375_4_gram16_run0_eq (box5375_4_gram16_run8_eq)

def box5375_4_gram16 : Tree 12 := .close 10 0xa186a154a17371535162a6b865b854b8b5a8a3b7
private theorem box5375_4_gram16_checked : box5375_4_gram16.checkToFrom row5375Orientation.signs (fun _ => false) box5375_4_gram14_right = true :=
  Tree.checkToFrom_close_eq box5375_4_gram16_run (by decide +kernel)

def box5375_4_gram14 : Tree 12 := .split 12 0x512050b7b072b062b2858261816282655163506265b8a685 10 11 (-82809149211500) box5375_4_gram15 box5375_4_gram16
private theorem box5375_4_gram14_checked : box5375_4_gram14.checkToFrom row5375Orientation.signs (fun _ => false) box5375_4_gram13_left = true :=
  Tree.checkToFrom_split_eq box5375_4_gram14_run box5375_4_gram14_left_eq box5375_4_gram14_right_eq box5375_4_gram15_checked box5375_4_gram16_checked

private def box5375_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_4_gram13_right.bind (run row5375Orientation.signs 8 0xb15451b3b45351b2b372b162b3525142b532b26142512130321032b7b376b184b16281622130512042b876a832b750b7a687b37676858265b072b062a6b865b8b286b186a6858261))).map Grid.toRows)
private def box5375_4_gram17_run0 : Option (Grid 12) := box5375_4_gram17_run0Rows.map Grid.ofRows
private theorem box5375_4_gram17_run0_eq : (box5375_4_gram13_right.bind (run row5375Orientation.signs 8 0xb15451b3b45351b2b372b162b3525142b532b26142512130321032b7b376b184b16281622130512042b876a832b750b7a687b37676858265b072b062a6b865b8b286b186a6858261)) = box5375_4_gram17_run0 := by decide +kernel

private def box5375_4_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_4_gram17_run0.bind (run row5375Orientation.signs 8 0xb15451b3b45351b2b372b162b3525142b532b26142512130321032b7b376b184b16281622130512042b876a832b750b7a687b37676858265))).map Grid.toRows)
private def box5375_4_gram17_run8 : Option (Grid 12) := box5375_4_gram17_run8Rows.map Grid.ofRows
private theorem box5375_4_gram17_run8_eq : (box5375_4_gram17_run0.bind (run row5375Orientation.signs 8 0xb15451b3b45351b2b372b162b3525142b532b26142512130321032b7b376b184b16281622130512042b876a832b750b7a687b37676858265)) = box5375_4_gram17_run8 := by decide +kernel

private def box5375_4_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_4_gram17_run8.bind (run row5375Orientation.signs 8 0xb15451b3b45351b2b372b162b3525142b532b26142512130321032b7b376b184b162816221305120))).map Grid.toRows)
private def box5375_4_gram17_run16 : Option (Grid 12) := box5375_4_gram17_run16Rows.map Grid.ofRows
private theorem box5375_4_gram17_run16_eq : (box5375_4_gram17_run8.bind (run row5375Orientation.signs 8 0xb15451b3b45351b2b372b162b3525142b532b26142512130321032b7b376b184b162816221305120)) = box5375_4_gram17_run16 := by decide +kernel

private def box5375_4_gram17_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_4_gram17_run16.bind (run row5375Orientation.signs 8 0xb15451b3b45351b2b372b162b3525142b532b26142512130))).map Grid.toRows)
private def box5375_4_gram17_run24 : Option (Grid 12) := box5375_4_gram17_run24Rows.map Grid.ofRows
private theorem box5375_4_gram17_run24_eq : (box5375_4_gram17_run16.bind (run row5375Orientation.signs 8 0xb15451b3b45351b2b372b162b3525142b532b26142512130)) = box5375_4_gram17_run24 := by decide +kernel

private def box5375_4_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_4_gram17_run24.bind (run row5375Orientation.signs 4 0xb15451b3b45351b2))).map Grid.toRows)
private def box5375_4_gram17_run32 : Option (Grid 12) := box5375_4_gram17_run32Rows.map Grid.ofRows
private theorem box5375_4_gram17_run32_eq : (box5375_4_gram17_run24.bind (run row5375Orientation.signs 4 0xb15451b3b45351b2)) = box5375_4_gram17_run32 := by decide +kernel

private theorem box5375_4_gram17_run : box5375_4_gram13_right.bind (run row5375Orientation.signs 36 0xb15451b3b45351b2b372b162b3525142b532b26142512130321032b7b376b184b16281622130512042b876a832b750b7a687b37676858265b072b062a6b865b8b286b186a6858261) = box5375_4_gram17_run32 :=
  run_from_eq row5375Orientation.signs 8 28 0xb15451b3b45351b2b372b162b3525142b532b26142512130321032b7b376b184b16281622130512042b876a832b750b7a687b37676858265b072b062a6b865b8b286b186a6858261 box5375_4_gram17_run0_eq (run_from_eq row5375Orientation.signs 8 20 0xb15451b3b45351b2b372b162b3525142b532b26142512130321032b7b376b184b16281622130512042b876a832b750b7a687b37676858265 box5375_4_gram17_run8_eq (run_from_eq row5375Orientation.signs 8 12 0xb15451b3b45351b2b372b162b3525142b532b26142512130321032b7b376b184b162816221305120 box5375_4_gram17_run16_eq (run_from_eq row5375Orientation.signs 8 4 0xb15451b3b45351b2b372b162b3525142b532b26142512130 box5375_4_gram17_run24_eq (box5375_4_gram17_run32_eq))))

def box5375_4_gram17 : Tree 12 := .close 36 0xb15451b3b45351b2b372b162b3525142b532b26142512130321032b7b376b184b16281622130512042b876a832b750b7a687b37676858265b072b062a6b865b8b286b186a6858261
private theorem box5375_4_gram17_checked : box5375_4_gram17.checkToFrom row5375Orientation.signs (fun _ => false) box5375_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box5375_4_gram17_run (by decide +kernel)

def box5375_4_gram13 : Tree 12 := .split 5 0xb5a8b5a7a4b9b7a8b4a8 6 8 (-41371205271069) box5375_4_gram14 box5375_4_gram17
private theorem box5375_4_gram13_checked : box5375_4_gram13.checkToFrom row5375Orientation.signs (fun _ => false) box5375_4_gram12_left = true :=
  Tree.checkToFrom_split_eq box5375_4_gram13_run box5375_4_gram13_left_eq box5375_4_gram13_right_eq box5375_4_gram14_checked box5375_4_gram17_checked

private def box5375_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_4_gram12_right.bind (run row5375Orientation.signs 8 0x312021b6b184816282b5b495b285b5a8b5a7))).map Grid.toRows)
private def box5375_4_gram18_run0 : Option (Grid 12) := box5375_4_gram18_run0Rows.map Grid.ofRows
private theorem box5375_4_gram18_run0_eq : (box5375_4_gram12_right.bind (run row5375Orientation.signs 8 0x312021b6b184816282b5b495b285b5a8b5a7)) = box5375_4_gram18_run0 := by decide +kernel

private def box5375_4_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_4_gram18_run0.bind (run row5375Orientation.signs 1 0x3120))).map Grid.toRows)
private def box5375_4_gram18_run8 : Option (Grid 12) := box5375_4_gram18_run8Rows.map Grid.ofRows
private theorem box5375_4_gram18_run8_eq : (box5375_4_gram18_run0.bind (run row5375Orientation.signs 1 0x3120)) = box5375_4_gram18_run8 := by decide +kernel

private theorem box5375_4_gram18_run : box5375_4_gram12_right.bind (run row5375Orientation.signs 9 0x312021b6b184816282b5b495b285b5a8b5a7) = box5375_4_gram18_run8 :=
  run_from_eq row5375Orientation.signs 8 1 0x312021b6b184816282b5b495b285b5a8b5a7 box5375_4_gram18_run0_eq (box5375_4_gram18_run8_eq)

def box5375_4_gram18 : Tree 12 := .close 9 0x312021b6b184816282b5b495b285b5a8b5a7
private theorem box5375_4_gram18_checked : box5375_4_gram18.checkToFrom row5375Orientation.signs (fun _ => false) box5375_4_gram12_right = true :=
  Tree.checkToFrom_close_eq box5375_4_gram18_run (by decide +kernel)

def box5375_4_gram12 : Tree 12 := .split 1 0x8261 10 11 (-61174412783637) box5375_4_gram13 box5375_4_gram18
private theorem box5375_4_gram12_checked : box5375_4_gram12.checkToFrom row5375Orientation.signs (fun _ => false) box5375_4_gram8_right = true :=
  Tree.checkToFrom_split_eq box5375_4_gram12_run box5375_4_gram12_left_eq box5375_4_gram12_right_eq box5375_4_gram13_checked box5375_4_gram18_checked

def box5375_4_gram8 : Tree 12 := .split 0 0x0 6 8 (-64837470614227) box5375_4_gram9 box5375_4_gram12
private theorem box5375_4_gram8_checked : box5375_4_gram8.checkToFrom row5375Orientation.signs (fun _ => false) box5375_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box5375_4_gram8_run box5375_4_gram8_left_eq box5375_4_gram8_right_eq box5375_4_gram9_checked box5375_4_gram12_checked

def box5375_4_gram6 : Tree 12 := .split 25 0x6572b37676b37620b3767163603221307620321076b36032326121303210326121303210326121303210b376326121303210 10 11 (-104443885639363) box5375_4_gram7 box5375_4_gram8
private theorem box5375_4_gram6_checked : box5375_4_gram6.checkToFrom row5375Orientation.signs (fun _ => false) box5375_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box5375_4_gram6_run box5375_4_gram6_left_eq box5375_4_gram6_right_eq box5375_4_gram7_checked box5375_4_gram8_checked

def box5375_4_gram0 : Tree 12 := .split 20 0x326121303210326121303210326121303210326121303210b4a874a8ba8751633261403121305120 6 8 (-111770001300544) box5375_4_gram1 box5375_4_gram6
private theorem box5375_4_gram0_checked : box5375_4_gram0.checkToFrom row5375Orientation.signs (fun _ => false) box5375_4_start = true :=
  Tree.checkToFrom_split_eq box5375_4_gram0_run box5375_4_gram0_left_eq box5375_4_gram0_right_eq box5375_4_gram1_checked box5375_4_gram6_checked

def box5375_4 : CoherenceTree 12 := .box box5375_4_gram0

theorem box5375_4_checked : box5375_4.withAngles row5375Pattern row5375Orientation.signs row5375Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5375Pattern) (s := row5375Orientation.signs) (cuts := row5375Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box5375_4_gram0)
    box5375_4_start_eq box5375_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
