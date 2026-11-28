module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5091Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5091Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5091 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5091_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5091Pattern row5091Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box5091_4_start : Option (Grid 12) := box5091_4_startRows.map Grid.ofRows
private theorem box5091_4_start_eq : (some (angleStart row5091Pattern row5091Cuts (205265626766245, 205635062673177))) = box5091_4_start := by decide +kernel

private def box5091_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_4_start.bind (run row5091Orientation.signs 8 0x3261213032103261213065b23261403121303210b5a9748351634381326121303210))).map Grid.toRows)
private def box5091_4_gram0_run0 : Option (Grid 12) := box5091_4_gram0_run0Rows.map Grid.ofRows
private theorem box5091_4_gram0_run0_eq : (box5091_4_start.bind (run row5091Orientation.signs 8 0x3261213032103261213065b23261403121303210b5a9748351634381326121303210)) = box5091_4_gram0_run0 := by decide +kernel

private def box5091_4_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_4_gram0_run0.bind (run row5091Orientation.signs 8 0x3261213032103261213065b2326140312130))).map Grid.toRows)
private def box5091_4_gram0_run8 : Option (Grid 12) := box5091_4_gram0_run8Rows.map Grid.ofRows
private theorem box5091_4_gram0_run8_eq : (box5091_4_gram0_run0.bind (run row5091Orientation.signs 8 0x3261213032103261213065b2326140312130)) = box5091_4_gram0_run8 := by decide +kernel

private def box5091_4_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_4_gram0_run8.bind (run row5091Orientation.signs 1 0x3261))).map Grid.toRows)
private def box5091_4_gram0_run16 : Option (Grid 12) := box5091_4_gram0_run16Rows.map Grid.ofRows
private theorem box5091_4_gram0_run16_eq : (box5091_4_gram0_run8.bind (run row5091Orientation.signs 1 0x3261)) = box5091_4_gram0_run16 := by decide +kernel

private theorem box5091_4_gram0_run : box5091_4_start.bind (run row5091Orientation.signs 17 0x3261213032103261213065b23261403121303210b5a9748351634381326121303210) = box5091_4_gram0_run16 :=
  run_from_eq row5091Orientation.signs 8 9 0x3261213032103261213065b23261403121303210b5a9748351634381326121303210 box5091_4_gram0_run0_eq (run_from_eq row5091Orientation.signs 8 1 0x3261213032103261213065b2326140312130 box5091_4_gram0_run8_eq (box5091_4_gram0_run16_eq))

private def box5091_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_4_gram0_run16 0 0 5 6 (103887390030451) false).map Grid.toRows)
private def box5091_4_gram0_left : Option (Grid 12) := box5091_4_gram0_leftRows.map Grid.ofRows
private theorem box5091_4_gram0_left_eq : splitChild? row5091Orientation.signs box5091_4_gram0_run16 0 0 5 6 (103887390030451) false = box5091_4_gram0_left := by decide +kernel

private def box5091_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_4_gram0_run16 0 0 5 6 (103887390030451) true).map Grid.toRows)
private def box5091_4_gram0_right : Option (Grid 12) := box5091_4_gram0_rightRows.map Grid.ofRows
private theorem box5091_4_gram0_right_eq : splitChild? row5091Orientation.signs box5091_4_gram0_run16 0 0 5 6 (103887390030451) true = box5091_4_gram0_right := by decide +kernel

private def box5091_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_4_gram0_left.bind (run row5091Orientation.signs 8 0x76206032321021303210326121303210326121303210326121303210))).map Grid.toRows)
private def box5091_4_gram1_run0 : Option (Grid 12) := box5091_4_gram1_run0Rows.map Grid.ofRows
private theorem box5091_4_gram1_run0_eq : (box5091_4_gram0_left.bind (run row5091Orientation.signs 8 0x76206032321021303210326121303210326121303210326121303210)) = box5091_4_gram1_run0 := by decide +kernel

private def box5091_4_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_4_gram1_run0.bind (run row5091Orientation.signs 6 0x762060323210213032103261))).map Grid.toRows)
private def box5091_4_gram1_run8 : Option (Grid 12) := box5091_4_gram1_run8Rows.map Grid.ofRows
private theorem box5091_4_gram1_run8_eq : (box5091_4_gram1_run0.bind (run row5091Orientation.signs 6 0x762060323210213032103261)) = box5091_4_gram1_run8 := by decide +kernel

private theorem box5091_4_gram1_run : box5091_4_gram0_left.bind (run row5091Orientation.signs 14 0x76206032321021303210326121303210326121303210326121303210) = box5091_4_gram1_run8 :=
  run_from_eq row5091Orientation.signs 8 6 0x76206032321021303210326121303210326121303210326121303210 box5091_4_gram1_run0_eq (box5091_4_gram1_run8_eq)

private def box5091_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_4_gram1_run8 0 0 6 7 (112904882962558) false).map Grid.toRows)
private def box5091_4_gram1_left : Option (Grid 12) := box5091_4_gram1_leftRows.map Grid.ofRows
private theorem box5091_4_gram1_left_eq : splitChild? row5091Orientation.signs box5091_4_gram1_run8 0 0 6 7 (112904882962558) false = box5091_4_gram1_left := by decide +kernel

private def box5091_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_4_gram1_run8 0 0 6 7 (112904882962558) true).map Grid.toRows)
private def box5091_4_gram1_right : Option (Grid 12) := box5091_4_gram1_rightRows.map Grid.ofRows
private theorem box5091_4_gram1_right_eq : splitChild? row5091Orientation.signs box5091_4_gram1_run8 0 0 6 7 (112904882962558) true = box5091_4_gram1_right := by decide +kernel

private def box5091_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_4_gram1_left.bind (run row5091Orientation.signs 8 0x71327231713021737162706260323210213032b7b3766072))).map Grid.toRows)
private def box5091_4_gram2_run0 : Option (Grid 12) := box5091_4_gram2_run0Rows.map Grid.ofRows
private theorem box5091_4_gram2_run0_eq : (box5091_4_gram1_left.bind (run row5091Orientation.signs 8 0x71327231713021737162706260323210213032b7b3766072)) = box5091_4_gram2_run0 := by decide +kernel

private def box5091_4_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_4_gram2_run0.bind (run row5091Orientation.signs 4 0x7132723171302173))).map Grid.toRows)
private def box5091_4_gram2_run8 : Option (Grid 12) := box5091_4_gram2_run8Rows.map Grid.ofRows
private theorem box5091_4_gram2_run8_eq : (box5091_4_gram2_run0.bind (run row5091Orientation.signs 4 0x7132723171302173)) = box5091_4_gram2_run8 := by decide +kernel

private theorem box5091_4_gram2_run : box5091_4_gram1_left.bind (run row5091Orientation.signs 12 0x71327231713021737162706260323210213032b7b3766072) = box5091_4_gram2_run8 :=
  run_from_eq row5091Orientation.signs 8 4 0x71327231713021737162706260323210213032b7b3766072 box5091_4_gram2_run0_eq (box5091_4_gram2_run8_eq)

def box5091_4_gram2 : Tree 12 := .close 12 0x71327231713021737162706260323210213032b7b3766072
private theorem box5091_4_gram2_checked : box5091_4_gram2.checkToFrom row5091Orientation.signs (fun _ => false) box5091_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box5091_4_gram2_run (by decide +kernel)

private def box5091_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_4_gram1_right.bind (run row5091Orientation.signs 3 0xb3a7a387a675))).map Grid.toRows)
private def box5091_4_gram3_run0 : Option (Grid 12) := box5091_4_gram3_run0Rows.map Grid.ofRows
private theorem box5091_4_gram3_run0_eq : (box5091_4_gram1_right.bind (run row5091Orientation.signs 3 0xb3a7a387a675)) = box5091_4_gram3_run0 := by decide +kernel

private theorem box5091_4_gram3_run : box5091_4_gram1_right.bind (run row5091Orientation.signs 3 0xb3a7a387a675) = box5091_4_gram3_run0 :=
  box5091_4_gram3_run0_eq

private def box5091_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_4_gram3_run0 0 0 5 6 (60896164979180) false).map Grid.toRows)
private def box5091_4_gram3_left : Option (Grid 12) := box5091_4_gram3_leftRows.map Grid.ofRows
private theorem box5091_4_gram3_left_eq : splitChild? row5091Orientation.signs box5091_4_gram3_run0 0 0 5 6 (60896164979180) false = box5091_4_gram3_left := by decide +kernel

private def box5091_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_4_gram3_run0 0 0 5 6 (60896164979180) true).map Grid.toRows)
private def box5091_4_gram3_right : Option (Grid 12) := box5091_4_gram3_rightRows.map Grid.ofRows
private theorem box5091_4_gram3_right_eq : splitChild? row5091Orientation.signs box5091_4_gram3_run0 0 0 5 6 (60896164979180) true = box5091_4_gram3_right := by decide +kernel

private def box5091_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_4_gram3_left.bind (run row5091Orientation.signs 4 0x93b776a597655063))).map Grid.toRows)
private def box5091_4_gram4_run0 : Option (Grid 12) := box5091_4_gram4_run0Rows.map Grid.ofRows
private theorem box5091_4_gram4_run0_eq : (box5091_4_gram3_left.bind (run row5091Orientation.signs 4 0x93b776a597655063)) = box5091_4_gram4_run0 := by decide +kernel

private theorem box5091_4_gram4_run : box5091_4_gram3_left.bind (run row5091Orientation.signs 4 0x93b776a597655063) = box5091_4_gram4_run0 :=
  box5091_4_gram4_run0_eq

private def box5091_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_4_gram4_run0 0 0 6 7 (143270738283408) false).map Grid.toRows)
private def box5091_4_gram4_left : Option (Grid 12) := box5091_4_gram4_leftRows.map Grid.ofRows
private theorem box5091_4_gram4_left_eq : splitChild? row5091Orientation.signs box5091_4_gram4_run0 0 0 6 7 (143270738283408) false = box5091_4_gram4_left := by decide +kernel

private def box5091_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_4_gram4_run0 0 0 6 7 (143270738283408) true).map Grid.toRows)
private def box5091_4_gram4_right : Option (Grid 12) := box5091_4_gram4_rightRows.map Grid.ofRows
private theorem box5091_4_gram4_right_eq : splitChild? row5091Orientation.signs box5091_4_gram4_run0 0 0 6 7 (143270738283408) true = box5091_4_gram4_right := by decide +kernel

private def box5091_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_4_gram4_left.bind (run row5091Orientation.signs 6 0xa052a38787b6a2b3b832b376))).map Grid.toRows)
private def box5091_4_gram5_run0 : Option (Grid 12) := box5091_4_gram5_run0Rows.map Grid.ofRows
private theorem box5091_4_gram5_run0_eq : (box5091_4_gram4_left.bind (run row5091Orientation.signs 6 0xa052a38787b6a2b3b832b376)) = box5091_4_gram5_run0 := by decide +kernel

private theorem box5091_4_gram5_run : box5091_4_gram4_left.bind (run row5091Orientation.signs 6 0xa052a38787b6a2b3b832b376) = box5091_4_gram5_run0 :=
  box5091_4_gram5_run0_eq

private def box5091_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_4_gram5_run0 0 0 5 6 (39400552453545) false).map Grid.toRows)
private def box5091_4_gram5_left : Option (Grid 12) := box5091_4_gram5_leftRows.map Grid.ofRows
private theorem box5091_4_gram5_left_eq : splitChild? row5091Orientation.signs box5091_4_gram5_run0 0 0 5 6 (39400552453545) false = box5091_4_gram5_left := by decide +kernel

private def box5091_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_4_gram5_run0 0 0 5 6 (39400552453545) true).map Grid.toRows)
private def box5091_4_gram5_right : Option (Grid 12) := box5091_4_gram5_rightRows.map Grid.ofRows
private theorem box5091_4_gram5_right_eq : splitChild? row5091Orientation.signs box5091_4_gram5_run0 0 0 5 6 (39400552453545) true = box5091_4_gram5_right := by decide +kernel

private def box5091_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_4_gram5_left.bind (run row5091Orientation.signs 1 0xb563))).map Grid.toRows)
private def box5091_4_gram6_run0 : Option (Grid 12) := box5091_4_gram6_run0Rows.map Grid.ofRows
private theorem box5091_4_gram6_run0_eq : (box5091_4_gram5_left.bind (run row5091Orientation.signs 1 0xb563)) = box5091_4_gram6_run0 := by decide +kernel

private theorem box5091_4_gram6_run : box5091_4_gram5_left.bind (run row5091Orientation.signs 1 0xb563) = box5091_4_gram6_run0 :=
  box5091_4_gram6_run0_eq

private def box5091_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_4_gram6_run0 0 0 6 7 (128087810622983) false).map Grid.toRows)
private def box5091_4_gram6_left : Option (Grid 12) := box5091_4_gram6_leftRows.map Grid.ofRows
private theorem box5091_4_gram6_left_eq : splitChild? row5091Orientation.signs box5091_4_gram6_run0 0 0 6 7 (128087810622983) false = box5091_4_gram6_left := by decide +kernel

private def box5091_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_4_gram6_run0 0 0 6 7 (128087810622983) true).map Grid.toRows)
private def box5091_4_gram6_right : Option (Grid 12) := box5091_4_gram6_rightRows.map Grid.ofRows
private theorem box5091_4_gram6_right_eq : splitChild? row5091Orientation.signs box5091_4_gram6_run0 0 0 6 7 (128087810622983) true = box5091_4_gram6_right := by decide +kernel

private def box5091_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_4_gram6_left.bind (run row5091Orientation.signs 8 0x605260325032321053b73276213032b7b576b376))).map Grid.toRows)
private def box5091_4_gram7_run0 : Option (Grid 12) := box5091_4_gram7_run0Rows.map Grid.ofRows
private theorem box5091_4_gram7_run0_eq : (box5091_4_gram6_left.bind (run row5091Orientation.signs 8 0x605260325032321053b73276213032b7b576b376)) = box5091_4_gram7_run0 := by decide +kernel

private def box5091_4_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_4_gram7_run0.bind (run row5091Orientation.signs 2 0x60526032))).map Grid.toRows)
private def box5091_4_gram7_run8 : Option (Grid 12) := box5091_4_gram7_run8Rows.map Grid.ofRows
private theorem box5091_4_gram7_run8_eq : (box5091_4_gram7_run0.bind (run row5091Orientation.signs 2 0x60526032)) = box5091_4_gram7_run8 := by decide +kernel

private theorem box5091_4_gram7_run : box5091_4_gram6_left.bind (run row5091Orientation.signs 10 0x605260325032321053b73276213032b7b576b376) = box5091_4_gram7_run8 :=
  run_from_eq row5091Orientation.signs 8 2 0x605260325032321053b73276213032b7b576b376 box5091_4_gram7_run0_eq (box5091_4_gram7_run8_eq)

def box5091_4_gram7 : Tree 12 := .close 10 0x605260325032321053b73276213032b7b576b376
private theorem box5091_4_gram7_checked : box5091_4_gram7.checkToFrom row5091Orientation.signs (fun _ => false) box5091_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box5091_4_gram7_run (by decide +kernel)

private def box5091_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_4_gram6_right.bind (run row5091Orientation.signs 8 0x87538372536287328532321053b783b632b6b28672a58765b563a2538253b83285322130321053b785a7a38787b683b632b6b2868276a2b3b832213032b6b876b5768576b376))).map Grid.toRows)
private def box5091_4_gram8_run0 : Option (Grid 12) := box5091_4_gram8_run0Rows.map Grid.ofRows
private theorem box5091_4_gram8_run0_eq : (box5091_4_gram6_right.bind (run row5091Orientation.signs 8 0x87538372536287328532321053b783b632b6b28672a58765b563a2538253b83285322130321053b785a7a38787b683b632b6b2868276a2b3b832213032b6b876b5768576b376)) = box5091_4_gram8_run0 := by decide +kernel

private def box5091_4_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_4_gram8_run0.bind (run row5091Orientation.signs 8 0x87538372536287328532321053b783b632b6b28672a58765b563a2538253b83285322130321053b785a7a38787b683b632b6b2868276))).map Grid.toRows)
private def box5091_4_gram8_run8 : Option (Grid 12) := box5091_4_gram8_run8Rows.map Grid.ofRows
private theorem box5091_4_gram8_run8_eq : (box5091_4_gram8_run0.bind (run row5091Orientation.signs 8 0x87538372536287328532321053b783b632b6b28672a58765b563a2538253b83285322130321053b785a7a38787b683b632b6b2868276)) = box5091_4_gram8_run8 := by decide +kernel

private def box5091_4_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_4_gram8_run8.bind (run row5091Orientation.signs 8 0x87538372536287328532321053b783b632b6b28672a58765b563a2538253b832853221303210))).map Grid.toRows)
private def box5091_4_gram8_run16 : Option (Grid 12) := box5091_4_gram8_run16Rows.map Grid.ofRows
private theorem box5091_4_gram8_run16_eq : (box5091_4_gram8_run8.bind (run row5091Orientation.signs 8 0x87538372536287328532321053b783b632b6b28672a58765b563a2538253b832853221303210)) = box5091_4_gram8_run16 := by decide +kernel

private def box5091_4_gram8_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_4_gram8_run16.bind (run row5091Orientation.signs 8 0x87538372536287328532321053b783b632b6b28672a5))).map Grid.toRows)
private def box5091_4_gram8_run24 : Option (Grid 12) := box5091_4_gram8_run24Rows.map Grid.ofRows
private theorem box5091_4_gram8_run24_eq : (box5091_4_gram8_run16.bind (run row5091Orientation.signs 8 0x87538372536287328532321053b783b632b6b28672a5)) = box5091_4_gram8_run24 := by decide +kernel

private def box5091_4_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_4_gram8_run24.bind (run row5091Orientation.signs 3 0x875383725362))).map Grid.toRows)
private def box5091_4_gram8_run32 : Option (Grid 12) := box5091_4_gram8_run32Rows.map Grid.ofRows
private theorem box5091_4_gram8_run32_eq : (box5091_4_gram8_run24.bind (run row5091Orientation.signs 3 0x875383725362)) = box5091_4_gram8_run32 := by decide +kernel

private theorem box5091_4_gram8_run : box5091_4_gram6_right.bind (run row5091Orientation.signs 35 0x87538372536287328532321053b783b632b6b28672a58765b563a2538253b83285322130321053b785a7a38787b683b632b6b2868276a2b3b832213032b6b876b5768576b376) = box5091_4_gram8_run32 :=
  run_from_eq row5091Orientation.signs 8 27 0x87538372536287328532321053b783b632b6b28672a58765b563a2538253b83285322130321053b785a7a38787b683b632b6b2868276a2b3b832213032b6b876b5768576b376 box5091_4_gram8_run0_eq (run_from_eq row5091Orientation.signs 8 19 0x87538372536287328532321053b783b632b6b28672a58765b563a2538253b83285322130321053b785a7a38787b683b632b6b2868276 box5091_4_gram8_run8_eq (run_from_eq row5091Orientation.signs 8 11 0x87538372536287328532321053b783b632b6b28672a58765b563a2538253b832853221303210 box5091_4_gram8_run16_eq (run_from_eq row5091Orientation.signs 8 3 0x87538372536287328532321053b783b632b6b28672a5 box5091_4_gram8_run24_eq (box5091_4_gram8_run32_eq))))

def box5091_4_gram8 : Tree 12 := .close 35 0x87538372536287328532321053b783b632b6b28672a58765b563a2538253b83285322130321053b785a7a38787b683b632b6b2868276a2b3b832213032b6b876b5768576b376
private theorem box5091_4_gram8_checked : box5091_4_gram8.checkToFrom row5091Orientation.signs (fun _ => false) box5091_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box5091_4_gram8_run (by decide +kernel)

def box5091_4_gram6 : Tree 12 := .split 1 0xb563 6 7 (128087810622983) box5091_4_gram7 box5091_4_gram8
private theorem box5091_4_gram6_checked : box5091_4_gram6.checkToFrom row5091Orientation.signs (fun _ => false) box5091_4_gram5_left = true :=
  Tree.checkToFrom_split_eq box5091_4_gram6_run box5091_4_gram6_left_eq box5091_4_gram6_right_eq box5091_4_gram7_checked box5091_4_gram8_checked

private def box5091_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_4_gram5_right.bind (run row5091Orientation.signs 8 0x70a5a075a065a0737063506350626052))).map Grid.toRows)
private def box5091_4_gram9_run0 : Option (Grid 12) := box5091_4_gram9_run0Rows.map Grid.ofRows
private theorem box5091_4_gram9_run0_eq : (box5091_4_gram5_right.bind (run row5091Orientation.signs 8 0x70a5a075a065a0737063506350626052)) = box5091_4_gram9_run0 := by decide +kernel

private theorem box5091_4_gram9_run : box5091_4_gram5_right.bind (run row5091Orientation.signs 8 0x70a5a075a065a0737063506350626052) = box5091_4_gram9_run0 :=
  box5091_4_gram9_run0_eq

def box5091_4_gram9 : Tree 12 := .close 8 0x70a5a075a065a0737063506350626052
private theorem box5091_4_gram9_checked : box5091_4_gram9.checkToFrom row5091Orientation.signs (fun _ => false) box5091_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box5091_4_gram9_run (by decide +kernel)

def box5091_4_gram5 : Tree 12 := .split 6 0xa052a38787b6a2b3b832b376 5 6 (39400552453545) box5091_4_gram6 box5091_4_gram9
private theorem box5091_4_gram5_checked : box5091_4_gram5.checkToFrom row5091Orientation.signs (fun _ => false) box5091_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box5091_4_gram5_run box5091_4_gram5_left_eq box5091_4_gram5_right_eq box5091_4_gram6_checked box5091_4_gram9_checked

private def box5091_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_4_gram4_right.bind (run row5091Orientation.signs 8 0x9254549354839283428398438372873285329341432142702130321093baa38753874287328787a591848172b3628532713240314321427021304310321042a853a732874087b28687a572a5a265a2b3a48380728062b83285322130a3b785a7a38732b6b8768576b3768276a675746570638762))).map Grid.toRows)
private def box5091_4_gram10_run0 : Option (Grid 12) := box5091_4_gram10_run0Rows.map Grid.ofRows
private theorem box5091_4_gram10_run0_eq : (box5091_4_gram4_right.bind (run row5091Orientation.signs 8 0x9254549354839283428398438372873285329341432142702130321093baa38753874287328787a591848172b3628532713240314321427021304310321042a853a732874087b28687a572a5a265a2b3a48380728062b83285322130a3b785a7a38732b6b8768576b3768276a675746570638762)) = box5091_4_gram10_run0 := by decide +kernel

private def box5091_4_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_4_gram10_run0.bind (run row5091Orientation.signs 8 0x9254549354839283428398438372873285329341432142702130321093baa38753874287328787a591848172b3628532713240314321427021304310321042a853a732874087b28687a572a5a265a2b3a48380728062b83285322130a3b785a7a38732b6))).map Grid.toRows)
private def box5091_4_gram10_run8 : Option (Grid 12) := box5091_4_gram10_run8Rows.map Grid.ofRows
private theorem box5091_4_gram10_run8_eq : (box5091_4_gram10_run0.bind (run row5091Orientation.signs 8 0x9254549354839283428398438372873285329341432142702130321093baa38753874287328787a591848172b3628532713240314321427021304310321042a853a732874087b28687a572a5a265a2b3a48380728062b83285322130a3b785a7a38732b6)) = box5091_4_gram10_run8 := by decide +kernel

private def box5091_4_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_4_gram10_run8.bind (run row5091Orientation.signs 8 0x9254549354839283428398438372873285329341432142702130321093baa38753874287328787a591848172b3628532713240314321427021304310321042a853a732874087b28687a572a5a265a2b3a4838072))).map Grid.toRows)
private def box5091_4_gram10_run16 : Option (Grid 12) := box5091_4_gram10_run16Rows.map Grid.ofRows
private theorem box5091_4_gram10_run16_eq : (box5091_4_gram10_run8.bind (run row5091Orientation.signs 8 0x9254549354839283428398438372873285329341432142702130321093baa38753874287328787a591848172b3628532713240314321427021304310321042a853a732874087b28687a572a5a265a2b3a4838072)) = box5091_4_gram10_run16 := by decide +kernel

private def box5091_4_gram10_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_4_gram10_run16.bind (run row5091Orientation.signs 8 0x9254549354839283428398438372873285329341432142702130321093baa38753874287328787a591848172b3628532713240314321427021304310321042a853a73287))).map Grid.toRows)
private def box5091_4_gram10_run24 : Option (Grid 12) := box5091_4_gram10_run24Rows.map Grid.ofRows
private theorem box5091_4_gram10_run24_eq : (box5091_4_gram10_run16.bind (run row5091Orientation.signs 8 0x9254549354839283428398438372873285329341432142702130321093baa38753874287328787a591848172b3628532713240314321427021304310321042a853a73287)) = box5091_4_gram10_run24 := by decide +kernel

private def box5091_4_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_4_gram10_run24.bind (run row5091Orientation.signs 8 0x9254549354839283428398438372873285329341432142702130321093baa38753874287328787a591848172b362853271324031))).map Grid.toRows)
private def box5091_4_gram10_run32 : Option (Grid 12) := box5091_4_gram10_run32Rows.map Grid.ofRows
private theorem box5091_4_gram10_run32_eq : (box5091_4_gram10_run24.bind (run row5091Orientation.signs 8 0x9254549354839283428398438372873285329341432142702130321093baa38753874287328787a591848172b362853271324031)) = box5091_4_gram10_run32 := by decide +kernel

private def box5091_4_gram10_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_4_gram10_run32.bind (run row5091Orientation.signs 8 0x9254549354839283428398438372873285329341432142702130321093baa38753874287))).map Grid.toRows)
private def box5091_4_gram10_run40 : Option (Grid 12) := box5091_4_gram10_run40Rows.map Grid.ofRows
private theorem box5091_4_gram10_run40_eq : (box5091_4_gram10_run32.bind (run row5091Orientation.signs 8 0x9254549354839283428398438372873285329341432142702130321093baa38753874287)) = box5091_4_gram10_run40 := by decide +kernel

private def box5091_4_gram10_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_4_gram10_run40.bind (run row5091Orientation.signs 8 0x9254549354839283428398438372873285329341))).map Grid.toRows)
private def box5091_4_gram10_run48 : Option (Grid 12) := box5091_4_gram10_run48Rows.map Grid.ofRows
private theorem box5091_4_gram10_run48_eq : (box5091_4_gram10_run40.bind (run row5091Orientation.signs 8 0x9254549354839283428398438372873285329341)) = box5091_4_gram10_run48 := by decide +kernel

private def box5091_4_gram10_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_4_gram10_run48.bind (run row5091Orientation.signs 2 0x92545493))).map Grid.toRows)
private def box5091_4_gram10_run56 : Option (Grid 12) := box5091_4_gram10_run56Rows.map Grid.ofRows
private theorem box5091_4_gram10_run56_eq : (box5091_4_gram10_run48.bind (run row5091Orientation.signs 2 0x92545493)) = box5091_4_gram10_run56 := by decide +kernel

private theorem box5091_4_gram10_run : box5091_4_gram4_right.bind (run row5091Orientation.signs 58 0x9254549354839283428398438372873285329341432142702130321093baa38753874287328787a591848172b3628532713240314321427021304310321042a853a732874087b28687a572a5a265a2b3a48380728062b83285322130a3b785a7a38732b6b8768576b3768276a675746570638762) = box5091_4_gram10_run56 :=
  run_from_eq row5091Orientation.signs 8 50 0x9254549354839283428398438372873285329341432142702130321093baa38753874287328787a591848172b3628532713240314321427021304310321042a853a732874087b28687a572a5a265a2b3a48380728062b83285322130a3b785a7a38732b6b8768576b3768276a675746570638762 box5091_4_gram10_run0_eq (run_from_eq row5091Orientation.signs 8 42 0x9254549354839283428398438372873285329341432142702130321093baa38753874287328787a591848172b3628532713240314321427021304310321042a853a732874087b28687a572a5a265a2b3a48380728062b83285322130a3b785a7a38732b6 box5091_4_gram10_run8_eq (run_from_eq row5091Orientation.signs 8 34 0x9254549354839283428398438372873285329341432142702130321093baa38753874287328787a591848172b3628532713240314321427021304310321042a853a732874087b28687a572a5a265a2b3a4838072 box5091_4_gram10_run16_eq (run_from_eq row5091Orientation.signs 8 26 0x9254549354839283428398438372873285329341432142702130321093baa38753874287328787a591848172b3628532713240314321427021304310321042a853a73287 box5091_4_gram10_run24_eq (run_from_eq row5091Orientation.signs 8 18 0x9254549354839283428398438372873285329341432142702130321093baa38753874287328787a591848172b362853271324031 box5091_4_gram10_run32_eq (run_from_eq row5091Orientation.signs 8 10 0x9254549354839283428398438372873285329341432142702130321093baa38753874287 box5091_4_gram10_run40_eq (run_from_eq row5091Orientation.signs 8 2 0x9254549354839283428398438372873285329341 box5091_4_gram10_run48_eq (box5091_4_gram10_run56_eq)))))))

def box5091_4_gram10 : Tree 12 := .close 58 0x9254549354839283428398438372873285329341432142702130321093baa38753874287328787a591848172b3628532713240314321427021304310321042a853a732874087b28687a572a5a265a2b3a48380728062b83285322130a3b785a7a38732b6b8768576b3768276a675746570638762
private theorem box5091_4_gram10_checked : box5091_4_gram10.checkToFrom row5091Orientation.signs (fun _ => false) box5091_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box5091_4_gram10_run (by decide +kernel)

def box5091_4_gram4 : Tree 12 := .split 4 0x93b776a597655063 6 7 (143270738283408) box5091_4_gram5 box5091_4_gram10
private theorem box5091_4_gram4_checked : box5091_4_gram4.checkToFrom row5091Orientation.signs (fun _ => false) box5091_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box5091_4_gram4_run box5091_4_gram4_left_eq box5091_4_gram4_right_eq box5091_4_gram5_checked box5091_4_gram10_checked

private def box5091_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_4_gram3_right.bind (run row5091Orientation.signs 8 0xba20a0b7b0a7b07676a5a075a265a0735073b0637063765360535062))).map Grid.toRows)
private def box5091_4_gram11_run0 : Option (Grid 12) := box5091_4_gram11_run0Rows.map Grid.ofRows
private theorem box5091_4_gram11_run0_eq : (box5091_4_gram3_right.bind (run row5091Orientation.signs 8 0xba20a0b7b0a7b07676a5a075a265a0735073b0637063765360535062)) = box5091_4_gram11_run0 := by decide +kernel

private def box5091_4_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_4_gram11_run0.bind (run row5091Orientation.signs 6 0xba20a0b7b0a7b07676a5a075))).map Grid.toRows)
private def box5091_4_gram11_run8 : Option (Grid 12) := box5091_4_gram11_run8Rows.map Grid.ofRows
private theorem box5091_4_gram11_run8_eq : (box5091_4_gram11_run0.bind (run row5091Orientation.signs 6 0xba20a0b7b0a7b07676a5a075)) = box5091_4_gram11_run8 := by decide +kernel

private theorem box5091_4_gram11_run : box5091_4_gram3_right.bind (run row5091Orientation.signs 14 0xba20a0b7b0a7b07676a5a075a265a0735073b0637063765360535062) = box5091_4_gram11_run8 :=
  run_from_eq row5091Orientation.signs 8 6 0xba20a0b7b0a7b07676a5a075a265a0735073b0637063765360535062 box5091_4_gram11_run0_eq (box5091_4_gram11_run8_eq)

def box5091_4_gram11 : Tree 12 := .close 14 0xba20a0b7b0a7b07676a5a075a265a0735073b0637063765360535062
private theorem box5091_4_gram11_checked : box5091_4_gram11.checkToFrom row5091Orientation.signs (fun _ => false) box5091_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box5091_4_gram11_run (by decide +kernel)

def box5091_4_gram3 : Tree 12 := .split 3 0xb3a7a387a675 5 6 (60896164979180) box5091_4_gram4 box5091_4_gram11
private theorem box5091_4_gram3_checked : box5091_4_gram3.checkToFrom row5091Orientation.signs (fun _ => false) box5091_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box5091_4_gram3_run box5091_4_gram3_left_eq box5091_4_gram3_right_eq box5091_4_gram4_checked box5091_4_gram11_checked

def box5091_4_gram1 : Tree 12 := .split 14 0x76206032321021303210326121303210326121303210326121303210 6 7 (112904882962558) box5091_4_gram2 box5091_4_gram3
private theorem box5091_4_gram1_checked : box5091_4_gram1.checkToFrom row5091Orientation.signs (fun _ => false) box5091_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box5091_4_gram1_run box5091_4_gram1_left_eq box5091_4_gram1_right_eq box5091_4_gram2_checked box5091_4_gram3_checked

private def box5091_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_4_gram0_right.bind (run row5091Orientation.signs 8 0x2041423140314350425021305410321032b7b365516250626032))).map Grid.toRows)
private def box5091_4_gram12_run0 : Option (Grid 12) := box5091_4_gram12_run0Rows.map Grid.ofRows
private theorem box5091_4_gram12_run0_eq : (box5091_4_gram0_right.bind (run row5091Orientation.signs 8 0x2041423140314350425021305410321032b7b365516250626032)) = box5091_4_gram12_run0 := by decide +kernel

private def box5091_4_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_4_gram12_run0.bind (run row5091Orientation.signs 5 0x20414231403143504250))).map Grid.toRows)
private def box5091_4_gram12_run8 : Option (Grid 12) := box5091_4_gram12_run8Rows.map Grid.ofRows
private theorem box5091_4_gram12_run8_eq : (box5091_4_gram12_run0.bind (run row5091Orientation.signs 5 0x20414231403143504250)) = box5091_4_gram12_run8 := by decide +kernel

private theorem box5091_4_gram12_run : box5091_4_gram0_right.bind (run row5091Orientation.signs 13 0x2041423140314350425021305410321032b7b365516250626032) = box5091_4_gram12_run8 :=
  run_from_eq row5091Orientation.signs 8 5 0x2041423140314350425021305410321032b7b365516250626032 box5091_4_gram12_run0_eq (box5091_4_gram12_run8_eq)

def box5091_4_gram12 : Tree 12 := .close 13 0x2041423140314350425021305410321032b7b365516250626032
private theorem box5091_4_gram12_checked : box5091_4_gram12.checkToFrom row5091Orientation.signs (fun _ => false) box5091_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box5091_4_gram12_run (by decide +kernel)

def box5091_4_gram0 : Tree 12 := .split 17 0x3261213032103261213065b23261403121303210b5a9748351634381326121303210 5 6 (103887390030451) box5091_4_gram1 box5091_4_gram12
private theorem box5091_4_gram0_checked : box5091_4_gram0.checkToFrom row5091Orientation.signs (fun _ => false) box5091_4_start = true :=
  Tree.checkToFrom_split_eq box5091_4_gram0_run box5091_4_gram0_left_eq box5091_4_gram0_right_eq box5091_4_gram1_checked box5091_4_gram12_checked

def box5091_4 : CoherenceTree 12 := .box box5091_4_gram0

theorem box5091_4_checked : box5091_4.withAngles row5091Pattern row5091Orientation.signs row5091Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5091Pattern) (s := row5091Orientation.signs) (cuts := row5091Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box5091_4_gram0)
    box5091_4_start_eq box5091_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
