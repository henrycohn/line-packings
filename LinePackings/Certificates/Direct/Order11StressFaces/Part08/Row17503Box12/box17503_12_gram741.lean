module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_12_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram740_left.bind (run row17503Orientation.signs 8 0x90414031431091a44031a9804310a0719041403191a4a983438170818731))).map Grid.toRows)
private def box17503_12_gram741_run0 : Option (Grid 11) := box17503_12_gram741_run0Rows.map Grid.ofRows
private theorem box17503_12_gram741_run0_eq : (box17503_12_gram740_left.bind (run row17503Orientation.signs 8 0x90414031431091a44031a9804310a0719041403191a4a983438170818731)) = box17503_12_gram741_run0 := by decide +kernel

private def box17503_12_gram741_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram741_run0.bind (run row17503Orientation.signs 7 0x90414031431091a44031a9804310))).map Grid.toRows)
private def box17503_12_gram741_run8 : Option (Grid 11) := box17503_12_gram741_run8Rows.map Grid.ofRows
private theorem box17503_12_gram741_run8_eq : (box17503_12_gram741_run0.bind (run row17503Orientation.signs 7 0x90414031431091a44031a9804310)) = box17503_12_gram741_run8 := by decide +kernel

private theorem box17503_12_gram741_run : box17503_12_gram740_left.bind (run row17503Orientation.signs 15 0x90414031431091a44031a9804310a0719041403191a4a983438170818731) = box17503_12_gram741_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x90414031431091a44031a9804310a0719041403191a4a983438170818731 box17503_12_gram741_run0_eq (box17503_12_gram741_run8_eq)

private def box17503_12_gram741_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram741_run8 0 0 1 10 (174951694146125) false).map Grid.toRows)
private def box17503_12_gram741_left : Option (Grid 11) := box17503_12_gram741_leftRows.map Grid.ofRows
private theorem box17503_12_gram741_left_eq : splitChild? row17503Orientation.signs box17503_12_gram741_run8 0 0 1 10 (174951694146125) false = box17503_12_gram741_left := by decide +kernel

private def box17503_12_gram741_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram741_run8 0 0 1 10 (174951694146125) true).map Grid.toRows)
private def box17503_12_gram741_right : Option (Grid 11) := box17503_12_gram741_rightRows.map Grid.ofRows
private theorem box17503_12_gram741_right_eq : splitChild? row17503Orientation.signs box17503_12_gram741_run8 0 0 1 10 (174951694146125) true = box17503_12_gram741_right := by decide +kernel

private def box17503_12_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram741_left.bind (run row17503Orientation.signs 8 0x43104031431040314310a07140314310))).map Grid.toRows)
private def box17503_12_gram742_run0 : Option (Grid 11) := box17503_12_gram742_run0Rows.map Grid.ofRows
private theorem box17503_12_gram742_run0_eq : (box17503_12_gram741_left.bind (run row17503Orientation.signs 8 0x43104031431040314310a07140314310)) = box17503_12_gram742_run0 := by decide +kernel

private theorem box17503_12_gram742_run : box17503_12_gram741_left.bind (run row17503Orientation.signs 8 0x43104031431040314310a07140314310) = box17503_12_gram742_run0 :=
  box17503_12_gram742_run0_eq

private def box17503_12_gram742_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram742_run0 0 0 8 10 (-125243122861796) false).map Grid.toRows)
private def box17503_12_gram742_left : Option (Grid 11) := box17503_12_gram742_leftRows.map Grid.ofRows
private theorem box17503_12_gram742_left_eq : splitChild? row17503Orientation.signs box17503_12_gram742_run0 0 0 8 10 (-125243122861796) false = box17503_12_gram742_left := by decide +kernel

private def box17503_12_gram742_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram742_run0 0 0 8 10 (-125243122861796) true).map Grid.toRows)
private def box17503_12_gram742_right : Option (Grid 11) := box17503_12_gram742_rightRows.map Grid.ofRows
private theorem box17503_12_gram742_right_eq : splitChild? row17503Orientation.signs box17503_12_gram742_run0 0 0 8 10 (-125243122861796) true = box17503_12_gram742_right := by decide +kernel

private def box17503_12_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram742_left.bind (run row17503Orientation.signs 8 0x91a46194a980908182a5a28591a4a980))).map Grid.toRows)
private def box17503_12_gram743_run0 : Option (Grid 11) := box17503_12_gram743_run0Rows.map Grid.ofRows
private theorem box17503_12_gram743_run0_eq : (box17503_12_gram742_left.bind (run row17503Orientation.signs 8 0x91a46194a980908182a5a28591a4a980)) = box17503_12_gram743_run0 := by decide +kernel

private theorem box17503_12_gram743_run : box17503_12_gram742_left.bind (run row17503Orientation.signs 8 0x91a46194a980908182a5a28591a4a980) = box17503_12_gram743_run0 :=
  box17503_12_gram743_run0_eq

private def box17503_12_gram743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram743_run0 0 0 1 8 (30886702029658) false).map Grid.toRows)
private def box17503_12_gram743_left : Option (Grid 11) := box17503_12_gram743_leftRows.map Grid.ofRows
private theorem box17503_12_gram743_left_eq : splitChild? row17503Orientation.signs box17503_12_gram743_run0 0 0 1 8 (30886702029658) false = box17503_12_gram743_left := by decide +kernel

private def box17503_12_gram743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram743_run0 0 0 1 8 (30886702029658) true).map Grid.toRows)
private def box17503_12_gram743_right : Option (Grid 11) := box17503_12_gram743_rightRows.map Grid.ofRows
private theorem box17503_12_gram743_right_eq : splitChild? row17503Orientation.signs box17503_12_gram743_run0 0 0 1 8 (30886702029658) true = box17503_12_gram743_right := by decide +kernel

private def box17503_12_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram743_left.bind (run row17503Orientation.signs 8 0x80434381408180418431403184a043104381a081408180418431))).map Grid.toRows)
private def box17503_12_gram744_run0 : Option (Grid 11) := box17503_12_gram744_run0Rows.map Grid.ofRows
private theorem box17503_12_gram744_run0_eq : (box17503_12_gram743_left.bind (run row17503Orientation.signs 8 0x80434381408180418431403184a043104381a081408180418431)) = box17503_12_gram744_run0 := by decide +kernel

private def box17503_12_gram744_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram744_run0.bind (run row17503Orientation.signs 5 0x80434381408180418431))).map Grid.toRows)
private def box17503_12_gram744_run8 : Option (Grid 11) := box17503_12_gram744_run8Rows.map Grid.ofRows
private theorem box17503_12_gram744_run8_eq : (box17503_12_gram744_run0.bind (run row17503Orientation.signs 5 0x80434381408180418431)) = box17503_12_gram744_run8 := by decide +kernel

private theorem box17503_12_gram744_run : box17503_12_gram743_left.bind (run row17503Orientation.signs 13 0x80434381408180418431403184a043104381a081408180418431) = box17503_12_gram744_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x80434381408180418431403184a043104381a081408180418431 box17503_12_gram744_run0_eq (box17503_12_gram744_run8_eq)

def box17503_12_gram744 : Tree 11 := .close 13 0x80434381408180418431403184a043104381a081408180418431
private theorem box17503_12_gram744_checked : box17503_12_gram744.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram743_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram744_run (by decide +kernel)

private def box17503_12_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram743_right.bind (run row17503Orientation.signs 8 0xa4204296a28592a082a042a06480a285605240818671927184a082a0a980218050a89781a081908187318031))).map Grid.toRows)
private def box17503_12_gram745_run0 : Option (Grid 11) := box17503_12_gram745_run0Rows.map Grid.ofRows
private theorem box17503_12_gram745_run0_eq : (box17503_12_gram743_right.bind (run row17503Orientation.signs 8 0xa4204296a28592a082a042a06480a285605240818671927184a082a0a980218050a89781a081908187318031)) = box17503_12_gram745_run0 := by decide +kernel

private def box17503_12_gram745_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram745_run0.bind (run row17503Orientation.signs 8 0xa4204296a28592a082a042a06480a285605240818671927184a082a0))).map Grid.toRows)
private def box17503_12_gram745_run8 : Option (Grid 11) := box17503_12_gram745_run8Rows.map Grid.ofRows
private theorem box17503_12_gram745_run8_eq : (box17503_12_gram745_run0.bind (run row17503Orientation.signs 8 0xa4204296a28592a082a042a06480a285605240818671927184a082a0)) = box17503_12_gram745_run8 := by decide +kernel

private def box17503_12_gram745_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram745_run8.bind (run row17503Orientation.signs 6 0xa4204296a28592a082a042a0))).map Grid.toRows)
private def box17503_12_gram745_run16 : Option (Grid 11) := box17503_12_gram745_run16Rows.map Grid.ofRows
private theorem box17503_12_gram745_run16_eq : (box17503_12_gram745_run8.bind (run row17503Orientation.signs 6 0xa4204296a28592a082a042a0)) = box17503_12_gram745_run16 := by decide +kernel

private theorem box17503_12_gram745_run : box17503_12_gram743_right.bind (run row17503Orientation.signs 22 0xa4204296a28592a082a042a06480a285605240818671927184a082a0a980218050a89781a081908187318031) = box17503_12_gram745_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa4204296a28592a082a042a06480a285605240818671927184a082a0a980218050a89781a081908187318031 box17503_12_gram745_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa4204296a28592a082a042a06480a285605240818671927184a082a0 box17503_12_gram745_run8_eq (box17503_12_gram745_run16_eq))

def box17503_12_gram745 : Tree 11 := .close 22 0xa4204296a28592a082a042a06480a285605240818671927184a082a0a980218050a89781a081908187318031
private theorem box17503_12_gram745_checked : box17503_12_gram745.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram743_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram745_run (by decide +kernel)

def box17503_12_gram743 : Tree 11 := .split 8 0x91a46194a980908182a5a28591a4a980 1 8 (30886702029658) box17503_12_gram744 box17503_12_gram745
private theorem box17503_12_gram743_checked : box17503_12_gram743.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram742_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram743_run box17503_12_gram743_left_eq box17503_12_gram743_right_eq box17503_12_gram744_checked box17503_12_gram745_checked

private def box17503_12_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram742_right.bind (run row17503Orientation.signs 8 0xa940a920a2859084906260529271403184a082a0a2502130321050a89184608450a297814381a081408186718041843184a021a04310619440a1a081))).map Grid.toRows)
private def box17503_12_gram746_run0 : Option (Grid 11) := box17503_12_gram746_run0Rows.map Grid.ofRows
private theorem box17503_12_gram746_run0_eq : (box17503_12_gram742_right.bind (run row17503Orientation.signs 8 0xa940a920a2859084906260529271403184a082a0a2502130321050a89184608450a297814381a081408186718041843184a021a04310619440a1a081)) = box17503_12_gram746_run0 := by decide +kernel

private def box17503_12_gram746_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram746_run0.bind (run row17503Orientation.signs 8 0xa940a920a2859084906260529271403184a082a0a2502130321050a89184608450a297814381a08140818671))).map Grid.toRows)
private def box17503_12_gram746_run8 : Option (Grid 11) := box17503_12_gram746_run8Rows.map Grid.ofRows
private theorem box17503_12_gram746_run8_eq : (box17503_12_gram746_run0.bind (run row17503Orientation.signs 8 0xa940a920a2859084906260529271403184a082a0a2502130321050a89184608450a297814381a08140818671)) = box17503_12_gram746_run8 := by decide +kernel

private def box17503_12_gram746_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram746_run8.bind (run row17503Orientation.signs 8 0xa940a920a2859084906260529271403184a082a0a2502130321050a8))).map Grid.toRows)
private def box17503_12_gram746_run16 : Option (Grid 11) := box17503_12_gram746_run16Rows.map Grid.ofRows
private theorem box17503_12_gram746_run16_eq : (box17503_12_gram746_run8.bind (run row17503Orientation.signs 8 0xa940a920a2859084906260529271403184a082a0a2502130321050a8)) = box17503_12_gram746_run16 := by decide +kernel

private def box17503_12_gram746_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram746_run16.bind (run row17503Orientation.signs 6 0xa940a920a285908490626052))).map Grid.toRows)
private def box17503_12_gram746_run24 : Option (Grid 11) := box17503_12_gram746_run24Rows.map Grid.ofRows
private theorem box17503_12_gram746_run24_eq : (box17503_12_gram746_run16.bind (run row17503Orientation.signs 6 0xa940a920a285908490626052)) = box17503_12_gram746_run24 := by decide +kernel

private theorem box17503_12_gram746_run : box17503_12_gram742_right.bind (run row17503Orientation.signs 30 0xa940a920a2859084906260529271403184a082a0a2502130321050a89184608450a297814381a081408186718041843184a021a04310619440a1a081) = box17503_12_gram746_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa940a920a2859084906260529271403184a082a0a2502130321050a89184608450a297814381a081408186718041843184a021a04310619440a1a081 box17503_12_gram746_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa940a920a2859084906260529271403184a082a0a2502130321050a89184608450a297814381a08140818671 box17503_12_gram746_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa940a920a2859084906260529271403184a082a0a2502130321050a8 box17503_12_gram746_run16_eq (box17503_12_gram746_run24_eq)))

def box17503_12_gram746 : Tree 11 := .close 30 0xa940a920a2859084906260529271403184a082a0a2502130321050a89184608450a297814381a081408186718041843184a021a04310619440a1a081
private theorem box17503_12_gram746_checked : box17503_12_gram746.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram742_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram746_run (by decide +kernel)

def box17503_12_gram742 : Tree 11 := .split 8 0x43104031431040314310a07140314310 8 10 (-125243122861796) box17503_12_gram743 box17503_12_gram746
private theorem box17503_12_gram742_checked : box17503_12_gram742.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram741_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram742_run box17503_12_gram742_left_eq box17503_12_gram742_right_eq box17503_12_gram743_checked box17503_12_gram746_checked

private def box17503_12_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram741_right.bind (run row17503Orientation.signs 5 0x807370a4a071a0418431))).map Grid.toRows)
private def box17503_12_gram747_run0 : Option (Grid 11) := box17503_12_gram747_run0Rows.map Grid.ofRows
private theorem box17503_12_gram747_run0_eq : (box17503_12_gram741_right.bind (run row17503Orientation.signs 5 0x807370a4a071a0418431)) = box17503_12_gram747_run0 := by decide +kernel

private theorem box17503_12_gram747_run : box17503_12_gram741_right.bind (run row17503Orientation.signs 5 0x807370a4a071a0418431) = box17503_12_gram747_run0 :=
  box17503_12_gram747_run0_eq

private def box17503_12_gram747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram747_run0 0 0 8 10 (-125243122861796) false).map Grid.toRows)
private def box17503_12_gram747_left : Option (Grid 11) := box17503_12_gram747_leftRows.map Grid.ofRows
private theorem box17503_12_gram747_left_eq : splitChild? row17503Orientation.signs box17503_12_gram747_run0 0 0 8 10 (-125243122861796) false = box17503_12_gram747_left := by decide +kernel

private def box17503_12_gram747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram747_run0 0 0 8 10 (-125243122861796) true).map Grid.toRows)
private def box17503_12_gram747_right : Option (Grid 11) := box17503_12_gram747_rightRows.map Grid.ofRows
private theorem box17503_12_gram747_right_eq : splitChild? row17503Orientation.signs box17503_12_gram747_run0 0 0 8 10 (-125243122861796) true = box17503_12_gram747_right := by decide +kernel

private def box17503_12_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram747_left.bind (run row17503Orientation.signs 8 0x91a4619454a15183a98053a882a5a285))).map Grid.toRows)
private def box17503_12_gram748_run0 : Option (Grid 11) := box17503_12_gram748_run0Rows.map Grid.ofRows
private theorem box17503_12_gram748_run0_eq : (box17503_12_gram747_left.bind (run row17503Orientation.signs 8 0x91a4619454a15183a98053a882a5a285)) = box17503_12_gram748_run0 := by decide +kernel

private theorem box17503_12_gram748_run : box17503_12_gram747_left.bind (run row17503Orientation.signs 8 0x91a4619454a15183a98053a882a5a285) = box17503_12_gram748_run0 :=
  box17503_12_gram748_run0_eq

private def box17503_12_gram748_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram748_run0 0 0 1 8 (30886702029658) false).map Grid.toRows)
private def box17503_12_gram748_left : Option (Grid 11) := box17503_12_gram748_leftRows.map Grid.ofRows
private theorem box17503_12_gram748_left_eq : splitChild? row17503Orientation.signs box17503_12_gram748_run0 0 0 1 8 (30886702029658) false = box17503_12_gram748_left := by decide +kernel

private def box17503_12_gram748_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram748_run0 0 0 1 8 (30886702029658) true).map Grid.toRows)
private def box17503_12_gram748_right : Option (Grid 11) := box17503_12_gram748_rightRows.map Grid.ofRows
private theorem box17503_12_gram748_right_eq : splitChild? row17503Orientation.signs box17503_12_gram748_run0 0 0 1 8 (30886702029658) true = box17503_12_gram748_right := by decide +kernel

private def box17503_12_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram748_left.bind (run row17503Orientation.signs 8 0x54204296508454a3506264819281408186719271a3418041843184a082a042a061802180431053a8608461839781a3814381a08140818671804187318431))).map Grid.toRows)
private def box17503_12_gram749_run0 : Option (Grid 11) := box17503_12_gram749_run0Rows.map Grid.ofRows
private theorem box17503_12_gram749_run0_eq : (box17503_12_gram748_left.bind (run row17503Orientation.signs 8 0x54204296508454a3506264819281408186719271a3418041843184a082a042a061802180431053a8608461839781a3814381a08140818671804187318431)) = box17503_12_gram749_run0 := by decide +kernel

private def box17503_12_gram749_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram749_run0.bind (run row17503Orientation.signs 8 0x54204296508454a3506264819281408186719271a3418041843184a082a042a061802180431053a8608461839781))).map Grid.toRows)
private def box17503_12_gram749_run8 : Option (Grid 11) := box17503_12_gram749_run8Rows.map Grid.ofRows
private theorem box17503_12_gram749_run8_eq : (box17503_12_gram749_run0.bind (run row17503Orientation.signs 8 0x54204296508454a3506264819281408186719271a3418041843184a082a042a061802180431053a8608461839781)) = box17503_12_gram749_run8 := by decide +kernel

private def box17503_12_gram749_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram749_run8.bind (run row17503Orientation.signs 8 0x54204296508454a3506264819281408186719271a3418041843184a082a0))).map Grid.toRows)
private def box17503_12_gram749_run16 : Option (Grid 11) := box17503_12_gram749_run16Rows.map Grid.ofRows
private theorem box17503_12_gram749_run16_eq : (box17503_12_gram749_run8.bind (run row17503Orientation.signs 8 0x54204296508454a3506264819281408186719271a3418041843184a082a0)) = box17503_12_gram749_run16 := by decide +kernel

private def box17503_12_gram749_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram749_run16.bind (run row17503Orientation.signs 7 0x54204296508454a3506264819281))).map Grid.toRows)
private def box17503_12_gram749_run24 : Option (Grid 11) := box17503_12_gram749_run24Rows.map Grid.ofRows
private theorem box17503_12_gram749_run24_eq : (box17503_12_gram749_run16.bind (run row17503Orientation.signs 7 0x54204296508454a3506264819281)) = box17503_12_gram749_run24 := by decide +kernel

private theorem box17503_12_gram749_run : box17503_12_gram748_left.bind (run row17503Orientation.signs 31 0x54204296508454a3506264819281408186719271a3418041843184a082a042a061802180431053a8608461839781a3814381a08140818671804187318431) = box17503_12_gram749_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x54204296508454a3506264819281408186719271a3418041843184a082a042a061802180431053a8608461839781a3814381a08140818671804187318431 box17503_12_gram749_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x54204296508454a3506264819281408186719271a3418041843184a082a042a061802180431053a8608461839781 box17503_12_gram749_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x54204296508454a3506264819281408186719271a3418041843184a082a0 box17503_12_gram749_run16_eq (box17503_12_gram749_run24_eq)))

def box17503_12_gram749 : Tree 11 := .close 31 0x54204296508454a3506264819281408186719271a3418041843184a082a042a061802180431053a8608461839781a3814381a08140818671804187318431
private theorem box17503_12_gram749_checked : box17503_12_gram749.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram748_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram749_run (by decide +kernel)

private def box17503_12_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram748_right.bind (run row17503Orientation.signs 8 0xa2404296a285824064204296608464808671843143106194428140819271843161204310421091a4978140818431a980218043109081408187318031))).map Grid.toRows)
private def box17503_12_gram750_run0 : Option (Grid 11) := box17503_12_gram750_run0Rows.map Grid.ofRows
private theorem box17503_12_gram750_run0_eq : (box17503_12_gram748_right.bind (run row17503Orientation.signs 8 0xa2404296a285824064204296608464808671843143106194428140819271843161204310421091a4978140818431a980218043109081408187318031)) = box17503_12_gram750_run0 := by decide +kernel

private def box17503_12_gram750_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram750_run0.bind (run row17503Orientation.signs 8 0xa2404296a285824064204296608464808671843143106194428140819271843161204310421091a497814081))).map Grid.toRows)
private def box17503_12_gram750_run8 : Option (Grid 11) := box17503_12_gram750_run8Rows.map Grid.ofRows
private theorem box17503_12_gram750_run8_eq : (box17503_12_gram750_run0.bind (run row17503Orientation.signs 8 0xa2404296a285824064204296608464808671843143106194428140819271843161204310421091a497814081)) = box17503_12_gram750_run8 := by decide +kernel

private def box17503_12_gram750_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram750_run8.bind (run row17503Orientation.signs 8 0xa2404296a28582406420429660846480867184314310619442814081))).map Grid.toRows)
private def box17503_12_gram750_run16 : Option (Grid 11) := box17503_12_gram750_run16Rows.map Grid.ofRows
private theorem box17503_12_gram750_run16_eq : (box17503_12_gram750_run8.bind (run row17503Orientation.signs 8 0xa2404296a28582406420429660846480867184314310619442814081)) = box17503_12_gram750_run16 := by decide +kernel

private def box17503_12_gram750_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram750_run16.bind (run row17503Orientation.signs 6 0xa2404296a285824064204296))).map Grid.toRows)
private def box17503_12_gram750_run24 : Option (Grid 11) := box17503_12_gram750_run24Rows.map Grid.ofRows
private theorem box17503_12_gram750_run24_eq : (box17503_12_gram750_run16.bind (run row17503Orientation.signs 6 0xa2404296a285824064204296)) = box17503_12_gram750_run24 := by decide +kernel

private theorem box17503_12_gram750_run : box17503_12_gram748_right.bind (run row17503Orientation.signs 30 0xa2404296a285824064204296608464808671843143106194428140819271843161204310421091a4978140818431a980218043109081408187318031) = box17503_12_gram750_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa2404296a285824064204296608464808671843143106194428140819271843161204310421091a4978140818431a980218043109081408187318031 box17503_12_gram750_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa2404296a285824064204296608464808671843143106194428140819271843161204310421091a497814081 box17503_12_gram750_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa2404296a28582406420429660846480867184314310619442814081 box17503_12_gram750_run16_eq (box17503_12_gram750_run24_eq)))

def box17503_12_gram750 : Tree 11 := .close 30 0xa2404296a285824064204296608464808671843143106194428140819271843161204310421091a4978140818431a980218043109081408187318031
private theorem box17503_12_gram750_checked : box17503_12_gram750.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram748_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram750_run (by decide +kernel)

def box17503_12_gram748 : Tree 11 := .split 8 0x91a4619454a15183a98053a882a5a285 1 8 (30886702029658) box17503_12_gram749 box17503_12_gram750
private theorem box17503_12_gram748_checked : box17503_12_gram748.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram747_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram748_run box17503_12_gram748_left_eq box17503_12_gram748_right_eq box17503_12_gram749_checked box17503_12_gram750_checked

private def box17503_12_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram747_right.bind (run row17503Orientation.signs 8 0xa2404296a28592819271403182a021a064804310a285918472a3605280418431403184a082a042a032a0a310431050a8a2854381a081408186718041843184a082a04310619440a19781a081))).map Grid.toRows)
private def box17503_12_gram751_run0 : Option (Grid 11) := box17503_12_gram751_run0Rows.map Grid.ofRows
private theorem box17503_12_gram751_run0_eq : (box17503_12_gram747_right.bind (run row17503Orientation.signs 8 0xa2404296a28592819271403182a021a064804310a285918472a3605280418431403184a082a042a032a0a310431050a8a2854381a081408186718041843184a082a04310619440a19781a081)) = box17503_12_gram751_run0 := by decide +kernel

private def box17503_12_gram751_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram751_run0.bind (run row17503Orientation.signs 8 0xa2404296a28592819271403182a021a064804310a285918472a3605280418431403184a082a042a032a0a310431050a8a2854381a081408186718041))).map Grid.toRows)
private def box17503_12_gram751_run8 : Option (Grid 11) := box17503_12_gram751_run8Rows.map Grid.ofRows
private theorem box17503_12_gram751_run8_eq : (box17503_12_gram751_run0.bind (run row17503Orientation.signs 8 0xa2404296a28592819271403182a021a064804310a285918472a3605280418431403184a082a042a032a0a310431050a8a2854381a081408186718041)) = box17503_12_gram751_run8 := by decide +kernel

private def box17503_12_gram751_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram751_run8.bind (run row17503Orientation.signs 8 0xa2404296a28592819271403182a021a064804310a285918472a3605280418431403184a082a042a032a0a310))).map Grid.toRows)
private def box17503_12_gram751_run16 : Option (Grid 11) := box17503_12_gram751_run16Rows.map Grid.ofRows
private theorem box17503_12_gram751_run16_eq : (box17503_12_gram751_run8.bind (run row17503Orientation.signs 8 0xa2404296a28592819271403182a021a064804310a285918472a3605280418431403184a082a042a032a0a310)) = box17503_12_gram751_run16 := by decide +kernel

private def box17503_12_gram751_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram751_run16.bind (run row17503Orientation.signs 8 0xa2404296a28592819271403182a021a064804310a285918472a36052))).map Grid.toRows)
private def box17503_12_gram751_run24 : Option (Grid 11) := box17503_12_gram751_run24Rows.map Grid.ofRows
private theorem box17503_12_gram751_run24_eq : (box17503_12_gram751_run16.bind (run row17503Orientation.signs 8 0xa2404296a28592819271403182a021a064804310a285918472a36052)) = box17503_12_gram751_run24 := by decide +kernel

private def box17503_12_gram751_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram751_run24.bind (run row17503Orientation.signs 6 0xa2404296a285928192714031))).map Grid.toRows)
private def box17503_12_gram751_run32 : Option (Grid 11) := box17503_12_gram751_run32Rows.map Grid.ofRows
private theorem box17503_12_gram751_run32_eq : (box17503_12_gram751_run24.bind (run row17503Orientation.signs 6 0xa2404296a285928192714031)) = box17503_12_gram751_run32 := by decide +kernel

private theorem box17503_12_gram751_run : box17503_12_gram747_right.bind (run row17503Orientation.signs 38 0xa2404296a28592819271403182a021a064804310a285918472a3605280418431403184a082a042a032a0a310431050a8a2854381a081408186718041843184a082a04310619440a19781a081) = box17503_12_gram751_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0xa2404296a28592819271403182a021a064804310a285918472a3605280418431403184a082a042a032a0a310431050a8a2854381a081408186718041843184a082a04310619440a19781a081 box17503_12_gram751_run0_eq (run_from_eq row17503Orientation.signs 8 22 0xa2404296a28592819271403182a021a064804310a285918472a3605280418431403184a082a042a032a0a310431050a8a2854381a081408186718041 box17503_12_gram751_run8_eq (run_from_eq row17503Orientation.signs 8 14 0xa2404296a28592819271403182a021a064804310a285918472a3605280418431403184a082a042a032a0a310 box17503_12_gram751_run16_eq (run_from_eq row17503Orientation.signs 8 6 0xa2404296a28592819271403182a021a064804310a285918472a36052 box17503_12_gram751_run24_eq (box17503_12_gram751_run32_eq))))

def box17503_12_gram751 : Tree 11 := .close 38 0xa2404296a28592819271403182a021a064804310a285918472a3605280418431403184a082a042a032a0a310431050a8a2854381a081408186718041843184a082a04310619440a19781a081
private theorem box17503_12_gram751_checked : box17503_12_gram751.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram747_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram751_run (by decide +kernel)

def box17503_12_gram747 : Tree 11 := .split 5 0x807370a4a071a0418431 8 10 (-125243122861796) box17503_12_gram748 box17503_12_gram751
private theorem box17503_12_gram747_checked : box17503_12_gram747.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram741_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram747_run box17503_12_gram747_left_eq box17503_12_gram747_right_eq box17503_12_gram748_checked box17503_12_gram751_checked

def box17503_12_gram741 : Tree 11 := .split 15 0x90414031431091a44031a9804310a0719041403191a4a983438170818731 1 10 (174951694146125) box17503_12_gram742 box17503_12_gram747
theorem box17503_12_gram741_checked : box17503_12_gram741.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram740_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram741_run box17503_12_gram741_left_eq box17503_12_gram741_right_eq box17503_12_gram742_checked box17503_12_gram747_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
