module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

/-! # Gram checks for row 17503 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_7_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram478_left.bind (run row17503Orientation.signs 8 0x4031431091a4a983a3414031438170818731))).map Grid.toRows)
private def box17503_7_gram479_run0 : Option (Grid 11) := box17503_7_gram479_run0Rows.map Grid.ofRows
private theorem box17503_7_gram479_run0_eq : (box17503_7_gram478_left.bind (run row17503Orientation.signs 8 0x4031431091a4a983a3414031438170818731)) = box17503_7_gram479_run0 := by decide +kernel

private def box17503_7_gram479_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram479_run0.bind (run row17503Orientation.signs 1 0x4031))).map Grid.toRows)
private def box17503_7_gram479_run8 : Option (Grid 11) := box17503_7_gram479_run8Rows.map Grid.ofRows
private theorem box17503_7_gram479_run8_eq : (box17503_7_gram479_run0.bind (run row17503Orientation.signs 1 0x4031)) = box17503_7_gram479_run8 := by decide +kernel

private theorem box17503_7_gram479_run : box17503_7_gram478_left.bind (run row17503Orientation.signs 9 0x4031431091a4a983a3414031438170818731) = box17503_7_gram479_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x4031431091a4a983a3414031438170818731 box17503_7_gram479_run0_eq (box17503_7_gram479_run8_eq)

private def box17503_7_gram479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram479_run8 0 0 1 10 (172313925735362) false).map Grid.toRows)
private def box17503_7_gram479_left : Option (Grid 11) := box17503_7_gram479_leftRows.map Grid.ofRows
private theorem box17503_7_gram479_left_eq : splitChild? row17503Orientation.signs box17503_7_gram479_run8 0 0 1 10 (172313925735362) false = box17503_7_gram479_left := by decide +kernel

private def box17503_7_gram479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram479_run8 0 0 1 10 (172313925735362) true).map Grid.toRows)
private def box17503_7_gram479_right : Option (Grid 11) := box17503_7_gram479_rightRows.map Grid.ofRows
private theorem box17503_7_gram479_right_eq : splitChild? row17503Orientation.signs box17503_7_gram479_run8 0 0 1 10 (172313925735362) true = box17503_7_gram479_right := by decide +kernel

private def box17503_7_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram479_left.bind (run row17503Orientation.signs 2 0xa0719041))).map Grid.toRows)
private def box17503_7_gram480_run0 : Option (Grid 11) := box17503_7_gram480_run0Rows.map Grid.ofRows
private theorem box17503_7_gram480_run0_eq : (box17503_7_gram479_left.bind (run row17503Orientation.signs 2 0xa0719041)) = box17503_7_gram480_run0 := by decide +kernel

private theorem box17503_7_gram480_run : box17503_7_gram479_left.bind (run row17503Orientation.signs 2 0xa0719041) = box17503_7_gram480_run0 :=
  box17503_7_gram480_run0_eq

private def box17503_7_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram480_run0 0 0 8 10 (-121628468289458) false).map Grid.toRows)
private def box17503_7_gram480_left : Option (Grid 11) := box17503_7_gram480_leftRows.map Grid.ofRows
private theorem box17503_7_gram480_left_eq : splitChild? row17503Orientation.signs box17503_7_gram480_run0 0 0 8 10 (-121628468289458) false = box17503_7_gram480_left := by decide +kernel

private def box17503_7_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram480_run0 0 0 8 10 (-121628468289458) true).map Grid.toRows)
private def box17503_7_gram480_right : Option (Grid 11) := box17503_7_gram480_rightRows.map Grid.ofRows
private theorem box17503_7_gram480_right_eq : splitChild? row17503Orientation.signs box17503_7_gram480_run0 0 0 8 10 (-121628468289458) true = box17503_7_gram480_right := by decide +kernel

private def box17503_7_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram480_left.bind (run row17503Orientation.signs 5 0x82a5a28591a48431a980))).map Grid.toRows)
private def box17503_7_gram481_run0 : Option (Grid 11) := box17503_7_gram481_run0Rows.map Grid.ofRows
private theorem box17503_7_gram481_run0_eq : (box17503_7_gram480_left.bind (run row17503Orientation.signs 5 0x82a5a28591a48431a980)) = box17503_7_gram481_run0 := by decide +kernel

private theorem box17503_7_gram481_run : box17503_7_gram480_left.bind (run row17503Orientation.signs 5 0x82a5a28591a48431a980) = box17503_7_gram481_run0 :=
  box17503_7_gram481_run0_eq

private def box17503_7_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram481_run0 0 0 1 8 (25740584279472) false).map Grid.toRows)
private def box17503_7_gram481_left : Option (Grid 11) := box17503_7_gram481_leftRows.map Grid.ofRows
private theorem box17503_7_gram481_left_eq : splitChild? row17503Orientation.signs box17503_7_gram481_run0 0 0 1 8 (25740584279472) false = box17503_7_gram481_left := by decide +kernel

private def box17503_7_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram481_run0 0 0 1 8 (25740584279472) true).map Grid.toRows)
private def box17503_7_gram481_right : Option (Grid 11) := box17503_7_gram481_rightRows.map Grid.ofRows
private theorem box17503_7_gram481_right_eq : splitChild? row17503Orientation.signs box17503_7_gram481_run0 0 0 1 8 (25740584279472) true = box17503_7_gram481_right := by decide +kernel

private def box17503_7_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram481_left.bind (run row17503Orientation.signs 8 0x8041803184a081a0a140a081408180418431))).map Grid.toRows)
private def box17503_7_gram482_run0 : Option (Grid 11) := box17503_7_gram482_run0Rows.map Grid.ofRows
private theorem box17503_7_gram482_run0_eq : (box17503_7_gram481_left.bind (run row17503Orientation.signs 8 0x8041803184a081a0a140a081408180418431)) = box17503_7_gram482_run0 := by decide +kernel

private def box17503_7_gram482_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram482_run0.bind (run row17503Orientation.signs 1 0x8041))).map Grid.toRows)
private def box17503_7_gram482_run8 : Option (Grid 11) := box17503_7_gram482_run8Rows.map Grid.ofRows
private theorem box17503_7_gram482_run8_eq : (box17503_7_gram482_run0.bind (run row17503Orientation.signs 1 0x8041)) = box17503_7_gram482_run8 := by decide +kernel

private theorem box17503_7_gram482_run : box17503_7_gram481_left.bind (run row17503Orientation.signs 9 0x8041803184a081a0a140a081408180418431) = box17503_7_gram482_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x8041803184a081a0a140a081408180418431 box17503_7_gram482_run0_eq (box17503_7_gram482_run8_eq)

def box17503_7_gram482 : Tree 11 := .close 9 0x8041803184a081a0a140a081408180418431
private theorem box17503_7_gram482_checked : box17503_7_gram482.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram481_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram482_run (by decide +kernel)

private def box17503_7_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram481_right.bind (run row17503Orientation.signs 8 0xa940a9209076a28592a49084605242819081408184a082a042a0a980218050a89781a08140818031))).map Grid.toRows)
private def box17503_7_gram483_run0 : Option (Grid 11) := box17503_7_gram483_run0Rows.map Grid.ofRows
private theorem box17503_7_gram483_run0_eq : (box17503_7_gram481_right.bind (run row17503Orientation.signs 8 0xa940a9209076a28592a49084605242819081408184a082a042a0a980218050a89781a08140818031)) = box17503_7_gram483_run0 := by decide +kernel

private def box17503_7_gram483_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram483_run0.bind (run row17503Orientation.signs 8 0xa940a9209076a28592a49084605242819081408184a082a0))).map Grid.toRows)
private def box17503_7_gram483_run8 : Option (Grid 11) := box17503_7_gram483_run8Rows.map Grid.ofRows
private theorem box17503_7_gram483_run8_eq : (box17503_7_gram483_run0.bind (run row17503Orientation.signs 8 0xa940a9209076a28592a49084605242819081408184a082a0)) = box17503_7_gram483_run8 := by decide +kernel

private def box17503_7_gram483_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram483_run8.bind (run row17503Orientation.signs 4 0xa940a9209076a285))).map Grid.toRows)
private def box17503_7_gram483_run16 : Option (Grid 11) := box17503_7_gram483_run16Rows.map Grid.ofRows
private theorem box17503_7_gram483_run16_eq : (box17503_7_gram483_run8.bind (run row17503Orientation.signs 4 0xa940a9209076a285)) = box17503_7_gram483_run16 := by decide +kernel

private theorem box17503_7_gram483_run : box17503_7_gram481_right.bind (run row17503Orientation.signs 20 0xa940a9209076a28592a49084605242819081408184a082a042a0a980218050a89781a08140818031) = box17503_7_gram483_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa940a9209076a28592a49084605242819081408184a082a042a0a980218050a89781a08140818031 box17503_7_gram483_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa940a9209076a28592a49084605242819081408184a082a0 box17503_7_gram483_run8_eq (box17503_7_gram483_run16_eq))

def box17503_7_gram483 : Tree 11 := .close 20 0xa940a9209076a28592a49084605242819081408184a082a042a0a980218050a89781a08140818031
private theorem box17503_7_gram483_checked : box17503_7_gram483.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram481_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram483_run (by decide +kernel)

def box17503_7_gram481 : Tree 11 := .split 5 0x82a5a28591a48431a980 1 8 (25740584279472) box17503_7_gram482 box17503_7_gram483
private theorem box17503_7_gram481_checked : box17503_7_gram481.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram480_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram481_run box17503_7_gram481_left_eq box17503_7_gram481_right_eq box17503_7_gram482_checked box17503_7_gram483_checked

private def box17503_7_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram480_right.bind (run row17503Orientation.signs 8 0xa940a9209076a285908460529781a08170814081a041804184a082a081a0a180a250a14050a880a140a1a081))).map Grid.toRows)
private def box17503_7_gram484_run0 : Option (Grid 11) := box17503_7_gram484_run0Rows.map Grid.ofRows
private theorem box17503_7_gram484_run0_eq : (box17503_7_gram480_right.bind (run row17503Orientation.signs 8 0xa940a9209076a285908460529781a08170814081a041804184a082a081a0a180a250a14050a880a140a1a081)) = box17503_7_gram484_run0 := by decide +kernel

private def box17503_7_gram484_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram484_run0.bind (run row17503Orientation.signs 8 0xa940a9209076a285908460529781a08170814081a041804184a082a0))).map Grid.toRows)
private def box17503_7_gram484_run8 : Option (Grid 11) := box17503_7_gram484_run8Rows.map Grid.ofRows
private theorem box17503_7_gram484_run8_eq : (box17503_7_gram484_run0.bind (run row17503Orientation.signs 8 0xa940a9209076a285908460529781a08170814081a041804184a082a0)) = box17503_7_gram484_run8 := by decide +kernel

private def box17503_7_gram484_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram484_run8.bind (run row17503Orientation.signs 6 0xa940a9209076a28590846052))).map Grid.toRows)
private def box17503_7_gram484_run16 : Option (Grid 11) := box17503_7_gram484_run16Rows.map Grid.ofRows
private theorem box17503_7_gram484_run16_eq : (box17503_7_gram484_run8.bind (run row17503Orientation.signs 6 0xa940a9209076a28590846052)) = box17503_7_gram484_run16 := by decide +kernel

private theorem box17503_7_gram484_run : box17503_7_gram480_right.bind (run row17503Orientation.signs 22 0xa940a9209076a285908460529781a08170814081a041804184a082a081a0a180a250a14050a880a140a1a081) = box17503_7_gram484_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa940a9209076a285908460529781a08170814081a041804184a082a081a0a180a250a14050a880a140a1a081 box17503_7_gram484_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa940a9209076a285908460529781a08170814081a041804184a082a0 box17503_7_gram484_run8_eq (box17503_7_gram484_run16_eq))

def box17503_7_gram484 : Tree 11 := .close 22 0xa940a9209076a285908460529781a08170814081a041804184a082a081a0a180a250a14050a880a140a1a081
private theorem box17503_7_gram484_checked : box17503_7_gram484.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram480_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram484_run (by decide +kernel)

def box17503_7_gram480 : Tree 11 := .split 2 0xa0719041 8 10 (-121628468289458) box17503_7_gram481 box17503_7_gram484
private theorem box17503_7_gram480_checked : box17503_7_gram480.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram479_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram480_run box17503_7_gram480_left_eq box17503_7_gram480_right_eq box17503_7_gram481_checked box17503_7_gram484_checked

private def box17503_7_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram479_right.bind (run row17503Orientation.signs 8 0x91a4a98090418431403191a4a9804310a071a341a041904140314310))).map Grid.toRows)
private def box17503_7_gram485_run0 : Option (Grid 11) := box17503_7_gram485_run0Rows.map Grid.ofRows
private theorem box17503_7_gram485_run0_eq : (box17503_7_gram479_right.bind (run row17503Orientation.signs 8 0x91a4a98090418431403191a4a9804310a071a341a041904140314310)) = box17503_7_gram485_run0 := by decide +kernel

private def box17503_7_gram485_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram485_run0.bind (run row17503Orientation.signs 6 0x91a4a98090418431403191a4))).map Grid.toRows)
private def box17503_7_gram485_run8 : Option (Grid 11) := box17503_7_gram485_run8Rows.map Grid.ofRows
private theorem box17503_7_gram485_run8_eq : (box17503_7_gram485_run0.bind (run row17503Orientation.signs 6 0x91a4a98090418431403191a4)) = box17503_7_gram485_run8 := by decide +kernel

private theorem box17503_7_gram485_run : box17503_7_gram479_right.bind (run row17503Orientation.signs 14 0x91a4a98090418431403191a4a9804310a071a341a041904140314310) = box17503_7_gram485_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x91a4a98090418431403191a4a9804310a071a341a041904140314310 box17503_7_gram485_run0_eq (box17503_7_gram485_run8_eq)

private def box17503_7_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram485_run8 0 0 8 10 (-121628468289458) false).map Grid.toRows)
private def box17503_7_gram485_left : Option (Grid 11) := box17503_7_gram485_leftRows.map Grid.ofRows
private theorem box17503_7_gram485_left_eq : splitChild? row17503Orientation.signs box17503_7_gram485_run8 0 0 8 10 (-121628468289458) false = box17503_7_gram485_left := by decide +kernel

private def box17503_7_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram485_run8 0 0 8 10 (-121628468289458) true).map Grid.toRows)
private def box17503_7_gram485_right : Option (Grid 11) := box17503_7_gram485_rightRows.map Grid.ofRows
private theorem box17503_7_gram485_right_eq : splitChild? row17503Orientation.signs box17503_7_gram485_run8 0 0 8 10 (-121628468289458) true = box17503_7_gram485_right := by decide +kernel

private def box17503_7_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram485_left.bind (run row17503Orientation.signs 6 0x91a45073a98075a853a882a5))).map Grid.toRows)
private def box17503_7_gram486_run0 : Option (Grid 11) := box17503_7_gram486_run0Rows.map Grid.ofRows
private theorem box17503_7_gram486_run0_eq : (box17503_7_gram485_left.bind (run row17503Orientation.signs 6 0x91a45073a98075a853a882a5)) = box17503_7_gram486_run0 := by decide +kernel

private theorem box17503_7_gram486_run : box17503_7_gram485_left.bind (run row17503Orientation.signs 6 0x91a45073a98075a853a882a5) = box17503_7_gram486_run0 :=
  box17503_7_gram486_run0_eq

private def box17503_7_gram486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram486_run0 0 0 1 8 (25740584279472) false).map Grid.toRows)
private def box17503_7_gram486_left : Option (Grid 11) := box17503_7_gram486_leftRows.map Grid.ofRows
private theorem box17503_7_gram486_left_eq : splitChild? row17503Orientation.signs box17503_7_gram486_run0 0 0 1 8 (25740584279472) false = box17503_7_gram486_left := by decide +kernel

private def box17503_7_gram486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram486_run0 0 0 1 8 (25740584279472) true).map Grid.toRows)
private def box17503_7_gram486_right : Option (Grid 11) := box17503_7_gram486_rightRows.map Grid.ofRows
private theorem box17503_7_gram486_right_eq : splitChild? row17503Orientation.signs box17503_7_gram486_run0 0 0 1 8 (25740584279472) true = box17503_7_gram486_right := by decide +kernel

private def box17503_7_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram486_left.bind (run row17503Orientation.signs 6 0x10838041403184a04381a081))).map Grid.toRows)
private def box17503_7_gram487_run0 : Option (Grid 11) := box17503_7_gram487_run0Rows.map Grid.ofRows
private theorem box17503_7_gram487_run0_eq : (box17503_7_gram486_left.bind (run row17503Orientation.signs 6 0x10838041403184a04381a081)) = box17503_7_gram487_run0 := by decide +kernel

private theorem box17503_7_gram487_run : box17503_7_gram486_left.bind (run row17503Orientation.signs 6 0x10838041403184a04381a081) = box17503_7_gram487_run0 :=
  box17503_7_gram487_run0_eq

def box17503_7_gram487 : Tree 11 := .close 6 0x10838041403184a04381a081
private theorem box17503_7_gram487_checked : box17503_7_gram487.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram486_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram487_run (by decide +kernel)

private def box17503_7_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram486_right.bind (run row17503Orientation.signs 8 0x964292814280218082406420429660949062428140819271843164804310421091a4608460529781408186718431a98021806120431050a8619472819081408180312180))).map Grid.toRows)
private def box17503_7_gram488_run0 : Option (Grid 11) := box17503_7_gram488_run0Rows.map Grid.ofRows
private theorem box17503_7_gram488_run0_eq : (box17503_7_gram486_right.bind (run row17503Orientation.signs 8 0x964292814280218082406420429660949062428140819271843164804310421091a4608460529781408186718431a98021806120431050a8619472819081408180312180)) = box17503_7_gram488_run0 := by decide +kernel

private def box17503_7_gram488_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram488_run0.bind (run row17503Orientation.signs 8 0x964292814280218082406420429660949062428140819271843164804310421091a4608460529781408186718431a98021806120))).map Grid.toRows)
private def box17503_7_gram488_run8 : Option (Grid 11) := box17503_7_gram488_run8Rows.map Grid.ofRows
private theorem box17503_7_gram488_run8_eq : (box17503_7_gram488_run0.bind (run row17503Orientation.signs 8 0x964292814280218082406420429660949062428140819271843164804310421091a4608460529781408186718431a98021806120)) = box17503_7_gram488_run8 := by decide +kernel

private def box17503_7_gram488_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram488_run8.bind (run row17503Orientation.signs 8 0x964292814280218082406420429660949062428140819271843164804310421091a46084))).map Grid.toRows)
private def box17503_7_gram488_run16 : Option (Grid 11) := box17503_7_gram488_run16Rows.map Grid.ofRows
private theorem box17503_7_gram488_run16_eq : (box17503_7_gram488_run8.bind (run row17503Orientation.signs 8 0x964292814280218082406420429660949062428140819271843164804310421091a46084)) = box17503_7_gram488_run16 := by decide +kernel

private def box17503_7_gram488_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram488_run16.bind (run row17503Orientation.signs 8 0x9642928142802180824064204296609490624281))).map Grid.toRows)
private def box17503_7_gram488_run24 : Option (Grid 11) := box17503_7_gram488_run24Rows.map Grid.ofRows
private theorem box17503_7_gram488_run24_eq : (box17503_7_gram488_run16.bind (run row17503Orientation.signs 8 0x9642928142802180824064204296609490624281)) = box17503_7_gram488_run24 := by decide +kernel

private def box17503_7_gram488_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram488_run24.bind (run row17503Orientation.signs 2 0x96429281))).map Grid.toRows)
private def box17503_7_gram488_run32 : Option (Grid 11) := box17503_7_gram488_run32Rows.map Grid.ofRows
private theorem box17503_7_gram488_run32_eq : (box17503_7_gram488_run24.bind (run row17503Orientation.signs 2 0x96429281)) = box17503_7_gram488_run32 := by decide +kernel

private theorem box17503_7_gram488_run : box17503_7_gram486_right.bind (run row17503Orientation.signs 34 0x964292814280218082406420429660949062428140819271843164804310421091a4608460529781408186718431a98021806120431050a8619472819081408180312180) = box17503_7_gram488_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x964292814280218082406420429660949062428140819271843164804310421091a4608460529781408186718431a98021806120431050a8619472819081408180312180 box17503_7_gram488_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x964292814280218082406420429660949062428140819271843164804310421091a4608460529781408186718431a98021806120 box17503_7_gram488_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x964292814280218082406420429660949062428140819271843164804310421091a46084 box17503_7_gram488_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x9642928142802180824064204296609490624281 box17503_7_gram488_run24_eq (box17503_7_gram488_run32_eq))))

def box17503_7_gram488 : Tree 11 := .close 34 0x964292814280218082406420429660949062428140819271843164804310421091a4608460529781408186718431a98021806120431050a8619472819081408180312180
private theorem box17503_7_gram488_checked : box17503_7_gram488.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram486_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram488_run (by decide +kernel)

def box17503_7_gram486 : Tree 11 := .split 6 0x91a45073a98075a853a882a5 1 8 (25740584279472) box17503_7_gram487 box17503_7_gram488
private theorem box17503_7_gram486_checked : box17503_7_gram486.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram485_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram486_run box17503_7_gram486_left_eq box17503_7_gram486_right_eq box17503_7_gram487_checked box17503_7_gram488_checked

private def box17503_7_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram485_right.bind (run row17503Orientation.signs 8 0x908490a292819271403184a082a021a0a9409076a2859184908482a3a2536052438140818041843184a032a0a980a250a310431053a850a840a19781a0819081))).map Grid.toRows)
private def box17503_7_gram489_run0 : Option (Grid 11) := box17503_7_gram489_run0Rows.map Grid.ofRows
private theorem box17503_7_gram489_run0_eq : (box17503_7_gram485_right.bind (run row17503Orientation.signs 8 0x908490a292819271403184a082a021a0a9409076a2859184908482a3a2536052438140818041843184a032a0a980a250a310431053a850a840a19781a0819081)) = box17503_7_gram489_run0 := by decide +kernel

private def box17503_7_gram489_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram489_run0.bind (run row17503Orientation.signs 8 0x908490a292819271403184a082a021a0a9409076a2859184908482a3a2536052438140818041843184a032a0a980a250))).map Grid.toRows)
private def box17503_7_gram489_run8 : Option (Grid 11) := box17503_7_gram489_run8Rows.map Grid.ofRows
private theorem box17503_7_gram489_run8_eq : (box17503_7_gram489_run0.bind (run row17503Orientation.signs 8 0x908490a292819271403184a082a021a0a9409076a2859184908482a3a2536052438140818041843184a032a0a980a250)) = box17503_7_gram489_run8 := by decide +kernel

private def box17503_7_gram489_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram489_run8.bind (run row17503Orientation.signs 8 0x908490a292819271403184a082a021a0a9409076a2859184908482a3a2536052))).map Grid.toRows)
private def box17503_7_gram489_run16 : Option (Grid 11) := box17503_7_gram489_run16Rows.map Grid.ofRows
private theorem box17503_7_gram489_run16_eq : (box17503_7_gram489_run8.bind (run row17503Orientation.signs 8 0x908490a292819271403184a082a021a0a9409076a2859184908482a3a2536052)) = box17503_7_gram489_run16 := by decide +kernel

private def box17503_7_gram489_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram489_run16.bind (run row17503Orientation.signs 8 0x908490a292819271403184a082a021a0))).map Grid.toRows)
private def box17503_7_gram489_run24 : Option (Grid 11) := box17503_7_gram489_run24Rows.map Grid.ofRows
private theorem box17503_7_gram489_run24_eq : (box17503_7_gram489_run16.bind (run row17503Orientation.signs 8 0x908490a292819271403184a082a021a0)) = box17503_7_gram489_run24 := by decide +kernel

private theorem box17503_7_gram489_run : box17503_7_gram485_right.bind (run row17503Orientation.signs 32 0x908490a292819271403184a082a021a0a9409076a2859184908482a3a2536052438140818041843184a032a0a980a250a310431053a850a840a19781a0819081) = box17503_7_gram489_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x908490a292819271403184a082a021a0a9409076a2859184908482a3a2536052438140818041843184a032a0a980a250a310431053a850a840a19781a0819081 box17503_7_gram489_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x908490a292819271403184a082a021a0a9409076a2859184908482a3a2536052438140818041843184a032a0a980a250 box17503_7_gram489_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x908490a292819271403184a082a021a0a9409076a2859184908482a3a2536052 box17503_7_gram489_run16_eq (box17503_7_gram489_run24_eq)))

def box17503_7_gram489 : Tree 11 := .close 32 0x908490a292819271403184a082a021a0a9409076a2859184908482a3a2536052438140818041843184a032a0a980a250a310431053a850a840a19781a0819081
private theorem box17503_7_gram489_checked : box17503_7_gram489.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram485_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram489_run (by decide +kernel)

def box17503_7_gram485 : Tree 11 := .split 14 0x91a4a98090418431403191a4a9804310a071a341a041904140314310 8 10 (-121628468289458) box17503_7_gram486 box17503_7_gram489
private theorem box17503_7_gram485_checked : box17503_7_gram485.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram479_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram485_run box17503_7_gram485_left_eq box17503_7_gram485_right_eq box17503_7_gram486_checked box17503_7_gram489_checked

def box17503_7_gram479 : Tree 11 := .split 9 0x4031431091a4a983a3414031438170818731 1 10 (172313925735362) box17503_7_gram480 box17503_7_gram485
theorem box17503_7_gram479_checked : box17503_7_gram479.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram478_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram479_run box17503_7_gram479_left_eq box17503_7_gram479_right_eq box17503_7_gram480_checked box17503_7_gram485_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
