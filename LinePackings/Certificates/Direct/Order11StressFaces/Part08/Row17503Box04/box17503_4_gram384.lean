module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

/-! # Gram checks for row 17503 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_4_gram384_run : box17503_4_gram360_right.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram360_right :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram360_right

private def box17503_4_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram360_right 0 0 1 8 (47502543575728) false).map Grid.toRows)
private def box17503_4_gram384_left : Option (Grid 11) := box17503_4_gram384_leftRows.map Grid.ofRows
private theorem box17503_4_gram384_left_eq : splitChild? row17503Orientation.signs box17503_4_gram360_right 0 0 1 8 (47502543575728) false = box17503_4_gram384_left := by decide +kernel

private def box17503_4_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram360_right 0 0 1 8 (47502543575728) true).map Grid.toRows)
private def box17503_4_gram384_right : Option (Grid 11) := box17503_4_gram384_rightRows.map Grid.ofRows
private theorem box17503_4_gram384_right_eq : splitChild? row17503Orientation.signs box17503_4_gram360_right 0 0 1 8 (47502543575728) true = box17503_4_gram384_right := by decide +kernel

private def box17503_4_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram384_left.bind (run row17503Orientation.signs 4 0x4031438170818731))).map Grid.toRows)
private def box17503_4_gram385_run0 : Option (Grid 11) := box17503_4_gram385_run0Rows.map Grid.ofRows
private theorem box17503_4_gram385_run0_eq : (box17503_4_gram384_left.bind (run row17503Orientation.signs 4 0x4031438170818731)) = box17503_4_gram385_run0 := by decide +kernel

private theorem box17503_4_gram385_run : box17503_4_gram384_left.bind (run row17503Orientation.signs 4 0x4031438170818731) = box17503_4_gram385_run0 :=
  box17503_4_gram385_run0_eq

private def box17503_4_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram385_run0 0 0 1 10 (170735203596235) false).map Grid.toRows)
private def box17503_4_gram385_left : Option (Grid 11) := box17503_4_gram385_leftRows.map Grid.ofRows
private theorem box17503_4_gram385_left_eq : splitChild? row17503Orientation.signs box17503_4_gram385_run0 0 0 1 10 (170735203596235) false = box17503_4_gram385_left := by decide +kernel

private def box17503_4_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram385_run0 0 0 1 10 (170735203596235) true).map Grid.toRows)
private def box17503_4_gram385_right : Option (Grid 11) := box17503_4_gram385_rightRows.map Grid.ofRows
private theorem box17503_4_gram385_right_eq : splitChild? row17503Orientation.signs box17503_4_gram385_run0 0 0 1 10 (170735203596235) true = box17503_4_gram385_right := by decide +kernel

private def box17503_4_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram385_left.bind (run row17503Orientation.signs 3 0x438184a1a071))).map Grid.toRows)
private def box17503_4_gram386_run0 : Option (Grid 11) := box17503_4_gram386_run0Rows.map Grid.ofRows
private theorem box17503_4_gram386_run0_eq : (box17503_4_gram385_left.bind (run row17503Orientation.signs 3 0x438184a1a071)) = box17503_4_gram386_run0 := by decide +kernel

private theorem box17503_4_gram386_run : box17503_4_gram385_left.bind (run row17503Orientation.signs 3 0x438184a1a071) = box17503_4_gram386_run0 :=
  box17503_4_gram386_run0_eq

private def box17503_4_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram386_run0 0 0 8 10 (-119471492268052) false).map Grid.toRows)
private def box17503_4_gram386_left : Option (Grid 11) := box17503_4_gram386_leftRows.map Grid.ofRows
private theorem box17503_4_gram386_left_eq : splitChild? row17503Orientation.signs box17503_4_gram386_run0 0 0 8 10 (-119471492268052) false = box17503_4_gram386_left := by decide +kernel

private def box17503_4_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram386_run0 0 0 8 10 (-119471492268052) true).map Grid.toRows)
private def box17503_4_gram386_right : Option (Grid 11) := box17503_4_gram386_rightRows.map Grid.ofRows
private theorem box17503_4_gram386_right_eq : splitChild? row17503Orientation.signs box17503_4_gram386_run0 0 0 8 10 (-119471492268052) true = box17503_4_gram386_right := by decide +kernel

private def box17503_4_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram386_left.bind (run row17503Orientation.signs 8 0x6194431090414031431082a5a28591a440314310))).map Grid.toRows)
private def box17503_4_gram387_run0 : Option (Grid 11) := box17503_4_gram387_run0Rows.map Grid.ofRows
private theorem box17503_4_gram387_run0_eq : (box17503_4_gram386_left.bind (run row17503Orientation.signs 8 0x6194431090414031431082a5a28591a440314310)) = box17503_4_gram387_run0 := by decide +kernel

private def box17503_4_gram387_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram387_run0.bind (run row17503Orientation.signs 2 0x61944310))).map Grid.toRows)
private def box17503_4_gram387_run8 : Option (Grid 11) := box17503_4_gram387_run8Rows.map Grid.ofRows
private theorem box17503_4_gram387_run8_eq : (box17503_4_gram387_run0.bind (run row17503Orientation.signs 2 0x61944310)) = box17503_4_gram387_run8 := by decide +kernel

private theorem box17503_4_gram387_run : box17503_4_gram386_left.bind (run row17503Orientation.signs 10 0x6194431090414031431082a5a28591a440314310) = box17503_4_gram387_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x6194431090414031431082a5a28591a440314310 box17503_4_gram387_run0_eq (box17503_4_gram387_run8_eq)

private def box17503_4_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram387_run8 0 0 1 8 (22691790961628) false).map Grid.toRows)
private def box17503_4_gram387_left : Option (Grid 11) := box17503_4_gram387_leftRows.map Grid.ofRows
private theorem box17503_4_gram387_left_eq : splitChild? row17503Orientation.signs box17503_4_gram387_run8 0 0 1 8 (22691790961628) false = box17503_4_gram387_left := by decide +kernel

private def box17503_4_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram387_run8 0 0 1 8 (22691790961628) true).map Grid.toRows)
private def box17503_4_gram387_right : Option (Grid 11) := box17503_4_gram387_rightRows.map Grid.ofRows
private theorem box17503_4_gram387_right_eq : splitChild? row17503Orientation.signs box17503_4_gram387_run8 0 0 1 8 (22691790961628) true = box17503_4_gram387_right := by decide +kernel

private def box17503_4_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram387_left.bind (run row17503Orientation.signs 8 0x962192a091a021a0a280a1806180a250a940a14050a8907670a4918490846084748350a284a180a197814381a08140818671804187318431))).map Grid.toRows)
private def box17503_4_gram388_run0 : Option (Grid 11) := box17503_4_gram388_run0Rows.map Grid.ofRows
private theorem box17503_4_gram388_run0_eq : (box17503_4_gram387_left.bind (run row17503Orientation.signs 8 0x962192a091a021a0a280a1806180a250a940a14050a8907670a4918490846084748350a284a180a197814381a08140818671804187318431)) = box17503_4_gram388_run0 := by decide +kernel

private def box17503_4_gram388_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram388_run0.bind (run row17503Orientation.signs 8 0x962192a091a021a0a280a1806180a250a940a14050a8907670a4918490846084748350a284a180a1))).map Grid.toRows)
private def box17503_4_gram388_run8 : Option (Grid 11) := box17503_4_gram388_run8Rows.map Grid.ofRows
private theorem box17503_4_gram388_run8_eq : (box17503_4_gram388_run0.bind (run row17503Orientation.signs 8 0x962192a091a021a0a280a1806180a250a940a14050a8907670a4918490846084748350a284a180a1)) = box17503_4_gram388_run8 := by decide +kernel

private def box17503_4_gram388_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram388_run8.bind (run row17503Orientation.signs 8 0x962192a091a021a0a280a1806180a250a940a14050a89076))).map Grid.toRows)
private def box17503_4_gram388_run16 : Option (Grid 11) := box17503_4_gram388_run16Rows.map Grid.ofRows
private theorem box17503_4_gram388_run16_eq : (box17503_4_gram388_run8.bind (run row17503Orientation.signs 8 0x962192a091a021a0a280a1806180a250a940a14050a89076)) = box17503_4_gram388_run16 := by decide +kernel

private def box17503_4_gram388_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram388_run16.bind (run row17503Orientation.signs 4 0x962192a091a021a0))).map Grid.toRows)
private def box17503_4_gram388_run24 : Option (Grid 11) := box17503_4_gram388_run24Rows.map Grid.ofRows
private theorem box17503_4_gram388_run24_eq : (box17503_4_gram388_run16.bind (run row17503Orientation.signs 4 0x962192a091a021a0)) = box17503_4_gram388_run24 := by decide +kernel

private theorem box17503_4_gram388_run : box17503_4_gram387_left.bind (run row17503Orientation.signs 28 0x962192a091a021a0a280a1806180a250a940a14050a8907670a4918490846084748350a284a180a197814381a08140818671804187318431) = box17503_4_gram388_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x962192a091a021a0a280a1806180a250a940a14050a8907670a4918490846084748350a284a180a197814381a08140818671804187318431 box17503_4_gram388_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x962192a091a021a0a280a1806180a250a940a14050a8907670a4918490846084748350a284a180a1 box17503_4_gram388_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x962192a091a021a0a280a1806180a250a940a14050a89076 box17503_4_gram388_run16_eq (box17503_4_gram388_run24_eq)))

def box17503_4_gram388 : Tree 11 := .close 28 0x962192a091a021a0a280a1806180a250a940a14050a8907670a4918490846084748350a284a180a197814381a08140818671804187318431
private theorem box17503_4_gram388_checked : box17503_4_gram388.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram387_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram388_run (by decide +kernel)

private def box17503_4_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram387_right.bind (run row17503Orientation.signs 8 0xa9209076a28592a49084605242814081804184a082a042a0a980218050a890769781a0818031))).map Grid.toRows)
private def box17503_4_gram389_run0 : Option (Grid 11) := box17503_4_gram389_run0Rows.map Grid.ofRows
private theorem box17503_4_gram389_run0_eq : (box17503_4_gram387_right.bind (run row17503Orientation.signs 8 0xa9209076a28592a49084605242814081804184a082a042a0a980218050a890769781a0818031)) = box17503_4_gram389_run0 := by decide +kernel

private def box17503_4_gram389_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram389_run0.bind (run row17503Orientation.signs 8 0xa9209076a28592a49084605242814081804184a082a0))).map Grid.toRows)
private def box17503_4_gram389_run8 : Option (Grid 11) := box17503_4_gram389_run8Rows.map Grid.ofRows
private theorem box17503_4_gram389_run8_eq : (box17503_4_gram389_run0.bind (run row17503Orientation.signs 8 0xa9209076a28592a49084605242814081804184a082a0)) = box17503_4_gram389_run8 := by decide +kernel

private def box17503_4_gram389_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram389_run8.bind (run row17503Orientation.signs 3 0xa9209076a285))).map Grid.toRows)
private def box17503_4_gram389_run16 : Option (Grid 11) := box17503_4_gram389_run16Rows.map Grid.ofRows
private theorem box17503_4_gram389_run16_eq : (box17503_4_gram389_run8.bind (run row17503Orientation.signs 3 0xa9209076a285)) = box17503_4_gram389_run16 := by decide +kernel

private theorem box17503_4_gram389_run : box17503_4_gram387_right.bind (run row17503Orientation.signs 19 0xa9209076a28592a49084605242814081804184a082a042a0a980218050a890769781a0818031) = box17503_4_gram389_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa9209076a28592a49084605242814081804184a082a042a0a980218050a890769781a0818031 box17503_4_gram389_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa9209076a28592a49084605242814081804184a082a0 box17503_4_gram389_run8_eq (box17503_4_gram389_run16_eq))

def box17503_4_gram389 : Tree 11 := .close 19 0xa9209076a28592a49084605242814081804184a082a042a0a980218050a890769781a0818031
private theorem box17503_4_gram389_checked : box17503_4_gram389.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram387_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram389_run (by decide +kernel)

def box17503_4_gram387 : Tree 11 := .split 10 0x6194431090414031431082a5a28591a440314310 1 8 (22691790961628) box17503_4_gram388 box17503_4_gram389
private theorem box17503_4_gram387_checked : box17503_4_gram387.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram386_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram387_run box17503_4_gram387_left_eq box17503_4_gram387_right_eq box17503_4_gram388_checked box17503_4_gram389_checked

private def box17503_4_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram386_right.bind (run row17503Orientation.signs 8 0x10838041403184a043a0a310431080a140a1a081))).map Grid.toRows)
private def box17503_4_gram390_run0 : Option (Grid 11) := box17503_4_gram390_run0Rows.map Grid.ofRows
private theorem box17503_4_gram390_run0_eq : (box17503_4_gram386_right.bind (run row17503Orientation.signs 8 0x10838041403184a043a0a310431080a140a1a081)) = box17503_4_gram390_run0 := by decide +kernel

private def box17503_4_gram390_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram390_run0.bind (run row17503Orientation.signs 2 0x10838041))).map Grid.toRows)
private def box17503_4_gram390_run8 : Option (Grid 11) := box17503_4_gram390_run8Rows.map Grid.ofRows
private theorem box17503_4_gram390_run8_eq : (box17503_4_gram390_run0.bind (run row17503Orientation.signs 2 0x10838041)) = box17503_4_gram390_run8 := by decide +kernel

private theorem box17503_4_gram390_run : box17503_4_gram386_right.bind (run row17503Orientation.signs 10 0x10838041403184a043a0a310431080a140a1a081) = box17503_4_gram390_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x10838041403184a043a0a310431080a140a1a081 box17503_4_gram390_run0_eq (box17503_4_gram390_run8_eq)

def box17503_4_gram390 : Tree 11 := .close 10 0x10838041403184a043a0a310431080a140a1a081
private theorem box17503_4_gram390_checked : box17503_4_gram390.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram386_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram390_run (by decide +kernel)

def box17503_4_gram386 : Tree 11 := .split 3 0x438184a1a071 8 10 (-119471492268052) box17503_4_gram387 box17503_4_gram390
private theorem box17503_4_gram386_checked : box17503_4_gram386.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram385_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram386_run box17503_4_gram386_left_eq box17503_4_gram386_right_eq box17503_4_gram387_checked box17503_4_gram390_checked

private def box17503_4_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram385_right.bind (run row17503Orientation.signs 8 0x904191a440818431a9804310408190418431431091a44081a071a04184314310))).map Grid.toRows)
private def box17503_4_gram391_run0 : Option (Grid 11) := box17503_4_gram391_run0Rows.map Grid.ofRows
private theorem box17503_4_gram391_run0_eq : (box17503_4_gram385_right.bind (run row17503Orientation.signs 8 0x904191a440818431a9804310408190418431431091a44081a071a04184314310)) = box17503_4_gram391_run0 := by decide +kernel

private def box17503_4_gram391_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram391_run0.bind (run row17503Orientation.signs 8 0x904191a440818431a980431040819041))).map Grid.toRows)
private def box17503_4_gram391_run8 : Option (Grid 11) := box17503_4_gram391_run8Rows.map Grid.ofRows
private theorem box17503_4_gram391_run8_eq : (box17503_4_gram391_run0.bind (run row17503Orientation.signs 8 0x904191a440818431a980431040819041)) = box17503_4_gram391_run8 := by decide +kernel

private theorem box17503_4_gram391_run : box17503_4_gram385_right.bind (run row17503Orientation.signs 16 0x904191a440818431a9804310408190418431431091a44081a071a04184314310) = box17503_4_gram391_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x904191a440818431a9804310408190418431431091a44081a071a04184314310 box17503_4_gram391_run0_eq (box17503_4_gram391_run8_eq)

private def box17503_4_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram391_run8 0 0 8 10 (-119471492268052) false).map Grid.toRows)
private def box17503_4_gram391_left : Option (Grid 11) := box17503_4_gram391_leftRows.map Grid.ofRows
private theorem box17503_4_gram391_left_eq : splitChild? row17503Orientation.signs box17503_4_gram391_run8 0 0 8 10 (-119471492268052) false = box17503_4_gram391_left := by decide +kernel

private def box17503_4_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram391_run8 0 0 8 10 (-119471492268052) true).map Grid.toRows)
private def box17503_4_gram391_right : Option (Grid 11) := box17503_4_gram391_rightRows.map Grid.ofRows
private theorem box17503_4_gram391_right_eq : splitChild? row17503Orientation.signs box17503_4_gram391_run8 0 0 8 10 (-119471492268052) true = box17503_4_gram391_right := by decide +kernel

private def box17503_4_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram391_left.bind (run row17503Orientation.signs 8 0x619440818431431091a440818431a98043104081843143104081843143104081843143106120408184312180431082a5))).map Grid.toRows)
private def box17503_4_gram392_run0 : Option (Grid 11) := box17503_4_gram392_run0Rows.map Grid.ofRows
private theorem box17503_4_gram392_run0_eq : (box17503_4_gram391_left.bind (run row17503Orientation.signs 8 0x619440818431431091a440818431a98043104081843143104081843143104081843143106120408184312180431082a5)) = box17503_4_gram392_run0 := by decide +kernel

private def box17503_4_gram392_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram392_run0.bind (run row17503Orientation.signs 8 0x619440818431431091a440818431a98043104081843143104081843143104081))).map Grid.toRows)
private def box17503_4_gram392_run8 : Option (Grid 11) := box17503_4_gram392_run8Rows.map Grid.ofRows
private theorem box17503_4_gram392_run8_eq : (box17503_4_gram392_run0.bind (run row17503Orientation.signs 8 0x619440818431431091a440818431a98043104081843143104081843143104081)) = box17503_4_gram392_run8 := by decide +kernel

private def box17503_4_gram392_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram392_run8.bind (run row17503Orientation.signs 8 0x619440818431431091a440818431a980))).map Grid.toRows)
private def box17503_4_gram392_run16 : Option (Grid 11) := box17503_4_gram392_run16Rows.map Grid.ofRows
private theorem box17503_4_gram392_run16_eq : (box17503_4_gram392_run8.bind (run row17503Orientation.signs 8 0x619440818431431091a440818431a980)) = box17503_4_gram392_run16 := by decide +kernel

private theorem box17503_4_gram392_run : box17503_4_gram391_left.bind (run row17503Orientation.signs 24 0x619440818431431091a440818431a98043104081843143104081843143104081843143106120408184312180431082a5) = box17503_4_gram392_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x619440818431431091a440818431a98043104081843143104081843143104081843143106120408184312180431082a5 box17503_4_gram392_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x619440818431431091a440818431a98043104081843143104081843143104081 box17503_4_gram392_run8_eq (box17503_4_gram392_run16_eq))

private def box17503_4_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram392_run16 0 0 1 8 (22691790961628) false).map Grid.toRows)
private def box17503_4_gram392_left : Option (Grid 11) := box17503_4_gram392_leftRows.map Grid.ofRows
private theorem box17503_4_gram392_left_eq : splitChild? row17503Orientation.signs box17503_4_gram392_run16 0 0 1 8 (22691790961628) false = box17503_4_gram392_left := by decide +kernel

private def box17503_4_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram392_run16 0 0 1 8 (22691790961628) true).map Grid.toRows)
private def box17503_4_gram392_right : Option (Grid 11) := box17503_4_gram392_rightRows.map Grid.ofRows
private theorem box17503_4_gram392_right_eq : splitChild? row17503Orientation.signs box17503_4_gram392_run16 0 0 1 8 (22691790961628) true = box17503_4_gram392_right := by decide +kernel

private def box17503_4_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram392_left.bind (run row17503Orientation.signs 8 0x806260528041403184a06520431050a8608484a180a14381a081408186718041873184314310))).map Grid.toRows)
private def box17503_4_gram393_run0 : Option (Grid 11) := box17503_4_gram393_run0Rows.map Grid.ofRows
private theorem box17503_4_gram393_run0_eq : (box17503_4_gram392_left.bind (run row17503Orientation.signs 8 0x806260528041403184a06520431050a8608484a180a14381a081408186718041873184314310)) = box17503_4_gram393_run0 := by decide +kernel

private def box17503_4_gram393_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram393_run0.bind (run row17503Orientation.signs 8 0x806260528041403184a06520431050a8608484a180a1))).map Grid.toRows)
private def box17503_4_gram393_run8 : Option (Grid 11) := box17503_4_gram393_run8Rows.map Grid.ofRows
private theorem box17503_4_gram393_run8_eq : (box17503_4_gram393_run0.bind (run row17503Orientation.signs 8 0x806260528041403184a06520431050a8608484a180a1)) = box17503_4_gram393_run8 := by decide +kernel

private def box17503_4_gram393_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram393_run8.bind (run row17503Orientation.signs 3 0x806260528041))).map Grid.toRows)
private def box17503_4_gram393_run16 : Option (Grid 11) := box17503_4_gram393_run16Rows.map Grid.ofRows
private theorem box17503_4_gram393_run16_eq : (box17503_4_gram393_run8.bind (run row17503Orientation.signs 3 0x806260528041)) = box17503_4_gram393_run16 := by decide +kernel

private theorem box17503_4_gram393_run : box17503_4_gram392_left.bind (run row17503Orientation.signs 19 0x806260528041403184a06520431050a8608484a180a14381a081408186718041873184314310) = box17503_4_gram393_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x806260528041403184a06520431050a8608484a180a14381a081408186718041873184314310 box17503_4_gram393_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x806260528041403184a06520431050a8608484a180a1 box17503_4_gram393_run8_eq (box17503_4_gram393_run16_eq))

def box17503_4_gram393 : Tree 11 := .close 19 0x806260528041403184a06520431050a8608484a180a14381a081408186718041873184314310
private theorem box17503_4_gram393_checked : box17503_4_gram393.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram392_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram393_run (by decide +kernel)

private def box17503_4_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram392_right.bind (run row17503Orientation.signs 8 0x609490a29062928190814081843164804310a28592a491a46084605242814081867184a082a042a0a9802180a25050a8a08190818031))).map Grid.toRows)
private def box17503_4_gram394_run0 : Option (Grid 11) := box17503_4_gram394_run0Rows.map Grid.ofRows
private theorem box17503_4_gram394_run0_eq : (box17503_4_gram392_right.bind (run row17503Orientation.signs 8 0x609490a29062928190814081843164804310a28592a491a46084605242814081867184a082a042a0a9802180a25050a8a08190818031)) = box17503_4_gram394_run0 := by decide +kernel

private def box17503_4_gram394_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram394_run0.bind (run row17503Orientation.signs 8 0x609490a29062928190814081843164804310a28592a491a46084605242814081867184a082a0))).map Grid.toRows)
private def box17503_4_gram394_run8 : Option (Grid 11) := box17503_4_gram394_run8Rows.map Grid.ofRows
private theorem box17503_4_gram394_run8_eq : (box17503_4_gram394_run0.bind (run row17503Orientation.signs 8 0x609490a29062928190814081843164804310a28592a491a46084605242814081867184a082a0)) = box17503_4_gram394_run8 := by decide +kernel

private def box17503_4_gram394_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram394_run8.bind (run row17503Orientation.signs 8 0x609490a29062928190814081843164804310a28592a4))).map Grid.toRows)
private def box17503_4_gram394_run16 : Option (Grid 11) := box17503_4_gram394_run16Rows.map Grid.ofRows
private theorem box17503_4_gram394_run16_eq : (box17503_4_gram394_run8.bind (run row17503Orientation.signs 8 0x609490a29062928190814081843164804310a28592a4)) = box17503_4_gram394_run16 := by decide +kernel

private def box17503_4_gram394_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram394_run16.bind (run row17503Orientation.signs 3 0x609490a29062))).map Grid.toRows)
private def box17503_4_gram394_run24 : Option (Grid 11) := box17503_4_gram394_run24Rows.map Grid.ofRows
private theorem box17503_4_gram394_run24_eq : (box17503_4_gram394_run16.bind (run row17503Orientation.signs 3 0x609490a29062)) = box17503_4_gram394_run24 := by decide +kernel

private theorem box17503_4_gram394_run : box17503_4_gram392_right.bind (run row17503Orientation.signs 27 0x609490a29062928190814081843164804310a28592a491a46084605242814081867184a082a042a0a9802180a25050a8a08190818031) = box17503_4_gram394_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x609490a29062928190814081843164804310a28592a491a46084605242814081867184a082a042a0a9802180a25050a8a08190818031 box17503_4_gram394_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x609490a29062928190814081843164804310a28592a491a46084605242814081867184a082a0 box17503_4_gram394_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x609490a29062928190814081843164804310a28592a4 box17503_4_gram394_run16_eq (box17503_4_gram394_run24_eq)))

def box17503_4_gram394 : Tree 11 := .close 27 0x609490a29062928190814081843164804310a28592a491a46084605242814081867184a082a042a0a9802180a25050a8a08190818031
private theorem box17503_4_gram394_checked : box17503_4_gram394.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram392_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram394_run (by decide +kernel)

def box17503_4_gram392 : Tree 11 := .split 24 0x619440818431431091a440818431a98043104081843143104081843143104081843143106120408184312180431082a5 1 8 (22691790961628) box17503_4_gram393 box17503_4_gram394
private theorem box17503_4_gram392_checked : box17503_4_gram392.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram391_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram392_run box17503_4_gram392_left_eq box17503_4_gram392_right_eq box17503_4_gram393_checked box17503_4_gram394_checked

private def box17503_4_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram391_right.bind (run row17503Orientation.signs 8 0xa92191a021a0a940a9209076a285918490846052978140818041843184a082a081a0a980a250431050a840a1a081))).map Grid.toRows)
private def box17503_4_gram395_run0 : Option (Grid 11) := box17503_4_gram395_run0Rows.map Grid.ofRows
private theorem box17503_4_gram395_run0_eq : (box17503_4_gram391_right.bind (run row17503Orientation.signs 8 0xa92191a021a0a940a9209076a285918490846052978140818041843184a082a081a0a980a250431050a840a1a081)) = box17503_4_gram395_run0 := by decide +kernel

private def box17503_4_gram395_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram395_run0.bind (run row17503Orientation.signs 8 0xa92191a021a0a940a9209076a285918490846052978140818041843184a0))).map Grid.toRows)
private def box17503_4_gram395_run8 : Option (Grid 11) := box17503_4_gram395_run8Rows.map Grid.ofRows
private theorem box17503_4_gram395_run8_eq : (box17503_4_gram395_run0.bind (run row17503Orientation.signs 8 0xa92191a021a0a940a9209076a285918490846052978140818041843184a0)) = box17503_4_gram395_run8 := by decide +kernel

private def box17503_4_gram395_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram395_run8.bind (run row17503Orientation.signs 7 0xa92191a021a0a940a9209076a285))).map Grid.toRows)
private def box17503_4_gram395_run16 : Option (Grid 11) := box17503_4_gram395_run16Rows.map Grid.ofRows
private theorem box17503_4_gram395_run16_eq : (box17503_4_gram395_run8.bind (run row17503Orientation.signs 7 0xa92191a021a0a940a9209076a285)) = box17503_4_gram395_run16 := by decide +kernel

private theorem box17503_4_gram395_run : box17503_4_gram391_right.bind (run row17503Orientation.signs 23 0xa92191a021a0a940a9209076a285918490846052978140818041843184a082a081a0a980a250431050a840a1a081) = box17503_4_gram395_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa92191a021a0a940a9209076a285918490846052978140818041843184a082a081a0a980a250431050a840a1a081 box17503_4_gram395_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa92191a021a0a940a9209076a285918490846052978140818041843184a0 box17503_4_gram395_run8_eq (box17503_4_gram395_run16_eq))

def box17503_4_gram395 : Tree 11 := .close 23 0xa92191a021a0a940a9209076a285918490846052978140818041843184a082a081a0a980a250431050a840a1a081
private theorem box17503_4_gram395_checked : box17503_4_gram395.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram391_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram395_run (by decide +kernel)

def box17503_4_gram391 : Tree 11 := .split 16 0x904191a440818431a9804310408190418431431091a44081a071a04184314310 8 10 (-119471492268052) box17503_4_gram392 box17503_4_gram395
private theorem box17503_4_gram391_checked : box17503_4_gram391.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram385_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram391_run box17503_4_gram391_left_eq box17503_4_gram391_right_eq box17503_4_gram392_checked box17503_4_gram395_checked

def box17503_4_gram385 : Tree 11 := .split 4 0x4031438170818731 1 10 (170735203596235) box17503_4_gram386 box17503_4_gram391
private theorem box17503_4_gram385_checked : box17503_4_gram385.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram384_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram385_run box17503_4_gram385_left_eq box17503_4_gram385_right_eq box17503_4_gram386_checked box17503_4_gram391_checked

private def box17503_4_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram384_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_4_gram396_run0 : Option (Grid 11) := box17503_4_gram396_run0Rows.map Grid.ofRows
private theorem box17503_4_gram396_run0_eq : (box17503_4_gram384_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_4_gram396_run0 := by decide +kernel

private theorem box17503_4_gram396_run : box17503_4_gram384_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_4_gram396_run0 :=
  box17503_4_gram396_run0_eq

private def box17503_4_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram396_run0 0 0 1 10 (170735203596235) false).map Grid.toRows)
private def box17503_4_gram396_left : Option (Grid 11) := box17503_4_gram396_leftRows.map Grid.ofRows
private theorem box17503_4_gram396_left_eq : splitChild? row17503Orientation.signs box17503_4_gram396_run0 0 0 1 10 (170735203596235) false = box17503_4_gram396_left := by decide +kernel

private def box17503_4_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram396_run0 0 0 1 10 (170735203596235) true).map Grid.toRows)
private def box17503_4_gram396_right : Option (Grid 11) := box17503_4_gram396_rightRows.map Grid.ofRows
private theorem box17503_4_gram396_right_eq : splitChild? row17503Orientation.signs box17503_4_gram396_run0 0 0 1 10 (170735203596235) true = box17503_4_gram396_right := by decide +kernel

private def box17503_4_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram396_left.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_4_gram397_run0 : Option (Grid 11) := box17503_4_gram397_run0Rows.map Grid.ofRows
private theorem box17503_4_gram397_run0_eq : (box17503_4_gram396_left.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_4_gram397_run0 := by decide +kernel

private theorem box17503_4_gram397_run : box17503_4_gram396_left.bind (run row17503Orientation.signs 1 0x51a4) = box17503_4_gram397_run0 :=
  box17503_4_gram397_run0_eq

private def box17503_4_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram397_run0 0 0 8 10 (-119471492268052) false).map Grid.toRows)
private def box17503_4_gram397_left : Option (Grid 11) := box17503_4_gram397_leftRows.map Grid.ofRows
private theorem box17503_4_gram397_left_eq : splitChild? row17503Orientation.signs box17503_4_gram397_run0 0 0 8 10 (-119471492268052) false = box17503_4_gram397_left := by decide +kernel

private def box17503_4_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram397_run0 0 0 8 10 (-119471492268052) true).map Grid.toRows)
private def box17503_4_gram397_right : Option (Grid 11) := box17503_4_gram397_rightRows.map Grid.ofRows
private theorem box17503_4_gram397_right_eq : splitChild? row17503Orientation.signs box17503_4_gram397_run0 0 0 8 10 (-119471492268052) true = box17503_4_gram397_right := by decide +kernel

private def box17503_4_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram397_left.bind (run row17503Orientation.signs 3 0x82a591a484a1))).map Grid.toRows)
private def box17503_4_gram398_run0 : Option (Grid 11) := box17503_4_gram398_run0Rows.map Grid.ofRows
private theorem box17503_4_gram398_run0_eq : (box17503_4_gram397_left.bind (run row17503Orientation.signs 3 0x82a591a484a1)) = box17503_4_gram398_run0 := by decide +kernel

private theorem box17503_4_gram398_run : box17503_4_gram397_left.bind (run row17503Orientation.signs 3 0x82a591a484a1) = box17503_4_gram398_run0 :=
  box17503_4_gram398_run0_eq

private def box17503_4_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram398_run0 0 0 1 8 (72313296189828) false).map Grid.toRows)
private def box17503_4_gram398_left : Option (Grid 11) := box17503_4_gram398_leftRows.map Grid.ofRows
private theorem box17503_4_gram398_left_eq : splitChild? row17503Orientation.signs box17503_4_gram398_run0 0 0 1 8 (72313296189828) false = box17503_4_gram398_left := by decide +kernel

private def box17503_4_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram398_run0 0 0 1 8 (72313296189828) true).map Grid.toRows)
private def box17503_4_gram398_right : Option (Grid 11) := box17503_4_gram398_rightRows.map Grid.ofRows
private theorem box17503_4_gram398_right_eq : splitChild? row17503Orientation.signs box17503_4_gram398_run0 0 0 1 8 (72313296189828) true = box17503_4_gram398_right := by decide +kernel

private def box17503_4_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram398_left.bind (run row17503Orientation.signs 8 0x4296928164804280642092a4918460524281408184a050a8a081a04142104081218084a1a9818031))).map Grid.toRows)
private def box17503_4_gram399_run0 : Option (Grid 11) := box17503_4_gram399_run0Rows.map Grid.ofRows
private theorem box17503_4_gram399_run0_eq : (box17503_4_gram398_left.bind (run row17503Orientation.signs 8 0x4296928164804280642092a4918460524281408184a050a8a081a04142104081218084a1a9818031)) = box17503_4_gram399_run0 := by decide +kernel

private def box17503_4_gram399_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram399_run0.bind (run row17503Orientation.signs 8 0x4296928164804280642092a4918460524281408184a050a8))).map Grid.toRows)
private def box17503_4_gram399_run8 : Option (Grid 11) := box17503_4_gram399_run8Rows.map Grid.ofRows
private theorem box17503_4_gram399_run8_eq : (box17503_4_gram399_run0.bind (run row17503Orientation.signs 8 0x4296928164804280642092a4918460524281408184a050a8)) = box17503_4_gram399_run8 := by decide +kernel

private def box17503_4_gram399_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram399_run8.bind (run row17503Orientation.signs 4 0x4296928164804280))).map Grid.toRows)
private def box17503_4_gram399_run16 : Option (Grid 11) := box17503_4_gram399_run16Rows.map Grid.ofRows
private theorem box17503_4_gram399_run16_eq : (box17503_4_gram399_run8.bind (run row17503Orientation.signs 4 0x4296928164804280)) = box17503_4_gram399_run16 := by decide +kernel

private theorem box17503_4_gram399_run : box17503_4_gram398_left.bind (run row17503Orientation.signs 20 0x4296928164804280642092a4918460524281408184a050a8a081a04142104081218084a1a9818031) = box17503_4_gram399_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x4296928164804280642092a4918460524281408184a050a8a081a04142104081218084a1a9818031 box17503_4_gram399_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x4296928164804280642092a4918460524281408184a050a8 box17503_4_gram399_run8_eq (box17503_4_gram399_run16_eq))

def box17503_4_gram399 : Tree 11 := .close 20 0x4296928164804280642092a4918460524281408184a050a8a081a04142104081218084a1a9818031
private theorem box17503_4_gram399_checked : box17503_4_gram399.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram398_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram399_run (by decide +kernel)

private def box17503_4_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram398_right.bind (run row17503Orientation.signs 8 0xa2858231321040819041218091a484a1a98140818031))).map Grid.toRows)
private def box17503_4_gram400_run0 : Option (Grid 11) := box17503_4_gram400_run0Rows.map Grid.ofRows
private theorem box17503_4_gram400_run0_eq : (box17503_4_gram398_right.bind (run row17503Orientation.signs 8 0xa2858231321040819041218091a484a1a98140818031)) = box17503_4_gram400_run0 := by decide +kernel

private def box17503_4_gram400_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram400_run0.bind (run row17503Orientation.signs 3 0xa28582313210))).map Grid.toRows)
private def box17503_4_gram400_run8 : Option (Grid 11) := box17503_4_gram400_run8Rows.map Grid.ofRows
private theorem box17503_4_gram400_run8_eq : (box17503_4_gram400_run0.bind (run row17503Orientation.signs 3 0xa28582313210)) = box17503_4_gram400_run8 := by decide +kernel

private theorem box17503_4_gram400_run : box17503_4_gram398_right.bind (run row17503Orientation.signs 11 0xa2858231321040819041218091a484a1a98140818031) = box17503_4_gram400_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa2858231321040819041218091a484a1a98140818031 box17503_4_gram400_run0_eq (box17503_4_gram400_run8_eq)

private def box17503_4_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram400_run8 0 0 1 10 (157919275764189) false).map Grid.toRows)
private def box17503_4_gram400_left : Option (Grid 11) := box17503_4_gram400_leftRows.map Grid.ofRows
private theorem box17503_4_gram400_left_eq : splitChild? row17503Orientation.signs box17503_4_gram400_run8 0 0 1 10 (157919275764189) false = box17503_4_gram400_left := by decide +kernel

private def box17503_4_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram400_run8 0 0 1 10 (157919275764189) true).map Grid.toRows)
private def box17503_4_gram400_right : Option (Grid 11) := box17503_4_gram400_rightRows.map Grid.ofRows
private theorem box17503_4_gram400_right_eq : splitChild? row17503Orientation.signs box17503_4_gram400_run8 0 0 1 10 (157919275764189) true = box17503_4_gram400_right := by decide +kernel

private def box17503_4_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram400_left.bind (run row17503Orientation.signs 8 0xa940a920a285a08290529281408184a082a0958050a892a1a0819081a041))).map Grid.toRows)
private def box17503_4_gram401_run0 : Option (Grid 11) := box17503_4_gram401_run0Rows.map Grid.ofRows
private theorem box17503_4_gram401_run0_eq : (box17503_4_gram400_left.bind (run row17503Orientation.signs 8 0xa940a920a285a08290529281408184a082a0958050a892a1a0819081a041)) = box17503_4_gram401_run0 := by decide +kernel

private def box17503_4_gram401_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram401_run0.bind (run row17503Orientation.signs 7 0xa940a920a285a082905292814081))).map Grid.toRows)
private def box17503_4_gram401_run8 : Option (Grid 11) := box17503_4_gram401_run8Rows.map Grid.ofRows
private theorem box17503_4_gram401_run8_eq : (box17503_4_gram401_run0.bind (run row17503Orientation.signs 7 0xa940a920a285a082905292814081)) = box17503_4_gram401_run8 := by decide +kernel

private theorem box17503_4_gram401_run : box17503_4_gram400_left.bind (run row17503Orientation.signs 15 0xa940a920a285a08290529281408184a082a0958050a892a1a0819081a041) = box17503_4_gram401_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa940a920a285a08290529281408184a082a0958050a892a1a0819081a041 box17503_4_gram401_run0_eq (box17503_4_gram401_run8_eq)

def box17503_4_gram401 : Tree 11 := .close 15 0xa940a920a285a08290529281408184a082a0958050a892a1a0819081a041
private theorem box17503_4_gram401_checked : box17503_4_gram401.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram400_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram401_run (by decide +kernel)

private def box17503_4_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram400_right.bind (run row17503Orientation.signs 8 0xa932a2919381a941a321918021808230321032a921a9a28591a4905292a19381a94182319180321091a495a3905292a19381a98050a8a2859081a0418231a321218091a495a3504354a19381438140818231a980321053a851a884a19081a041a3212180))).map Grid.toRows)
private def box17503_4_gram402_run0 : Option (Grid 11) := box17503_4_gram402_run0Rows.map Grid.ofRows
private theorem box17503_4_gram402_run0_eq : (box17503_4_gram400_right.bind (run row17503Orientation.signs 8 0xa932a2919381a941a321918021808230321032a921a9a28591a4905292a19381a94182319180321091a495a3905292a19381a98050a8a2859081a0418231a321218091a495a3504354a19381438140818231a980321053a851a884a19081a041a3212180)) = box17503_4_gram402_run0 := by decide +kernel

private def box17503_4_gram402_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram402_run0.bind (run row17503Orientation.signs 8 0xa932a2919381a941a321918021808230321032a921a9a28591a4905292a19381a94182319180321091a495a3905292a19381a98050a8a2859081a0418231a321218091a495a3504354a19381438140818231a980))).map Grid.toRows)
private def box17503_4_gram402_run8 : Option (Grid 11) := box17503_4_gram402_run8Rows.map Grid.ofRows
private theorem box17503_4_gram402_run8_eq : (box17503_4_gram402_run0.bind (run row17503Orientation.signs 8 0xa932a2919381a941a321918021808230321032a921a9a28591a4905292a19381a94182319180321091a495a3905292a19381a98050a8a2859081a0418231a321218091a495a3504354a19381438140818231a980)) = box17503_4_gram402_run8 := by decide +kernel

private def box17503_4_gram402_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram402_run8.bind (run row17503Orientation.signs 8 0xa932a2919381a941a321918021808230321032a921a9a28591a4905292a19381a94182319180321091a495a3905292a19381a98050a8a2859081a0418231a321218091a4))).map Grid.toRows)
private def box17503_4_gram402_run16 : Option (Grid 11) := box17503_4_gram402_run16Rows.map Grid.ofRows
private theorem box17503_4_gram402_run16_eq : (box17503_4_gram402_run8.bind (run row17503Orientation.signs 8 0xa932a2919381a941a321918021808230321032a921a9a28591a4905292a19381a94182319180321091a495a3905292a19381a98050a8a2859081a0418231a321218091a4)) = box17503_4_gram402_run16 := by decide +kernel

private def box17503_4_gram402_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram402_run16.bind (run row17503Orientation.signs 8 0xa932a2919381a941a321918021808230321032a921a9a28591a4905292a19381a94182319180321091a495a3905292a19381a980))).map Grid.toRows)
private def box17503_4_gram402_run24 : Option (Grid 11) := box17503_4_gram402_run24Rows.map Grid.ofRows
private theorem box17503_4_gram402_run24_eq : (box17503_4_gram402_run16.bind (run row17503Orientation.signs 8 0xa932a2919381a941a321918021808230321032a921a9a28591a4905292a19381a94182319180321091a495a3905292a19381a980)) = box17503_4_gram402_run24 := by decide +kernel

private def box17503_4_gram402_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram402_run24.bind (run row17503Orientation.signs 8 0xa932a2919381a941a321918021808230321032a921a9a28591a4905292a19381a9418231))).map Grid.toRows)
private def box17503_4_gram402_run32 : Option (Grid 11) := box17503_4_gram402_run32Rows.map Grid.ofRows
private theorem box17503_4_gram402_run32_eq : (box17503_4_gram402_run24.bind (run row17503Orientation.signs 8 0xa932a2919381a941a321918021808230321032a921a9a28591a4905292a19381a9418231)) = box17503_4_gram402_run32 := by decide +kernel

private def box17503_4_gram402_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram402_run32.bind (run row17503Orientation.signs 8 0xa932a2919381a941a321918021808230321032a9))).map Grid.toRows)
private def box17503_4_gram402_run40 : Option (Grid 11) := box17503_4_gram402_run40Rows.map Grid.ofRows
private theorem box17503_4_gram402_run40_eq : (box17503_4_gram402_run32.bind (run row17503Orientation.signs 8 0xa932a2919381a941a321918021808230321032a9)) = box17503_4_gram402_run40 := by decide +kernel

private def box17503_4_gram402_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram402_run40.bind (run row17503Orientation.signs 2 0xa932a291))).map Grid.toRows)
private def box17503_4_gram402_run48 : Option (Grid 11) := box17503_4_gram402_run48Rows.map Grid.ofRows
private theorem box17503_4_gram402_run48_eq : (box17503_4_gram402_run40.bind (run row17503Orientation.signs 2 0xa932a291)) = box17503_4_gram402_run48 := by decide +kernel

private theorem box17503_4_gram402_run : box17503_4_gram400_right.bind (run row17503Orientation.signs 50 0xa932a2919381a941a321918021808230321032a921a9a28591a4905292a19381a94182319180321091a495a3905292a19381a98050a8a2859081a0418231a321218091a495a3504354a19381438140818231a980321053a851a884a19081a041a3212180) = box17503_4_gram402_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0xa932a2919381a941a321918021808230321032a921a9a28591a4905292a19381a94182319180321091a495a3905292a19381a98050a8a2859081a0418231a321218091a495a3504354a19381438140818231a980321053a851a884a19081a041a3212180 box17503_4_gram402_run0_eq (run_from_eq row17503Orientation.signs 8 34 0xa932a2919381a941a321918021808230321032a921a9a28591a4905292a19381a94182319180321091a495a3905292a19381a98050a8a2859081a0418231a321218091a495a3504354a19381438140818231a980 box17503_4_gram402_run8_eq (run_from_eq row17503Orientation.signs 8 26 0xa932a2919381a941a321918021808230321032a921a9a28591a4905292a19381a94182319180321091a495a3905292a19381a98050a8a2859081a0418231a321218091a4 box17503_4_gram402_run16_eq (run_from_eq row17503Orientation.signs 8 18 0xa932a2919381a941a321918021808230321032a921a9a28591a4905292a19381a94182319180321091a495a3905292a19381a980 box17503_4_gram402_run24_eq (run_from_eq row17503Orientation.signs 8 10 0xa932a2919381a941a321918021808230321032a921a9a28591a4905292a19381a9418231 box17503_4_gram402_run32_eq (run_from_eq row17503Orientation.signs 8 2 0xa932a2919381a941a321918021808230321032a9 box17503_4_gram402_run40_eq (box17503_4_gram402_run48_eq))))))

def box17503_4_gram402 : Tree 11 := .close 50 0xa932a2919381a941a321918021808230321032a921a9a28591a4905292a19381a94182319180321091a495a3905292a19381a98050a8a2859081a0418231a321218091a495a3504354a19381438140818231a980321053a851a884a19081a041a3212180
private theorem box17503_4_gram402_checked : box17503_4_gram402.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram400_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram402_run (by decide +kernel)

def box17503_4_gram400 : Tree 11 := .split 11 0xa2858231321040819041218091a484a1a98140818031 1 10 (157919275764189) box17503_4_gram401 box17503_4_gram402
private theorem box17503_4_gram400_checked : box17503_4_gram400.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram398_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram400_run box17503_4_gram400_left_eq box17503_4_gram400_right_eq box17503_4_gram401_checked box17503_4_gram402_checked

def box17503_4_gram398 : Tree 11 := .split 3 0x82a591a484a1 1 8 (72313296189828) box17503_4_gram399 box17503_4_gram400
private theorem box17503_4_gram398_checked : box17503_4_gram398.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram397_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram398_run box17503_4_gram398_left_eq box17503_4_gram398_right_eq box17503_4_gram399_checked box17503_4_gram400_checked

private theorem box17503_4_gram403_run : box17503_4_gram397_right.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram397_right :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram397_right

private def box17503_4_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram397_right 0 0 1 8 (72313296189828) false).map Grid.toRows)
private def box17503_4_gram403_left : Option (Grid 11) := box17503_4_gram403_leftRows.map Grid.ofRows
private theorem box17503_4_gram403_left_eq : splitChild? row17503Orientation.signs box17503_4_gram397_right 0 0 1 8 (72313296189828) false = box17503_4_gram403_left := by decide +kernel

private def box17503_4_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram397_right 0 0 1 8 (72313296189828) true).map Grid.toRows)
private def box17503_4_gram403_right : Option (Grid 11) := box17503_4_gram403_rightRows.map Grid.ofRows
private theorem box17503_4_gram403_right_eq : splitChild? row17503Orientation.signs box17503_4_gram397_right 0 0 1 8 (72313296189828) true = box17503_4_gram403_right := by decide +kernel

private def box17503_4_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram403_left.bind (run row17503Orientation.signs 8 0x905292819081923182a032a021a09580a340a2859384918490844381904184a082a0a250431050a891a440a1a0818031))).map Grid.toRows)
private def box17503_4_gram404_run0 : Option (Grid 11) := box17503_4_gram404_run0Rows.map Grid.ofRows
private theorem box17503_4_gram404_run0_eq : (box17503_4_gram403_left.bind (run row17503Orientation.signs 8 0x905292819081923182a032a021a09580a340a2859384918490844381904184a082a0a250431050a891a440a1a0818031)) = box17503_4_gram404_run0 := by decide +kernel

private def box17503_4_gram404_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram404_run0.bind (run row17503Orientation.signs 8 0x905292819081923182a032a021a09580a340a2859384918490844381904184a0))).map Grid.toRows)
private def box17503_4_gram404_run8 : Option (Grid 11) := box17503_4_gram404_run8Rows.map Grid.ofRows
private theorem box17503_4_gram404_run8_eq : (box17503_4_gram404_run0.bind (run row17503Orientation.signs 8 0x905292819081923182a032a021a09580a340a2859384918490844381904184a0)) = box17503_4_gram404_run8 := by decide +kernel

private def box17503_4_gram404_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram404_run8.bind (run row17503Orientation.signs 8 0x905292819081923182a032a021a09580))).map Grid.toRows)
private def box17503_4_gram404_run16 : Option (Grid 11) := box17503_4_gram404_run16Rows.map Grid.ofRows
private theorem box17503_4_gram404_run16_eq : (box17503_4_gram404_run8.bind (run row17503Orientation.signs 8 0x905292819081923182a032a021a09580)) = box17503_4_gram404_run16 := by decide +kernel

private theorem box17503_4_gram404_run : box17503_4_gram403_left.bind (run row17503Orientation.signs 24 0x905292819081923182a032a021a09580a340a2859384918490844381904184a082a0a250431050a891a440a1a0818031) = box17503_4_gram404_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x905292819081923182a032a021a09580a340a2859384918490844381904184a082a0a250431050a891a440a1a0818031 box17503_4_gram404_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x905292819081923182a032a021a09580a340a2859384918490844381904184a0 box17503_4_gram404_run8_eq (box17503_4_gram404_run16_eq))

def box17503_4_gram404 : Tree 11 := .close 24 0x905292819081923182a032a021a09580a340a2859384918490844381904184a082a0a250431050a891a440a1a0818031
private theorem box17503_4_gram404_checked : box17503_4_gram404.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram403_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram404_run (by decide +kernel)

private def box17503_4_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram403_right.bind (run row17503Orientation.signs 3 0x408184a18031))).map Grid.toRows)
private def box17503_4_gram405_run0 : Option (Grid 11) := box17503_4_gram405_run0Rows.map Grid.ofRows
private theorem box17503_4_gram405_run0_eq : (box17503_4_gram403_right.bind (run row17503Orientation.signs 3 0x408184a18031)) = box17503_4_gram405_run0 := by decide +kernel

private theorem box17503_4_gram405_run : box17503_4_gram403_right.bind (run row17503Orientation.signs 3 0x408184a18031) = box17503_4_gram405_run0 :=
  box17503_4_gram405_run0_eq

private def box17503_4_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram405_run0 0 0 8 10 (-106655564436006) false).map Grid.toRows)
private def box17503_4_gram405_left : Option (Grid 11) := box17503_4_gram405_leftRows.map Grid.ofRows
private theorem box17503_4_gram405_left_eq : splitChild? row17503Orientation.signs box17503_4_gram405_run0 0 0 8 10 (-106655564436006) false = box17503_4_gram405_left := by decide +kernel

private def box17503_4_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram405_run0 0 0 8 10 (-106655564436006) true).map Grid.toRows)
private def box17503_4_gram405_right : Option (Grid 11) := box17503_4_gram405_rightRows.map Grid.ofRows
private theorem box17503_4_gram405_right_eq : splitChild? row17503Orientation.signs box17503_4_gram405_run0 0 0 8 10 (-106655564436006) true = box17503_4_gram405_right := by decide +kernel

private def box17503_4_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram405_left.bind (run row17503Orientation.signs 8 0x90814081918484a0a081a0414081904182a591a484a1a981))).map Grid.toRows)
private def box17503_4_gram406_run0 : Option (Grid 11) := box17503_4_gram406_run0Rows.map Grid.ofRows
private theorem box17503_4_gram406_run0_eq : (box17503_4_gram405_left.bind (run row17503Orientation.signs 8 0x90814081918484a0a081a0414081904182a591a484a1a981)) = box17503_4_gram406_run0 := by decide +kernel

private def box17503_4_gram406_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram406_run0.bind (run row17503Orientation.signs 4 0x90814081918484a0))).map Grid.toRows)
private def box17503_4_gram406_run8 : Option (Grid 11) := box17503_4_gram406_run8Rows.map Grid.ofRows
private theorem box17503_4_gram406_run8_eq : (box17503_4_gram406_run0.bind (run row17503Orientation.signs 4 0x90814081918484a0)) = box17503_4_gram406_run8 := by decide +kernel

private theorem box17503_4_gram406_run : box17503_4_gram405_left.bind (run row17503Orientation.signs 12 0x90814081918484a0a081a0414081904182a591a484a1a981) = box17503_4_gram406_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x90814081918484a0a081a0414081904182a591a484a1a981 box17503_4_gram406_run0_eq (box17503_4_gram406_run8_eq)

private def box17503_4_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram406_run8 0 0 1 10 (157919275764189) false).map Grid.toRows)
private def box17503_4_gram406_left : Option (Grid 11) := box17503_4_gram406_leftRows.map Grid.ofRows
private theorem box17503_4_gram406_left_eq : splitChild? row17503Orientation.signs box17503_4_gram406_run8 0 0 1 10 (157919275764189) false = box17503_4_gram406_left := by decide +kernel

private def box17503_4_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram406_run8 0 0 1 10 (157919275764189) true).map Grid.toRows)
private def box17503_4_gram406_right : Option (Grid 11) := box17503_4_gram406_rightRows.map Grid.ofRows
private theorem box17503_4_gram406_right_eq : splitChild? row17503Orientation.signs box17503_4_gram406_run8 0 0 1 10 (157919275764189) true = box17503_4_gram406_right := by decide +kernel

private def box17503_4_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram406_left.bind (run row17503Orientation.signs 8 0x8120821021a9a285918484a082a0a9802180a250215051a850a8a081))).map Grid.toRows)
private def box17503_4_gram407_run0 : Option (Grid 11) := box17503_4_gram407_run0Rows.map Grid.ofRows
private theorem box17503_4_gram407_run0_eq : (box17503_4_gram406_left.bind (run row17503Orientation.signs 8 0x8120821021a9a285918484a082a0a9802180a250215051a850a8a081)) = box17503_4_gram407_run0 := by decide +kernel

private def box17503_4_gram407_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram407_run0.bind (run row17503Orientation.signs 6 0x8120821021a9a285918484a0))).map Grid.toRows)
private def box17503_4_gram407_run8 : Option (Grid 11) := box17503_4_gram407_run8Rows.map Grid.ofRows
private theorem box17503_4_gram407_run8_eq : (box17503_4_gram407_run0.bind (run row17503Orientation.signs 6 0x8120821021a9a285918484a0)) = box17503_4_gram407_run8 := by decide +kernel

private theorem box17503_4_gram407_run : box17503_4_gram406_left.bind (run row17503Orientation.signs 14 0x8120821021a9a285918484a082a0a9802180a250215051a850a8a081) = box17503_4_gram407_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x8120821021a9a285918484a082a0a9802180a250215051a850a8a081 box17503_4_gram407_run0_eq (box17503_4_gram407_run8_eq)

def box17503_4_gram407 : Tree 11 := .close 14 0x8120821021a9a285918484a082a0a9802180a250215051a850a8a081
private theorem box17503_4_gram407_checked : box17503_4_gram407.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram406_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram407_run (by decide +kernel)

private def box17503_4_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram406_right.bind (run row17503Orientation.signs 8 0x90a290529281a285928582a0a98095802180a250215051a850a8a041))).map Grid.toRows)
private def box17503_4_gram408_run0 : Option (Grid 11) := box17503_4_gram408_run0Rows.map Grid.ofRows
private theorem box17503_4_gram408_run0_eq : (box17503_4_gram406_right.bind (run row17503Orientation.signs 8 0x90a290529281a285928582a0a98095802180a250215051a850a8a041)) = box17503_4_gram408_run0 := by decide +kernel

private def box17503_4_gram408_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram408_run0.bind (run row17503Orientation.signs 6 0x90a290529281a285928582a0))).map Grid.toRows)
private def box17503_4_gram408_run8 : Option (Grid 11) := box17503_4_gram408_run8Rows.map Grid.ofRows
private theorem box17503_4_gram408_run8_eq : (box17503_4_gram408_run0.bind (run row17503Orientation.signs 6 0x90a290529281a285928582a0)) = box17503_4_gram408_run8 := by decide +kernel

private theorem box17503_4_gram408_run : box17503_4_gram406_right.bind (run row17503Orientation.signs 14 0x90a290529281a285928582a0a98095802180a250215051a850a8a041) = box17503_4_gram408_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x90a290529281a285928582a0a98095802180a250215051a850a8a041 box17503_4_gram408_run0_eq (box17503_4_gram408_run8_eq)

def box17503_4_gram408 : Tree 11 := .close 14 0x90a290529281a285928582a0a98095802180a250215051a850a8a041
private theorem box17503_4_gram408_checked : box17503_4_gram408.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram406_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram408_run (by decide +kernel)

def box17503_4_gram406 : Tree 11 := .split 12 0x90814081918484a0a081a0414081904182a591a484a1a981 1 10 (157919275764189) box17503_4_gram407 box17503_4_gram408
private theorem box17503_4_gram406_checked : box17503_4_gram406.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram405_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram406_run box17503_4_gram406_left_eq box17503_4_gram406_right_eq box17503_4_gram407_checked box17503_4_gram408_checked

private def box17503_4_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram405_right.bind (run row17503Orientation.signs 8 0xa4204298a2854081924184a082a042a021a0a2859184408184a082a0a25050a8a081))).map Grid.toRows)
private def box17503_4_gram409_run0 : Option (Grid 11) := box17503_4_gram409_run0Rows.map Grid.ofRows
private theorem box17503_4_gram409_run0_eq : (box17503_4_gram405_right.bind (run row17503Orientation.signs 8 0xa4204298a2854081924184a082a042a021a0a2859184408184a082a0a25050a8a081)) = box17503_4_gram409_run0 := by decide +kernel

private def box17503_4_gram409_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram409_run0.bind (run row17503Orientation.signs 8 0xa4204298a2854081924184a082a042a021a0))).map Grid.toRows)
private def box17503_4_gram409_run8 : Option (Grid 11) := box17503_4_gram409_run8Rows.map Grid.ofRows
private theorem box17503_4_gram409_run8_eq : (box17503_4_gram409_run0.bind (run row17503Orientation.signs 8 0xa4204298a2854081924184a082a042a021a0)) = box17503_4_gram409_run8 := by decide +kernel

private def box17503_4_gram409_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram409_run8.bind (run row17503Orientation.signs 1 0xa420))).map Grid.toRows)
private def box17503_4_gram409_run16 : Option (Grid 11) := box17503_4_gram409_run16Rows.map Grid.ofRows
private theorem box17503_4_gram409_run16_eq : (box17503_4_gram409_run8.bind (run row17503Orientation.signs 1 0xa420)) = box17503_4_gram409_run16 := by decide +kernel

private theorem box17503_4_gram409_run : box17503_4_gram405_right.bind (run row17503Orientation.signs 17 0xa4204298a2854081924184a082a042a021a0a2859184408184a082a0a25050a8a081) = box17503_4_gram409_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa4204298a2854081924184a082a042a021a0a2859184408184a082a0a25050a8a081 box17503_4_gram409_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa4204298a2854081924184a082a042a021a0 box17503_4_gram409_run8_eq (box17503_4_gram409_run16_eq))

def box17503_4_gram409 : Tree 11 := .close 17 0xa4204298a2854081924184a082a042a021a0a2859184408184a082a0a25050a8a081
private theorem box17503_4_gram409_checked : box17503_4_gram409.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram405_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram409_run (by decide +kernel)

def box17503_4_gram405 : Tree 11 := .split 3 0x408184a18031 8 10 (-106655564436006) box17503_4_gram406 box17503_4_gram409
private theorem box17503_4_gram405_checked : box17503_4_gram405.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram403_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram405_run box17503_4_gram405_left_eq box17503_4_gram405_right_eq box17503_4_gram406_checked box17503_4_gram409_checked

def box17503_4_gram403 : Tree 11 := .split 0 0x0 1 8 (72313296189828) box17503_4_gram404 box17503_4_gram405
private theorem box17503_4_gram403_checked : box17503_4_gram403.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram397_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram403_run box17503_4_gram403_left_eq box17503_4_gram403_right_eq box17503_4_gram404_checked box17503_4_gram405_checked

def box17503_4_gram397 : Tree 11 := .split 1 0x51a4 8 10 (-119471492268052) box17503_4_gram398 box17503_4_gram403
private theorem box17503_4_gram397_checked : box17503_4_gram397.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram396_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram397_run box17503_4_gram397_left_eq box17503_4_gram397_right_eq box17503_4_gram398_checked box17503_4_gram403_checked

private def box17503_4_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram396_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_4_gram410_run0 : Option (Grid 11) := box17503_4_gram410_run0Rows.map Grid.ofRows
private theorem box17503_4_gram410_run0_eq : (box17503_4_gram396_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_4_gram410_run0 := by decide +kernel

private theorem box17503_4_gram410_run : box17503_4_gram396_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_4_gram410_run0 :=
  box17503_4_gram410_run0_eq

private def box17503_4_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram410_run0 0 0 8 10 (-119471492268052) false).map Grid.toRows)
private def box17503_4_gram410_left : Option (Grid 11) := box17503_4_gram410_leftRows.map Grid.ofRows
private theorem box17503_4_gram410_left_eq : splitChild? row17503Orientation.signs box17503_4_gram410_run0 0 0 8 10 (-119471492268052) false = box17503_4_gram410_left := by decide +kernel

private def box17503_4_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram410_run0 0 0 8 10 (-119471492268052) true).map Grid.toRows)
private def box17503_4_gram410_right : Option (Grid 11) := box17503_4_gram410_rightRows.map Grid.ofRows
private theorem box17503_4_gram410_right_eq : splitChild? row17503Orientation.signs box17503_4_gram410_run0 0 0 8 10 (-119471492268052) true = box17503_4_gram410_right := by decide +kernel

private def box17503_4_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram410_left.bind (run row17503Orientation.signs 8 0x91a4a98191a4a981408182a5a28591a484a1))).map Grid.toRows)
private def box17503_4_gram411_run0 : Option (Grid 11) := box17503_4_gram411_run0Rows.map Grid.ofRows
private theorem box17503_4_gram411_run0_eq : (box17503_4_gram410_left.bind (run row17503Orientation.signs 8 0x91a4a98191a4a981408182a5a28591a484a1)) = box17503_4_gram411_run0 := by decide +kernel

private def box17503_4_gram411_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram411_run0.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_4_gram411_run8 : Option (Grid 11) := box17503_4_gram411_run8Rows.map Grid.ofRows
private theorem box17503_4_gram411_run8_eq : (box17503_4_gram411_run0.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_4_gram411_run8 := by decide +kernel

private theorem box17503_4_gram411_run : box17503_4_gram410_left.bind (run row17503Orientation.signs 9 0x91a4a98191a4a981408182a5a28591a484a1) = box17503_4_gram411_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x91a4a98191a4a981408182a5a28591a484a1 box17503_4_gram411_run0_eq (box17503_4_gram411_run8_eq)

private def box17503_4_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram411_run8 0 0 1 8 (72313296189828) false).map Grid.toRows)
private def box17503_4_gram411_left : Option (Grid 11) := box17503_4_gram411_leftRows.map Grid.ofRows
private theorem box17503_4_gram411_left_eq : splitChild? row17503Orientation.signs box17503_4_gram411_run8 0 0 1 8 (72313296189828) false = box17503_4_gram411_left := by decide +kernel

private def box17503_4_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram411_run8 0 0 1 8 (72313296189828) true).map Grid.toRows)
private def box17503_4_gram411_right : Option (Grid 11) := box17503_4_gram411_rightRows.map Grid.ofRows
private theorem box17503_4_gram411_right_eq : splitChild? row17503Orientation.signs box17503_4_gram411_run8 0 0 1 8 (72313296189828) true = box17503_4_gram411_right := by decide +kernel

private def box17503_4_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram411_left.bind (run row17503Orientation.signs 8 0x82919281827172619180218082406120429691a4619490524081a941849091802180642042814081849095a382a390526052938192812180321050a895a382a35043a28591a454a382a3a25354a1a321a980218043104210321053a892a382a35183a253938190814081a071a321a9802180321053a891a484a1a981a38190817081904180312180))).map Grid.toRows)
private def box17503_4_gram412_run0 : Option (Grid 11) := box17503_4_gram412_run0Rows.map Grid.ofRows
private theorem box17503_4_gram412_run0_eq : (box17503_4_gram411_left.bind (run row17503Orientation.signs 8 0x82919281827172619180218082406120429691a4619490524081a941849091802180642042814081849095a382a390526052938192812180321050a895a382a35043a28591a454a382a3a25354a1a321a980218043104210321053a892a382a35183a253938190814081a071a321a9802180321053a891a484a1a981a38190817081904180312180)) = box17503_4_gram412_run0 := by decide +kernel

private def box17503_4_gram412_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram412_run0.bind (run row17503Orientation.signs 8 0x82919281827172619180218082406120429691a4619490524081a941849091802180642042814081849095a382a390526052938192812180321050a895a382a35043a28591a454a382a3a25354a1a321a980218043104210321053a892a382a35183a253938190814081a071a321a9802180321053a891a4))).map Grid.toRows)
private def box17503_4_gram412_run8 : Option (Grid 11) := box17503_4_gram412_run8Rows.map Grid.ofRows
private theorem box17503_4_gram412_run8_eq : (box17503_4_gram412_run0.bind (run row17503Orientation.signs 8 0x82919281827172619180218082406120429691a4619490524081a941849091802180642042814081849095a382a390526052938192812180321050a895a382a35043a28591a454a382a3a25354a1a321a980218043104210321053a892a382a35183a253938190814081a071a321a9802180321053a891a4)) = box17503_4_gram412_run8 := by decide +kernel

private def box17503_4_gram412_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram412_run8.bind (run row17503Orientation.signs 8 0x82919281827172619180218082406120429691a4619490524081a941849091802180642042814081849095a382a390526052938192812180321050a895a382a35043a28591a454a382a3a25354a1a321a980218043104210321053a892a382a35183a25393819081))).map Grid.toRows)
private def box17503_4_gram412_run16 : Option (Grid 11) := box17503_4_gram412_run16Rows.map Grid.ofRows
private theorem box17503_4_gram412_run16_eq : (box17503_4_gram412_run8.bind (run row17503Orientation.signs 8 0x82919281827172619180218082406120429691a4619490524081a941849091802180642042814081849095a382a390526052938192812180321050a895a382a35043a28591a454a382a3a25354a1a321a980218043104210321053a892a382a35183a25393819081)) = box17503_4_gram412_run16 := by decide +kernel

private def box17503_4_gram412_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram412_run16.bind (run row17503Orientation.signs 8 0x82919281827172619180218082406120429691a4619490524081a941849091802180642042814081849095a382a390526052938192812180321050a895a382a35043a28591a454a382a3a25354a1a321a980218043104210))).map Grid.toRows)
private def box17503_4_gram412_run24 : Option (Grid 11) := box17503_4_gram412_run24Rows.map Grid.ofRows
private theorem box17503_4_gram412_run24_eq : (box17503_4_gram412_run16.bind (run row17503Orientation.signs 8 0x82919281827172619180218082406120429691a4619490524081a941849091802180642042814081849095a382a390526052938192812180321050a895a382a35043a28591a454a382a3a25354a1a321a980218043104210)) = box17503_4_gram412_run24 := by decide +kernel

private def box17503_4_gram412_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram412_run24.bind (run row17503Orientation.signs 8 0x82919281827172619180218082406120429691a4619490524081a941849091802180642042814081849095a382a390526052938192812180321050a895a382a35043a28591a454a3))).map Grid.toRows)
private def box17503_4_gram412_run32 : Option (Grid 11) := box17503_4_gram412_run32Rows.map Grid.ofRows
private theorem box17503_4_gram412_run32_eq : (box17503_4_gram412_run24.bind (run row17503Orientation.signs 8 0x82919281827172619180218082406120429691a4619490524081a941849091802180642042814081849095a382a390526052938192812180321050a895a382a35043a28591a454a3)) = box17503_4_gram412_run32 := by decide +kernel

private def box17503_4_gram412_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram412_run32.bind (run row17503Orientation.signs 8 0x82919281827172619180218082406120429691a4619490524081a941849091802180642042814081849095a382a390526052938192812180))).map Grid.toRows)
private def box17503_4_gram412_run40 : Option (Grid 11) := box17503_4_gram412_run40Rows.map Grid.ofRows
private theorem box17503_4_gram412_run40_eq : (box17503_4_gram412_run32.bind (run row17503Orientation.signs 8 0x82919281827172619180218082406120429691a4619490524081a941849091802180642042814081849095a382a390526052938192812180)) = box17503_4_gram412_run40 := by decide +kernel

private def box17503_4_gram412_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram412_run40.bind (run row17503Orientation.signs 8 0x82919281827172619180218082406120429691a4619490524081a941849091802180642042814081))).map Grid.toRows)
private def box17503_4_gram412_run48 : Option (Grid 11) := box17503_4_gram412_run48Rows.map Grid.ofRows
private theorem box17503_4_gram412_run48_eq : (box17503_4_gram412_run40.bind (run row17503Orientation.signs 8 0x82919281827172619180218082406120429691a4619490524081a941849091802180642042814081)) = box17503_4_gram412_run48 := by decide +kernel

private def box17503_4_gram412_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram412_run48.bind (run row17503Orientation.signs 8 0x82919281827172619180218082406120429691a461949052))).map Grid.toRows)
private def box17503_4_gram412_run56 : Option (Grid 11) := box17503_4_gram412_run56Rows.map Grid.ofRows
private theorem box17503_4_gram412_run56_eq : (box17503_4_gram412_run48.bind (run row17503Orientation.signs 8 0x82919281827172619180218082406120429691a461949052)) = box17503_4_gram412_run56 := by decide +kernel

private def box17503_4_gram412_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram412_run56.bind (run row17503Orientation.signs 4 0x8291928182717261))).map Grid.toRows)
private def box17503_4_gram412_run64 : Option (Grid 11) := box17503_4_gram412_run64Rows.map Grid.ofRows
private theorem box17503_4_gram412_run64_eq : (box17503_4_gram412_run56.bind (run row17503Orientation.signs 4 0x8291928182717261)) = box17503_4_gram412_run64 := by decide +kernel

private theorem box17503_4_gram412_run : box17503_4_gram411_left.bind (run row17503Orientation.signs 68 0x82919281827172619180218082406120429691a4619490524081a941849091802180642042814081849095a382a390526052938192812180321050a895a382a35043a28591a454a382a3a25354a1a321a980218043104210321053a892a382a35183a253938190814081a071a321a9802180321053a891a484a1a981a38190817081904180312180) = box17503_4_gram412_run64 :=
  run_from_eq row17503Orientation.signs 8 60 0x82919281827172619180218082406120429691a4619490524081a941849091802180642042814081849095a382a390526052938192812180321050a895a382a35043a28591a454a382a3a25354a1a321a980218043104210321053a892a382a35183a253938190814081a071a321a9802180321053a891a484a1a981a38190817081904180312180 box17503_4_gram412_run0_eq (run_from_eq row17503Orientation.signs 8 52 0x82919281827172619180218082406120429691a4619490524081a941849091802180642042814081849095a382a390526052938192812180321050a895a382a35043a28591a454a382a3a25354a1a321a980218043104210321053a892a382a35183a253938190814081a071a321a9802180321053a891a4 box17503_4_gram412_run8_eq (run_from_eq row17503Orientation.signs 8 44 0x82919281827172619180218082406120429691a4619490524081a941849091802180642042814081849095a382a390526052938192812180321050a895a382a35043a28591a454a382a3a25354a1a321a980218043104210321053a892a382a35183a25393819081 box17503_4_gram412_run16_eq (run_from_eq row17503Orientation.signs 8 36 0x82919281827172619180218082406120429691a4619490524081a941849091802180642042814081849095a382a390526052938192812180321050a895a382a35043a28591a454a382a3a25354a1a321a980218043104210 box17503_4_gram412_run24_eq (run_from_eq row17503Orientation.signs 8 28 0x82919281827172619180218082406120429691a4619490524081a941849091802180642042814081849095a382a390526052938192812180321050a895a382a35043a28591a454a3 box17503_4_gram412_run32_eq (run_from_eq row17503Orientation.signs 8 20 0x82919281827172619180218082406120429691a4619490524081a941849091802180642042814081849095a382a390526052938192812180 box17503_4_gram412_run40_eq (run_from_eq row17503Orientation.signs 8 12 0x82919281827172619180218082406120429691a4619490524081a941849091802180642042814081 box17503_4_gram412_run48_eq (run_from_eq row17503Orientation.signs 8 4 0x82919281827172619180218082406120429691a461949052 box17503_4_gram412_run56_eq (box17503_4_gram412_run64_eq))))))))

def box17503_4_gram412 : Tree 11 := .close 68 0x82919281827172619180218082406120429691a4619490524081a941849091802180642042814081849095a382a390526052938192812180321050a895a382a35043a28591a454a382a3a25354a1a321a980218043104210321053a892a382a35183a253938190814081a071a321a9802180321053a891a484a1a981a38190817081904180312180
private theorem box17503_4_gram412_checked : box17503_4_gram412.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram411_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram412_run (by decide +kernel)

private def box17503_4_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram411_right.bind (run row17503Orientation.signs 8 0x8291923182312130321032a921a9a28591a482a39381a941a3219180905292812180321050a882a35043a28591a454a382a3a25354a1a3212180321053a8519895a382a3a321a9802180a2539381908192318231321053a891a493814381218091a884a1a981a38190418031))).map Grid.toRows)
private def box17503_4_gram413_run0 : Option (Grid 11) := box17503_4_gram413_run0Rows.map Grid.ofRows
private theorem box17503_4_gram413_run0_eq : (box17503_4_gram411_right.bind (run row17503Orientation.signs 8 0x8291923182312130321032a921a9a28591a482a39381a941a3219180905292812180321050a882a35043a28591a454a382a3a25354a1a3212180321053a8519895a382a3a321a9802180a2539381908192318231321053a891a493814381218091a884a1a981a38190418031)) = box17503_4_gram413_run0 := by decide +kernel

private def box17503_4_gram413_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram413_run0.bind (run row17503Orientation.signs 8 0x8291923182312130321032a921a9a28591a482a39381a941a3219180905292812180321050a882a35043a28591a454a382a3a25354a1a3212180321053a8519895a382a3a321a9802180a2539381908192318231321053a891a49381))).map Grid.toRows)
private def box17503_4_gram413_run8 : Option (Grid 11) := box17503_4_gram413_run8Rows.map Grid.ofRows
private theorem box17503_4_gram413_run8_eq : (box17503_4_gram413_run0.bind (run row17503Orientation.signs 8 0x8291923182312130321032a921a9a28591a482a39381a941a3219180905292812180321050a882a35043a28591a454a382a3a25354a1a3212180321053a8519895a382a3a321a9802180a2539381908192318231321053a891a49381)) = box17503_4_gram413_run8 := by decide +kernel

private def box17503_4_gram413_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram413_run8.bind (run row17503Orientation.signs 8 0x8291923182312130321032a921a9a28591a482a39381a941a3219180905292812180321050a882a35043a28591a454a382a3a25354a1a3212180321053a8519895a382a3a321a9802180a253))).map Grid.toRows)
private def box17503_4_gram413_run16 : Option (Grid 11) := box17503_4_gram413_run16Rows.map Grid.ofRows
private theorem box17503_4_gram413_run16_eq : (box17503_4_gram413_run8.bind (run row17503Orientation.signs 8 0x8291923182312130321032a921a9a28591a482a39381a941a3219180905292812180321050a882a35043a28591a454a382a3a25354a1a3212180321053a8519895a382a3a321a9802180a253)) = box17503_4_gram413_run16 := by decide +kernel

private def box17503_4_gram413_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram413_run16.bind (run row17503Orientation.signs 8 0x8291923182312130321032a921a9a28591a482a39381a941a3219180905292812180321050a882a35043a28591a454a382a3a25354a1a32121803210))).map Grid.toRows)
private def box17503_4_gram413_run24 : Option (Grid 11) := box17503_4_gram413_run24Rows.map Grid.ofRows
private theorem box17503_4_gram413_run24_eq : (box17503_4_gram413_run16.bind (run row17503Orientation.signs 8 0x8291923182312130321032a921a9a28591a482a39381a941a3219180905292812180321050a882a35043a28591a454a382a3a25354a1a32121803210)) = box17503_4_gram413_run24 := by decide +kernel

private def box17503_4_gram413_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram413_run24.bind (run row17503Orientation.signs 8 0x8291923182312130321032a921a9a28591a482a39381a941a3219180905292812180321050a882a35043a285))).map Grid.toRows)
private def box17503_4_gram413_run32 : Option (Grid 11) := box17503_4_gram413_run32Rows.map Grid.ofRows
private theorem box17503_4_gram413_run32_eq : (box17503_4_gram413_run24.bind (run row17503Orientation.signs 8 0x8291923182312130321032a921a9a28591a482a39381a941a3219180905292812180321050a882a35043a285)) = box17503_4_gram413_run32 := by decide +kernel

private def box17503_4_gram413_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram413_run32.bind (run row17503Orientation.signs 8 0x8291923182312130321032a921a9a28591a482a39381a941a3219180))).map Grid.toRows)
private def box17503_4_gram413_run40 : Option (Grid 11) := box17503_4_gram413_run40Rows.map Grid.ofRows
private theorem box17503_4_gram413_run40_eq : (box17503_4_gram413_run32.bind (run row17503Orientation.signs 8 0x8291923182312130321032a921a9a28591a482a39381a941a3219180)) = box17503_4_gram413_run40 := by decide +kernel

private def box17503_4_gram413_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram413_run40.bind (run row17503Orientation.signs 6 0x8291923182312130321032a9))).map Grid.toRows)
private def box17503_4_gram413_run48 : Option (Grid 11) := box17503_4_gram413_run48Rows.map Grid.ofRows
private theorem box17503_4_gram413_run48_eq : (box17503_4_gram413_run40.bind (run row17503Orientation.signs 6 0x8291923182312130321032a9)) = box17503_4_gram413_run48 := by decide +kernel

private theorem box17503_4_gram413_run : box17503_4_gram411_right.bind (run row17503Orientation.signs 54 0x8291923182312130321032a921a9a28591a482a39381a941a3219180905292812180321050a882a35043a28591a454a382a3a25354a1a3212180321053a8519895a382a3a321a9802180a2539381908192318231321053a891a493814381218091a884a1a981a38190418031) = box17503_4_gram413_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0x8291923182312130321032a921a9a28591a482a39381a941a3219180905292812180321050a882a35043a28591a454a382a3a25354a1a3212180321053a8519895a382a3a321a9802180a2539381908192318231321053a891a493814381218091a884a1a981a38190418031 box17503_4_gram413_run0_eq (run_from_eq row17503Orientation.signs 8 38 0x8291923182312130321032a921a9a28591a482a39381a941a3219180905292812180321050a882a35043a28591a454a382a3a25354a1a3212180321053a8519895a382a3a321a9802180a2539381908192318231321053a891a49381 box17503_4_gram413_run8_eq (run_from_eq row17503Orientation.signs 8 30 0x8291923182312130321032a921a9a28591a482a39381a941a3219180905292812180321050a882a35043a28591a454a382a3a25354a1a3212180321053a8519895a382a3a321a9802180a253 box17503_4_gram413_run16_eq (run_from_eq row17503Orientation.signs 8 22 0x8291923182312130321032a921a9a28591a482a39381a941a3219180905292812180321050a882a35043a28591a454a382a3a25354a1a32121803210 box17503_4_gram413_run24_eq (run_from_eq row17503Orientation.signs 8 14 0x8291923182312130321032a921a9a28591a482a39381a941a3219180905292812180321050a882a35043a285 box17503_4_gram413_run32_eq (run_from_eq row17503Orientation.signs 8 6 0x8291923182312130321032a921a9a28591a482a39381a941a3219180 box17503_4_gram413_run40_eq (box17503_4_gram413_run48_eq))))))

def box17503_4_gram413 : Tree 11 := .close 54 0x8291923182312130321032a921a9a28591a482a39381a941a3219180905292812180321050a882a35043a28591a454a382a3a25354a1a3212180321053a8519895a382a3a321a9802180a2539381908192318231321053a891a493814381218091a884a1a981a38190418031
private theorem box17503_4_gram413_checked : box17503_4_gram413.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram411_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram413_run (by decide +kernel)

def box17503_4_gram411 : Tree 11 := .split 9 0x91a4a98191a4a981408182a5a28591a484a1 1 8 (72313296189828) box17503_4_gram412 box17503_4_gram413
private theorem box17503_4_gram411_checked : box17503_4_gram411.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram410_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram411_run box17503_4_gram411_left_eq box17503_4_gram411_right_eq box17503_4_gram412_checked box17503_4_gram413_checked

private theorem box17503_4_gram414_run : box17503_4_gram410_right.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram410_right :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram410_right

private def box17503_4_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram410_right 0 0 1 8 (72313296189828) false).map Grid.toRows)
private def box17503_4_gram414_left : Option (Grid 11) := box17503_4_gram414_leftRows.map Grid.ofRows
private theorem box17503_4_gram414_left_eq : splitChild? row17503Orientation.signs box17503_4_gram410_right 0 0 1 8 (72313296189828) false = box17503_4_gram414_left := by decide +kernel

private def box17503_4_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram410_right 0 0 1 8 (72313296189828) true).map Grid.toRows)
private def box17503_4_gram414_right : Option (Grid 11) := box17503_4_gram414_rightRows.map Grid.ofRows
private theorem box17503_4_gram414_right_eq : splitChild? row17503Orientation.signs box17503_4_gram410_right 0 0 1 8 (72313296189828) true = box17503_4_gram414_right := by decide +kernel

private def box17503_4_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram414_left.bind (run row17503Orientation.signs 8 0x809490a29052a042928140818431429692a491a442a0a98095802180642043109076a28590814081904184a082a042a021a0a28591a460529781408184a082a0a980a25050a8a0814081a07190418431431091a47081408187318031))).map Grid.toRows)
private def box17503_4_gram415_run0 : Option (Grid 11) := box17503_4_gram415_run0Rows.map Grid.ofRows
private theorem box17503_4_gram415_run0_eq : (box17503_4_gram414_left.bind (run row17503Orientation.signs 8 0x809490a29052a042928140818431429692a491a442a0a98095802180642043109076a28590814081904184a082a042a021a0a28591a460529781408184a082a0a980a25050a8a0814081a07190418431431091a47081408187318031)) = box17503_4_gram415_run0 := by decide +kernel

private def box17503_4_gram415_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram415_run0.bind (run row17503Orientation.signs 8 0x809490a29052a042928140818431429692a491a442a0a98095802180642043109076a28590814081904184a082a042a021a0a28591a460529781408184a082a0a980a25050a8a0814081a071))).map Grid.toRows)
private def box17503_4_gram415_run8 : Option (Grid 11) := box17503_4_gram415_run8Rows.map Grid.ofRows
private theorem box17503_4_gram415_run8_eq : (box17503_4_gram415_run0.bind (run row17503Orientation.signs 8 0x809490a29052a042928140818431429692a491a442a0a98095802180642043109076a28590814081904184a082a042a021a0a28591a460529781408184a082a0a980a25050a8a0814081a071)) = box17503_4_gram415_run8 := by decide +kernel

private def box17503_4_gram415_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram415_run8.bind (run row17503Orientation.signs 8 0x809490a29052a042928140818431429692a491a442a0a98095802180642043109076a28590814081904184a082a042a021a0a28591a4605297814081))).map Grid.toRows)
private def box17503_4_gram415_run16 : Option (Grid 11) := box17503_4_gram415_run16Rows.map Grid.ofRows
private theorem box17503_4_gram415_run16_eq : (box17503_4_gram415_run8.bind (run row17503Orientation.signs 8 0x809490a29052a042928140818431429692a491a442a0a98095802180642043109076a28590814081904184a082a042a021a0a28591a4605297814081)) = box17503_4_gram415_run16 := by decide +kernel

private def box17503_4_gram415_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram415_run16.bind (run row17503Orientation.signs 8 0x809490a29052a042928140818431429692a491a442a0a98095802180642043109076a28590814081904184a0))).map Grid.toRows)
private def box17503_4_gram415_run24 : Option (Grid 11) := box17503_4_gram415_run24Rows.map Grid.ofRows
private theorem box17503_4_gram415_run24_eq : (box17503_4_gram415_run16.bind (run row17503Orientation.signs 8 0x809490a29052a042928140818431429692a491a442a0a98095802180642043109076a28590814081904184a0)) = box17503_4_gram415_run24 := by decide +kernel

private def box17503_4_gram415_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram415_run24.bind (run row17503Orientation.signs 8 0x809490a29052a042928140818431429692a491a442a0a98095802180))).map Grid.toRows)
private def box17503_4_gram415_run32 : Option (Grid 11) := box17503_4_gram415_run32Rows.map Grid.ofRows
private theorem box17503_4_gram415_run32_eq : (box17503_4_gram415_run24.bind (run row17503Orientation.signs 8 0x809490a29052a042928140818431429692a491a442a0a98095802180)) = box17503_4_gram415_run32 := by decide +kernel

private def box17503_4_gram415_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram415_run32.bind (run row17503Orientation.signs 6 0x809490a29052a04292814081))).map Grid.toRows)
private def box17503_4_gram415_run40 : Option (Grid 11) := box17503_4_gram415_run40Rows.map Grid.ofRows
private theorem box17503_4_gram415_run40_eq : (box17503_4_gram415_run32.bind (run row17503Orientation.signs 6 0x809490a29052a04292814081)) = box17503_4_gram415_run40 := by decide +kernel

private theorem box17503_4_gram415_run : box17503_4_gram414_left.bind (run row17503Orientation.signs 46 0x809490a29052a042928140818431429692a491a442a0a98095802180642043109076a28590814081904184a082a042a021a0a28591a460529781408184a082a0a980a25050a8a0814081a07190418431431091a47081408187318031) = box17503_4_gram415_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x809490a29052a042928140818431429692a491a442a0a98095802180642043109076a28590814081904184a082a042a021a0a28591a460529781408184a082a0a980a25050a8a0814081a07190418431431091a47081408187318031 box17503_4_gram415_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x809490a29052a042928140818431429692a491a442a0a98095802180642043109076a28590814081904184a082a042a021a0a28591a460529781408184a082a0a980a25050a8a0814081a071 box17503_4_gram415_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x809490a29052a042928140818431429692a491a442a0a98095802180642043109076a28590814081904184a082a042a021a0a28591a4605297814081 box17503_4_gram415_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x809490a29052a042928140818431429692a491a442a0a98095802180642043109076a28590814081904184a0 box17503_4_gram415_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x809490a29052a042928140818431429692a491a442a0a98095802180 box17503_4_gram415_run32_eq (box17503_4_gram415_run40_eq)))))

def box17503_4_gram415 : Tree 11 := .close 46 0x809490a29052a042928140818431429692a491a442a0a98095802180642043109076a28590814081904184a082a042a021a0a28591a460529781408184a082a0a980a25050a8a0814081a07190418431431091a47081408187318031
private theorem box17503_4_gram415_checked : box17503_4_gram415.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram414_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram415_run (by decide +kernel)

private def box17503_4_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram414_right.bind (run row17503Orientation.signs 8 0x91a45083a98153a891a4a981a3818031))).map Grid.toRows)
private def box17503_4_gram416_run0 : Option (Grid 11) := box17503_4_gram416_run0Rows.map Grid.ofRows
private theorem box17503_4_gram416_run0_eq : (box17503_4_gram414_right.bind (run row17503Orientation.signs 8 0x91a45083a98153a891a4a981a3818031)) = box17503_4_gram416_run0 := by decide +kernel

private theorem box17503_4_gram416_run : box17503_4_gram414_right.bind (run row17503Orientation.signs 8 0x91a45083a98153a891a4a981a3818031) = box17503_4_gram416_run0 :=
  box17503_4_gram416_run0_eq

private def box17503_4_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram416_run0 0 0 1 10 (183551131428281) false).map Grid.toRows)
private def box17503_4_gram416_left : Option (Grid 11) := box17503_4_gram416_leftRows.map Grid.ofRows
private theorem box17503_4_gram416_left_eq : splitChild? row17503Orientation.signs box17503_4_gram416_run0 0 0 1 10 (183551131428281) false = box17503_4_gram416_left := by decide +kernel

private def box17503_4_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram416_run0 0 0 1 10 (183551131428281) true).map Grid.toRows)
private def box17503_4_gram416_right : Option (Grid 11) := box17503_4_gram416_rightRows.map Grid.ofRows
private theorem box17503_4_gram416_right_eq : splitChild? row17503Orientation.signs box17503_4_gram416_run0 0 0 1 10 (183551131428281) true = box17503_4_gram416_right := by decide +kernel

private def box17503_4_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram416_left.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a9418490918091a490529281a980958092a190812180a28591a482a021a0a980a2859081904182a0a25050a891a484a140a1a981a081a031))).map Grid.toRows)
private def box17503_4_gram417_run0 : Option (Grid 11) := box17503_4_gram417_run0Rows.map Grid.ofRows
private theorem box17503_4_gram417_run0_eq : (box17503_4_gram416_left.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a9418490918091a490529281a980958092a190812180a28591a482a021a0a980a2859081904182a0a25050a891a484a140a1a981a081a031)) = box17503_4_gram417_run0 := by decide +kernel

private def box17503_4_gram417_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram417_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a9418490918091a490529281a980958092a190812180a28591a482a021a0a980a2859081904182a0))).map Grid.toRows)
private def box17503_4_gram417_run8 : Option (Grid 11) := box17503_4_gram417_run8Rows.map Grid.ofRows
private theorem box17503_4_gram417_run8_eq : (box17503_4_gram417_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a9418490918091a490529281a980958092a190812180a28591a482a021a0a980a2859081904182a0)) = box17503_4_gram417_run8 := by decide +kernel

private def box17503_4_gram417_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram417_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a9418490918091a490529281a980958092a190812180a285))).map Grid.toRows)
private def box17503_4_gram417_run16 : Option (Grid 11) := box17503_4_gram417_run16Rows.map Grid.ofRows
private theorem box17503_4_gram417_run16_eq : (box17503_4_gram417_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a9418490918091a490529281a980958092a190812180a285)) = box17503_4_gram417_run16 := by decide +kernel

private def box17503_4_gram417_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram417_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a9418490918091a4))).map Grid.toRows)
private def box17503_4_gram417_run24 : Option (Grid 11) := box17503_4_gram417_run24Rows.map Grid.ofRows
private theorem box17503_4_gram417_run24_eq : (box17503_4_gram417_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a9418490918091a4)) = box17503_4_gram417_run24 := by decide +kernel

private def box17503_4_gram417_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram417_run24.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_4_gram417_run32 : Option (Grid 11) := box17503_4_gram417_run32Rows.map Grid.ofRows
private theorem box17503_4_gram417_run32_eq : (box17503_4_gram417_run24.bind (run row17503Orientation.signs 1 0x8094)) = box17503_4_gram417_run32 := by decide +kernel

private theorem box17503_4_gram417_run : box17503_4_gram416_left.bind (run row17503Orientation.signs 33 0x809490a2905292a14081a9418490918091a490529281a980958092a190812180a28591a482a021a0a980a2859081904182a0a25050a891a484a140a1a981a081a031) = box17503_4_gram417_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x809490a2905292a14081a9418490918091a490529281a980958092a190812180a28591a482a021a0a980a2859081904182a0a25050a891a484a140a1a981a081a031 box17503_4_gram417_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x809490a2905292a14081a9418490918091a490529281a980958092a190812180a28591a482a021a0a980a2859081904182a0 box17503_4_gram417_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x809490a2905292a14081a9418490918091a490529281a980958092a190812180a285 box17503_4_gram417_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x809490a2905292a14081a9418490918091a4 box17503_4_gram417_run24_eq (box17503_4_gram417_run32_eq))))

def box17503_4_gram417 : Tree 11 := .close 33 0x809490a2905292a14081a9418490918091a490529281a980958092a190812180a28591a482a021a0a980a2859081904182a0a25050a891a484a140a1a981a081a031
private theorem box17503_4_gram417_checked : box17503_4_gram417.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram416_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram417_run (by decide +kernel)

private def box17503_4_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram416_right.bind (run row17503Orientation.signs 8 0x91a4a98191a490a440a1a981a041a031))).map Grid.toRows)
private def box17503_4_gram418_run0 : Option (Grid 11) := box17503_4_gram418_run0Rows.map Grid.ofRows
private theorem box17503_4_gram418_run0_eq : (box17503_4_gram416_right.bind (run row17503Orientation.signs 8 0x91a4a98191a490a440a1a981a041a031)) = box17503_4_gram418_run0 := by decide +kernel

private theorem box17503_4_gram418_run : box17503_4_gram416_right.bind (run row17503Orientation.signs 8 0x91a4a98191a490a440a1a981a041a031) = box17503_4_gram418_run0 :=
  box17503_4_gram418_run0_eq

private def box17503_4_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram418_run0 0 0 8 10 (-106655564436006) false).map Grid.toRows)
private def box17503_4_gram418_left : Option (Grid 11) := box17503_4_gram418_leftRows.map Grid.ofRows
private theorem box17503_4_gram418_left_eq : splitChild? row17503Orientation.signs box17503_4_gram418_run0 0 0 8 10 (-106655564436006) false = box17503_4_gram418_left := by decide +kernel

private def box17503_4_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram418_run0 0 0 8 10 (-106655564436006) true).map Grid.toRows)
private def box17503_4_gram418_right : Option (Grid 11) := box17503_4_gram418_rightRows.map Grid.ofRows
private theorem box17503_4_gram418_right_eq : splitChild? row17503Orientation.signs box17503_4_gram418_run0 0 0 8 10 (-106655564436006) true = box17503_4_gram418_right := by decide +kernel

private def box17503_4_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram418_left.bind (run row17503Orientation.signs 8 0x91a48671a980612061949081648091a460524081a98053a891a850a886a7a285718387a184a1a3819081))).map Grid.toRows)
private def box17503_4_gram419_run0 : Option (Grid 11) := box17503_4_gram419_run0Rows.map Grid.ofRows
private theorem box17503_4_gram419_run0_eq : (box17503_4_gram418_left.bind (run row17503Orientation.signs 8 0x91a48671a980612061949081648091a460524081a98053a891a850a886a7a285718387a184a1a3819081)) = box17503_4_gram419_run0 := by decide +kernel

private def box17503_4_gram419_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram419_run0.bind (run row17503Orientation.signs 8 0x91a48671a980612061949081648091a460524081a98053a891a8))).map Grid.toRows)
private def box17503_4_gram419_run8 : Option (Grid 11) := box17503_4_gram419_run8Rows.map Grid.ofRows
private theorem box17503_4_gram419_run8_eq : (box17503_4_gram419_run0.bind (run row17503Orientation.signs 8 0x91a48671a980612061949081648091a460524081a98053a891a8)) = box17503_4_gram419_run8 := by decide +kernel

private def box17503_4_gram419_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram419_run8.bind (run row17503Orientation.signs 5 0x91a48671a98061206194))).map Grid.toRows)
private def box17503_4_gram419_run16 : Option (Grid 11) := box17503_4_gram419_run16Rows.map Grid.ofRows
private theorem box17503_4_gram419_run16_eq : (box17503_4_gram419_run8.bind (run row17503Orientation.signs 5 0x91a48671a98061206194)) = box17503_4_gram419_run16 := by decide +kernel

private theorem box17503_4_gram419_run : box17503_4_gram418_left.bind (run row17503Orientation.signs 21 0x91a48671a980612061949081648091a460524081a98053a891a850a886a7a285718387a184a1a3819081) = box17503_4_gram419_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x91a48671a980612061949081648091a460524081a98053a891a850a886a7a285718387a184a1a3819081 box17503_4_gram419_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x91a48671a980612061949081648091a460524081a98053a891a8 box17503_4_gram419_run8_eq (box17503_4_gram419_run16_eq))

private def box17503_4_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram419_run16 0 0 1 8 (84718672496878) false).map Grid.toRows)
private def box17503_4_gram419_left : Option (Grid 11) := box17503_4_gram419_leftRows.map Grid.ofRows
private theorem box17503_4_gram419_left_eq : splitChild? row17503Orientation.signs box17503_4_gram419_run16 0 0 1 8 (84718672496878) false = box17503_4_gram419_left := by decide +kernel

private def box17503_4_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram419_run16 0 0 1 8 (84718672496878) true).map Grid.toRows)
private def box17503_4_gram419_right : Option (Grid 11) := box17503_4_gram419_rightRows.map Grid.ofRows
private theorem box17503_4_gram419_right_eq : splitChild? row17503Orientation.signs box17503_4_gram419_run16 0 0 1 8 (84718672496878) true = box17503_4_gram419_right := by decide +kernel

private def box17503_4_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram419_left.bind (run row17503Orientation.signs 8 0x542050a8429654a392a3a253a943a38193814381a081408180316480))).map Grid.toRows)
private def box17503_4_gram420_run0 : Option (Grid 11) := box17503_4_gram420_run0Rows.map Grid.ofRows
private theorem box17503_4_gram420_run0_eq : (box17503_4_gram419_left.bind (run row17503Orientation.signs 8 0x542050a8429654a392a3a253a943a38193814381a081408180316480)) = box17503_4_gram420_run0 := by decide +kernel

private def box17503_4_gram420_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram420_run0.bind (run row17503Orientation.signs 6 0x542050a8429654a392a3a253))).map Grid.toRows)
private def box17503_4_gram420_run8 : Option (Grid 11) := box17503_4_gram420_run8Rows.map Grid.ofRows
private theorem box17503_4_gram420_run8_eq : (box17503_4_gram420_run0.bind (run row17503Orientation.signs 6 0x542050a8429654a392a3a253)) = box17503_4_gram420_run8 := by decide +kernel

private theorem box17503_4_gram420_run : box17503_4_gram419_left.bind (run row17503Orientation.signs 14 0x542050a8429654a392a3a253a943a38193814381a081408180316480) = box17503_4_gram420_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x542050a8429654a392a3a253a943a38193814381a081408180316480 box17503_4_gram420_run0_eq (box17503_4_gram420_run8_eq)

def box17503_4_gram420 : Tree 11 := .close 14 0x542050a8429654a392a3a253a943a38193814381a081408180316480
private theorem box17503_4_gram420_checked : box17503_4_gram420.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram419_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram420_run (by decide +kernel)

private def box17503_4_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram419_right.bind (run row17503Orientation.signs 8 0x542050a8429654a392a3a253a943a38193814381a081))).map Grid.toRows)
private def box17503_4_gram421_run0 : Option (Grid 11) := box17503_4_gram421_run0Rows.map Grid.ofRows
private theorem box17503_4_gram421_run0_eq : (box17503_4_gram419_right.bind (run row17503Orientation.signs 8 0x542050a8429654a392a3a253a943a38193814381a081)) = box17503_4_gram421_run0 := by decide +kernel

private def box17503_4_gram421_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram421_run0.bind (run row17503Orientation.signs 3 0x542050a84296))).map Grid.toRows)
private def box17503_4_gram421_run8 : Option (Grid 11) := box17503_4_gram421_run8Rows.map Grid.ofRows
private theorem box17503_4_gram421_run8_eq : (box17503_4_gram421_run0.bind (run row17503Orientation.signs 3 0x542050a84296)) = box17503_4_gram421_run8 := by decide +kernel

private theorem box17503_4_gram421_run : box17503_4_gram419_right.bind (run row17503Orientation.signs 11 0x542050a8429654a392a3a253a943a38193814381a081) = box17503_4_gram421_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x542050a8429654a392a3a253a943a38193814381a081 box17503_4_gram421_run0_eq (box17503_4_gram421_run8_eq)

def box17503_4_gram421 : Tree 11 := .close 11 0x542050a8429654a392a3a253a943a38193814381a081
private theorem box17503_4_gram421_checked : box17503_4_gram421.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram419_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram421_run (by decide +kernel)

def box17503_4_gram419 : Tree 11 := .split 21 0x91a48671a980612061949081648091a460524081a98053a891a850a886a7a285718387a184a1a3819081 1 8 (84718672496878) box17503_4_gram420 box17503_4_gram421
private theorem box17503_4_gram419_checked : box17503_4_gram419.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram418_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram419_run box17503_4_gram419_left_eq box17503_4_gram419_right_eq box17503_4_gram420_checked box17503_4_gram421_checked

private def box17503_4_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram418_right.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a9418490213032a9a98591a495a391a2905292a19381a941918091a490529281a9809580321091a492a39062a980218032109381908121a0a28591a46052408182a0a980a25053a850a884a1a381a0819081))).map Grid.toRows)
private def box17503_4_gram422_run0 : Option (Grid 11) := box17503_4_gram422_run0Rows.map Grid.ofRows
private theorem box17503_4_gram422_run0_eq : (box17503_4_gram418_right.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a9418490213032a9a98591a495a391a2905292a19381a941918091a490529281a9809580321091a492a39062a980218032109381908121a0a28591a46052408182a0a980a25053a850a884a1a381a0819081)) = box17503_4_gram422_run0 := by decide +kernel

private def box17503_4_gram422_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram422_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a9418490213032a9a98591a495a391a2905292a19381a941918091a490529281a9809580321091a492a39062a980218032109381908121a0a28591a46052408182a0))).map Grid.toRows)
private def box17503_4_gram422_run8 : Option (Grid 11) := box17503_4_gram422_run8Rows.map Grid.ofRows
private theorem box17503_4_gram422_run8_eq : (box17503_4_gram422_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a9418490213032a9a98591a495a391a2905292a19381a941918091a490529281a9809580321091a492a39062a980218032109381908121a0a28591a46052408182a0)) = box17503_4_gram422_run8 := by decide +kernel

private def box17503_4_gram422_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram422_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a9418490213032a9a98591a495a391a2905292a19381a941918091a490529281a9809580321091a492a39062a98021803210))).map Grid.toRows)
private def box17503_4_gram422_run16 : Option (Grid 11) := box17503_4_gram422_run16Rows.map Grid.ofRows
private theorem box17503_4_gram422_run16_eq : (box17503_4_gram422_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a9418490213032a9a98591a495a391a2905292a19381a941918091a490529281a9809580321091a492a39062a98021803210)) = box17503_4_gram422_run16 := by decide +kernel

private def box17503_4_gram422_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram422_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a9418490213032a9a98591a495a391a2905292a19381a941918091a490529281a980))).map Grid.toRows)
private def box17503_4_gram422_run24 : Option (Grid 11) := box17503_4_gram422_run24Rows.map Grid.ofRows
private theorem box17503_4_gram422_run24_eq : (box17503_4_gram422_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a9418490213032a9a98591a495a391a2905292a19381a941918091a490529281a980)) = box17503_4_gram422_run24 := by decide +kernel

private def box17503_4_gram422_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram422_run24.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a9418490213032a9a98591a495a391a29052))).map Grid.toRows)
private def box17503_4_gram422_run32 : Option (Grid 11) := box17503_4_gram422_run32Rows.map Grid.ofRows
private theorem box17503_4_gram422_run32_eq : (box17503_4_gram422_run24.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a9418490213032a9a98591a495a391a29052)) = box17503_4_gram422_run32 := by decide +kernel

private def box17503_4_gram422_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram422_run32.bind (run row17503Orientation.signs 6 0x809490a2905292a14081a941))).map Grid.toRows)
private def box17503_4_gram422_run40 : Option (Grid 11) := box17503_4_gram422_run40Rows.map Grid.ofRows
private theorem box17503_4_gram422_run40_eq : (box17503_4_gram422_run32.bind (run row17503Orientation.signs 6 0x809490a2905292a14081a941)) = box17503_4_gram422_run40 := by decide +kernel

private theorem box17503_4_gram422_run : box17503_4_gram418_right.bind (run row17503Orientation.signs 46 0x809490a2905292a14081a9418490213032a9a98591a495a391a2905292a19381a941918091a490529281a9809580321091a492a39062a980218032109381908121a0a28591a46052408182a0a980a25053a850a884a1a381a0819081) = box17503_4_gram422_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x809490a2905292a14081a9418490213032a9a98591a495a391a2905292a19381a941918091a490529281a9809580321091a492a39062a980218032109381908121a0a28591a46052408182a0a980a25053a850a884a1a381a0819081 box17503_4_gram422_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x809490a2905292a14081a9418490213032a9a98591a495a391a2905292a19381a941918091a490529281a9809580321091a492a39062a980218032109381908121a0a28591a46052408182a0 box17503_4_gram422_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x809490a2905292a14081a9418490213032a9a98591a495a391a2905292a19381a941918091a490529281a9809580321091a492a39062a98021803210 box17503_4_gram422_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x809490a2905292a14081a9418490213032a9a98591a495a391a2905292a19381a941918091a490529281a980 box17503_4_gram422_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x809490a2905292a14081a9418490213032a9a98591a495a391a29052 box17503_4_gram422_run32_eq (box17503_4_gram422_run40_eq)))))

def box17503_4_gram422 : Tree 11 := .close 46 0x809490a2905292a14081a9418490213032a9a98591a495a391a2905292a19381a941918091a490529281a9809580321091a492a39062a980218032109381908121a0a28591a46052408182a0a980a25053a850a884a1a381a0819081
private theorem box17503_4_gram422_checked : box17503_4_gram422.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram418_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram422_run (by decide +kernel)

def box17503_4_gram418 : Tree 11 := .split 8 0x91a4a98191a490a440a1a981a041a031 8 10 (-106655564436006) box17503_4_gram419 box17503_4_gram422
private theorem box17503_4_gram418_checked : box17503_4_gram418.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram416_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram418_run box17503_4_gram418_left_eq box17503_4_gram418_right_eq box17503_4_gram419_checked box17503_4_gram422_checked

def box17503_4_gram416 : Tree 11 := .split 8 0x91a45083a98153a891a4a981a3818031 1 10 (183551131428281) box17503_4_gram417 box17503_4_gram418
private theorem box17503_4_gram416_checked : box17503_4_gram416.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram414_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram416_run box17503_4_gram416_left_eq box17503_4_gram416_right_eq box17503_4_gram417_checked box17503_4_gram418_checked

def box17503_4_gram414 : Tree 11 := .split 0 0x0 1 8 (72313296189828) box17503_4_gram415 box17503_4_gram416
private theorem box17503_4_gram414_checked : box17503_4_gram414.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram410_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram414_run box17503_4_gram414_left_eq box17503_4_gram414_right_eq box17503_4_gram415_checked box17503_4_gram416_checked

def box17503_4_gram410 : Tree 11 := .split 1 0xa041 8 10 (-119471492268052) box17503_4_gram411 box17503_4_gram414
private theorem box17503_4_gram410_checked : box17503_4_gram410.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram396_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram410_run box17503_4_gram410_left_eq box17503_4_gram410_right_eq box17503_4_gram411_checked box17503_4_gram414_checked

def box17503_4_gram396 : Tree 11 := .split 1 0x8031 1 10 (170735203596235) box17503_4_gram397 box17503_4_gram410
private theorem box17503_4_gram396_checked : box17503_4_gram396.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram384_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram396_run box17503_4_gram396_left_eq box17503_4_gram396_right_eq box17503_4_gram397_checked box17503_4_gram410_checked

def box17503_4_gram384 : Tree 11 := .split 0 0x0 1 8 (47502543575728) box17503_4_gram385 box17503_4_gram396
theorem box17503_4_gram384_checked : box17503_4_gram384.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram360_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram384_run box17503_4_gram384_left_eq box17503_4_gram384_right_eq box17503_4_gram385_checked box17503_4_gram396_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
