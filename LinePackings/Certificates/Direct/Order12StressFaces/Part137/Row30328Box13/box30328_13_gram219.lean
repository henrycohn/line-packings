module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.Bounds

/-! # Gram checks for row 30328 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_13_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram218_left.bind (run row30328Orientation.signs 2 0xb2a5ba75))).map Grid.toRows)
private def box30328_13_gram219_run0 : Option (Grid 12) := box30328_13_gram219_run0Rows.map Grid.ofRows
private theorem box30328_13_gram219_run0_eq : (box30328_13_gram218_left.bind (run row30328Orientation.signs 2 0xb2a5ba75)) = box30328_13_gram219_run0 := by decide +kernel

private theorem box30328_13_gram219_run : box30328_13_gram218_left.bind (run row30328Orientation.signs 2 0xb2a5ba75) = box30328_13_gram219_run0 :=
  box30328_13_gram219_run0_eq

private def box30328_13_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram219_run0 0 0 0 5 (183152831718295) false).map Grid.toRows)
private def box30328_13_gram219_left : Option (Grid 12) := box30328_13_gram219_leftRows.map Grid.ofRows
private theorem box30328_13_gram219_left_eq : splitChild? row30328Orientation.signs box30328_13_gram219_run0 0 0 0 5 (183152831718295) false = box30328_13_gram219_left := by decide +kernel

private def box30328_13_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram219_run0 0 0 0 5 (183152831718295) true).map Grid.toRows)
private def box30328_13_gram219_right : Option (Grid 12) := box30328_13_gram219_rightRows.map Grid.ofRows
private theorem box30328_13_gram219_right_eq : splitChild? row30328Orientation.signs box30328_13_gram219_run0 0 0 0 5 (183152831718295) true = box30328_13_gram219_right := by decide +kernel

private def box30328_13_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram219_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_13_gram220_run0 : Option (Grid 12) := box30328_13_gram220_run0Rows.map Grid.ofRows
private theorem box30328_13_gram220_run0_eq : (box30328_13_gram219_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_13_gram220_run0 := by decide +kernel

private theorem box30328_13_gram220_run : box30328_13_gram219_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_13_gram220_run0 :=
  box30328_13_gram220_run0_eq

private def box30328_13_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram220_run0 0 0 0 7 (90268420643304) false).map Grid.toRows)
private def box30328_13_gram220_left : Option (Grid 12) := box30328_13_gram220_leftRows.map Grid.ofRows
private theorem box30328_13_gram220_left_eq : splitChild? row30328Orientation.signs box30328_13_gram220_run0 0 0 0 7 (90268420643304) false = box30328_13_gram220_left := by decide +kernel

private def box30328_13_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram220_run0 0 0 0 7 (90268420643304) true).map Grid.toRows)
private def box30328_13_gram220_right : Option (Grid 12) := box30328_13_gram220_rightRows.map Grid.ofRows
private theorem box30328_13_gram220_right_eq : splitChild? row30328Orientation.signs box30328_13_gram220_run0 0 0 0 7 (90268420643304) true = box30328_13_gram220_right := by decide +kernel

private theorem box30328_13_gram221_run : box30328_13_gram220_left.bind (run row30328Orientation.signs 0 0x0) = box30328_13_gram220_left :=
  run_from_zero row30328Orientation.signs 0 box30328_13_gram220_left

private def box30328_13_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram220_left 0 0 5 7 (-184436386170806) false).map Grid.toRows)
private def box30328_13_gram221_left : Option (Grid 12) := box30328_13_gram221_leftRows.map Grid.ofRows
private theorem box30328_13_gram221_left_eq : splitChild? row30328Orientation.signs box30328_13_gram220_left 0 0 5 7 (-184436386170806) false = box30328_13_gram221_left := by decide +kernel

private def box30328_13_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram220_left 0 0 5 7 (-184436386170806) true).map Grid.toRows)
private def box30328_13_gram221_right : Option (Grid 12) := box30328_13_gram221_rightRows.map Grid.ofRows
private theorem box30328_13_gram221_right_eq : splitChild? row30328Orientation.signs box30328_13_gram220_left 0 0 5 7 (-184436386170806) true = box30328_13_gram221_right := by decide +kernel

private def box30328_13_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram221_left.bind (run row30328Orientation.signs 21 0xb0a56372b052a051a1b0b2a0327072b5a0b5b052b271a05172b5a1b5b2a571a5b0a5ba75a17272507150))).map Grid.toRows)
private def box30328_13_gram222_run0 : Option (Grid 12) := box30328_13_gram222_run0Rows.map Grid.ofRows
private theorem box30328_13_gram222_run0_eq : (box30328_13_gram221_left.bind (run row30328Orientation.signs 21 0xb0a56372b052a051a1b0b2a0327072b5a0b5b052b271a05172b5a1b5b2a571a5b0a5ba75a17272507150)) = box30328_13_gram222_run0 := by decide +kernel

private theorem box30328_13_gram222_run : box30328_13_gram221_left.bind (run row30328Orientation.signs 21 0xb0a56372b052a051a1b0b2a0327072b5a0b5b052b271a05172b5a1b5b2a571a5b0a5ba75a17272507150) = box30328_13_gram222_run0 :=
  box30328_13_gram222_run0_eq

private def box30328_13_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram222_run0 0 0 0 5 (171542280333921) false).map Grid.toRows)
private def box30328_13_gram222_left : Option (Grid 12) := box30328_13_gram222_leftRows.map Grid.ofRows
private theorem box30328_13_gram222_left_eq : splitChild? row30328Orientation.signs box30328_13_gram222_run0 0 0 0 5 (171542280333921) false = box30328_13_gram222_left := by decide +kernel

private def box30328_13_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram222_run0 0 0 0 5 (171542280333921) true).map Grid.toRows)
private def box30328_13_gram222_right : Option (Grid 12) := box30328_13_gram222_rightRows.map Grid.ofRows
private theorem box30328_13_gram222_right_eq : splitChild? row30328Orientation.signs box30328_13_gram222_run0 0 0 0 5 (171542280333921) true = box30328_13_gram222_right := by decide +kernel

private def box30328_13_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram222_left.bind (run row30328Orientation.signs 32 0x762161a972b591849872917281728732a6b032a082b6b0a58653825365b297a2a372b052a051ba21a1b0b2a032a0637063b853b792a6a2b572b5a0b5b1a571a5b0a58673875363a2a3726072b052a051ba21a6b0a1b0b2a082a032a0b37063705310a2b572b5a0b5b1a5b0a58073a8538753a672a3726072b052a051ba21a1b0b2a032a03170531053b731b7a2b572b5b1a571a5a051ba21a1b0b2a0b370a37082b5a0b5b1a5b0a5b052a2b1a051ba21a1b0b3a0b2a0a370a8b7a0b5b0a5b052a051ba21a1b0b2a02150))).map Grid.toRows)
private def box30328_13_gram223_run0 : Option (Grid 12) := box30328_13_gram223_run0Rows.map Grid.ofRows
private theorem box30328_13_gram223_run0_eq : (box30328_13_gram222_left.bind (run row30328Orientation.signs 32 0x762161a972b591849872917281728732a6b032a082b6b0a58653825365b297a2a372b052a051ba21a1b0b2a032a0637063b853b792a6a2b572b5a0b5b1a571a5b0a58673875363a2a3726072b052a051ba21a6b0a1b0b2a082a032a0b37063705310a2b572b5a0b5b1a5b0a58073a8538753a672a3726072b052a051ba21a1b0b2a032a03170531053b731b7a2b572b5b1a571a5a051ba21a1b0b2a0b370a37082b5a0b5b1a5b0a5b052a2b1a051ba21a1b0b3a0b2a0a370a8b7a0b5b0a5b052a051ba21a1b0b2a02150)) = box30328_13_gram223_run0 := by decide +kernel

private def box30328_13_gram223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram223_run0.bind (run row30328Orientation.signs 32 0x762161a972b591849872917281728732a6b032a082b6b0a58653825365b297a2a372b052a051ba21a1b0b2a032a0637063b853b792a6a2b572b5a0b5b1a571a5b0a58673875363a2a3726072b052a051ba21a6b0a1b0b2a082a032a0b37063705310a2b572b5a0b5b1a5b0a58073a8538753a672a3726072b052a051ba21a1b0b2a032a03170531053b7))).map Grid.toRows)
private def box30328_13_gram223_run32 : Option (Grid 12) := box30328_13_gram223_run32Rows.map Grid.ofRows
private theorem box30328_13_gram223_run32_eq : (box30328_13_gram223_run0.bind (run row30328Orientation.signs 32 0x762161a972b591849872917281728732a6b032a082b6b0a58653825365b297a2a372b052a051ba21a1b0b2a032a0637063b853b792a6a2b572b5a0b5b1a571a5b0a58673875363a2a3726072b052a051ba21a6b0a1b0b2a082a032a0b37063705310a2b572b5a0b5b1a5b0a58073a8538753a672a3726072b052a051ba21a1b0b2a032a03170531053b7)) = box30328_13_gram223_run32 := by decide +kernel

private def box30328_13_gram223_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram223_run32.bind (run row30328Orientation.signs 32 0x762161a972b591849872917281728732a6b032a082b6b0a58653825365b297a2a372b052a051ba21a1b0b2a032a0637063b853b792a6a2b572b5a0b5b1a571a5b0a58673875363a2a372))).map Grid.toRows)
private def box30328_13_gram223_run64 : Option (Grid 12) := box30328_13_gram223_run64Rows.map Grid.ofRows
private theorem box30328_13_gram223_run64_eq : (box30328_13_gram223_run32.bind (run row30328Orientation.signs 32 0x762161a972b591849872917281728732a6b032a082b6b0a58653825365b297a2a372b052a051ba21a1b0b2a032a0637063b853b792a6a2b572b5a0b5b1a571a5b0a58673875363a2a372)) = box30328_13_gram223_run64 := by decide +kernel

private def box30328_13_gram223_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram223_run64.bind (run row30328Orientation.signs 5 0x762161a972b591849872))).map Grid.toRows)
private def box30328_13_gram223_run96 : Option (Grid 12) := box30328_13_gram223_run96Rows.map Grid.ofRows
private theorem box30328_13_gram223_run96_eq : (box30328_13_gram223_run64.bind (run row30328Orientation.signs 5 0x762161a972b591849872)) = box30328_13_gram223_run96 := by decide +kernel

private theorem box30328_13_gram223_run : box30328_13_gram222_left.bind (run row30328Orientation.signs 101 0x762161a972b591849872917281728732a6b032a082b6b0a58653825365b297a2a372b052a051ba21a1b0b2a032a0637063b853b792a6a2b572b5a0b5b1a571a5b0a58673875363a2a3726072b052a051ba21a6b0a1b0b2a082a032a0b37063705310a2b572b5a0b5b1a5b0a58073a8538753a672a3726072b052a051ba21a1b0b2a032a03170531053b731b7a2b572b5b1a571a5a051ba21a1b0b2a0b370a37082b5a0b5b1a5b0a5b052a2b1a051ba21a1b0b3a0b2a0a370a8b7a0b5b0a5b052a051ba21a1b0b2a02150) = box30328_13_gram223_run96 :=
  run_from_eq row30328Orientation.signs 32 69 0x762161a972b591849872917281728732a6b032a082b6b0a58653825365b297a2a372b052a051ba21a1b0b2a032a0637063b853b792a6a2b572b5a0b5b1a571a5b0a58673875363a2a3726072b052a051ba21a6b0a1b0b2a082a032a0b37063705310a2b572b5a0b5b1a5b0a58073a8538753a672a3726072b052a051ba21a1b0b2a032a03170531053b731b7a2b572b5b1a571a5a051ba21a1b0b2a0b370a37082b5a0b5b1a5b0a5b052a2b1a051ba21a1b0b3a0b2a0a370a8b7a0b5b0a5b052a051ba21a1b0b2a02150 box30328_13_gram223_run0_eq (run_from_eq row30328Orientation.signs 32 37 0x762161a972b591849872917281728732a6b032a082b6b0a58653825365b297a2a372b052a051ba21a1b0b2a032a0637063b853b792a6a2b572b5a0b5b1a571a5b0a58673875363a2a3726072b052a051ba21a6b0a1b0b2a082a032a0b37063705310a2b572b5a0b5b1a5b0a58073a8538753a672a3726072b052a051ba21a1b0b2a032a03170531053b7 box30328_13_gram223_run32_eq (run_from_eq row30328Orientation.signs 32 5 0x762161a972b591849872917281728732a6b032a082b6b0a58653825365b297a2a372b052a051ba21a1b0b2a032a0637063b853b792a6a2b572b5a0b5b1a571a5b0a58673875363a2a372 box30328_13_gram223_run64_eq (box30328_13_gram223_run96_eq)))

def box30328_13_gram223 : Tree 12 := .close 101 0x762161a972b591849872917281728732a6b032a082b6b0a58653825365b297a2a372b052a051ba21a1b0b2a032a0637063b853b792a6a2b572b5a0b5b1a571a5b0a58673875363a2a3726072b052a051ba21a6b0a1b0b2a082a032a0b37063705310a2b572b5a0b5b1a5b0a58073a8538753a672a3726072b052a051ba21a1b0b2a032a03170531053b731b7a2b572b5b1a571a5a051ba21a1b0b2a0b370a37082b5a0b5b1a5b0a5b052a2b1a051ba21a1b0b3a0b2a0a370a8b7a0b5b0a5b052a051ba21a1b0b2a02150
private theorem box30328_13_gram223_checked : box30328_13_gram223.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram222_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram223_run (by decide +kernel)

private def box30328_13_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram222_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_13_gram224_run0 : Option (Grid 12) := box30328_13_gram224_run0Rows.map Grid.ofRows
private theorem box30328_13_gram224_run0_eq : (box30328_13_gram222_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_13_gram224_run0 := by decide +kernel

private theorem box30328_13_gram224_run : box30328_13_gram222_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_13_gram224_run0 :=
  box30328_13_gram224_run0_eq

def box30328_13_gram224 : Tree 12 := .close 1 0x7150
private theorem box30328_13_gram224_checked : box30328_13_gram224.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram222_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram224_run (by decide +kernel)

def box30328_13_gram222 : Tree 12 := .split 21 0xb0a56372b052a051a1b0b2a0327072b5a0b5b052b271a05172b5a1b5b2a571a5b0a5ba75a17272507150 0 5 (171542280333921) box30328_13_gram223 box30328_13_gram224
private theorem box30328_13_gram222_checked : box30328_13_gram222.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram221_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram222_run box30328_13_gram222_left_eq box30328_13_gram222_right_eq box30328_13_gram223_checked box30328_13_gram224_checked

private def box30328_13_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram221_right.bind (run row30328Orientation.signs 32 0xa372a07272a032a0a372a072b052b071a051a1b071b0b2a072a0a072b052b071a051a1b071b0b2a072a0327072b571a56372a072b052b271b071a051a1b071b072a0327072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_13_gram225_run0 : Option (Grid 12) := box30328_13_gram225_run0Rows.map Grid.ofRows
private theorem box30328_13_gram225_run0_eq : (box30328_13_gram221_right.bind (run row30328Orientation.signs 32 0xa372a07272a032a0a372a072b052b071a051a1b071b0b2a072a0a072b052b071a051a1b071b0b2a072a0327072b571a56372a072b052b271b071a051a1b071b072a0327072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_13_gram225_run0 := by decide +kernel

private def box30328_13_gram225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram225_run0.bind (run row30328Orientation.signs 23 0xa372a07272a032a0a372a072b052b071a051a1b071b0b2a072a0a072b052b071a051a1b071b0b2a072a0327072b5))).map Grid.toRows)
private def box30328_13_gram225_run32 : Option (Grid 12) := box30328_13_gram225_run32Rows.map Grid.ofRows
private theorem box30328_13_gram225_run32_eq : (box30328_13_gram225_run0.bind (run row30328Orientation.signs 23 0xa372a07272a032a0a372a072b052b071a051a1b071b0b2a072a0a072b052b071a051a1b071b0b2a072a0327072b5)) = box30328_13_gram225_run32 := by decide +kernel

private theorem box30328_13_gram225_run : box30328_13_gram221_right.bind (run row30328Orientation.signs 55 0xa372a07272a032a0a372a072b052b071a051a1b071b0b2a072a0a072b052b071a051a1b071b0b2a072a0327072b571a56372a072b052b271b071a051a1b071b072a0327072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_13_gram225_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0xa372a07272a032a0a372a072b052b071a051a1b071b0b2a072a0a072b052b071a051a1b071b0b2a072a0327072b571a56372a072b052b271b071a051a1b071b072a0327072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 box30328_13_gram225_run0_eq (box30328_13_gram225_run32_eq)

private def box30328_13_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram225_run32 0 0 0 5 (171542280333921) false).map Grid.toRows)
private def box30328_13_gram225_left : Option (Grid 12) := box30328_13_gram225_leftRows.map Grid.ofRows
private theorem box30328_13_gram225_left_eq : splitChild? row30328Orientation.signs box30328_13_gram225_run32 0 0 0 5 (171542280333921) false = box30328_13_gram225_left := by decide +kernel

private def box30328_13_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram225_run32 0 0 0 5 (171542280333921) true).map Grid.toRows)
private def box30328_13_gram225_right : Option (Grid 12) := box30328_13_gram225_rightRows.map Grid.ofRows
private theorem box30328_13_gram225_right_eq : splitChild? row30328Orientation.signs box30328_13_gram225_run32 0 0 0 5 (171542280333921) true = box30328_13_gram225_right := by decide +kernel

private def box30328_13_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram225_left.bind (run row30328Orientation.signs 32 0x807387628052853282b68653825372a032a063b853b7867382738753a37232a0b3706370531063b8a2b56072b05286b1b271b071a051ba2165b071b065a072a03170b310a372a17261723172a0726072b052b271b071a051a6b0a1b071b072a032a0a3726072b052b071a051a1b071b032a02150))).map Grid.toRows)
private def box30328_13_gram226_run0 : Option (Grid 12) := box30328_13_gram226_run0Rows.map Grid.ofRows
private theorem box30328_13_gram226_run0_eq : (box30328_13_gram225_left.bind (run row30328Orientation.signs 32 0x807387628052853282b68653825372a032a063b853b7867382738753a37232a0b3706370531063b8a2b56072b05286b1b271b071a051ba2165b071b065a072a03170b310a372a17261723172a0726072b052b271b071a051a6b0a1b071b072a032a0a3726072b052b071a051a1b071b032a02150)) = box30328_13_gram226_run0 := by decide +kernel

private def box30328_13_gram226_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram226_run0.bind (run row30328Orientation.signs 26 0x807387628052853282b68653825372a032a063b853b7867382738753a37232a0b3706370531063b8a2b56072b05286b1b271b071))).map Grid.toRows)
private def box30328_13_gram226_run32 : Option (Grid 12) := box30328_13_gram226_run32Rows.map Grid.ofRows
private theorem box30328_13_gram226_run32_eq : (box30328_13_gram226_run0.bind (run row30328Orientation.signs 26 0x807387628052853282b68653825372a032a063b853b7867382738753a37232a0b3706370531063b8a2b56072b05286b1b271b071)) = box30328_13_gram226_run32 := by decide +kernel

private theorem box30328_13_gram226_run : box30328_13_gram225_left.bind (run row30328Orientation.signs 58 0x807387628052853282b68653825372a032a063b853b7867382738753a37232a0b3706370531063b8a2b56072b05286b1b271b071a051ba2165b071b065a072a03170b310a372a17261723172a0726072b052b271b071a051a6b0a1b071b072a032a0a3726072b052b071a051a1b071b032a02150) = box30328_13_gram226_run32 :=
  run_from_eq row30328Orientation.signs 32 26 0x807387628052853282b68653825372a032a063b853b7867382738753a37232a0b3706370531063b8a2b56072b05286b1b271b071a051ba2165b071b065a072a03170b310a372a17261723172a0726072b052b271b071a051a6b0a1b071b072a032a0a3726072b052b071a051a1b071b032a02150 box30328_13_gram226_run0_eq (box30328_13_gram226_run32_eq)

def box30328_13_gram226 : Tree 12 := .close 58 0x807387628052853282b68653825372a032a063b853b7867382738753a37232a0b3706370531063b8a2b56072b05286b1b271b071a051ba2165b071b065a072a03170b310a372a17261723172a0726072b052b271b071a051a6b0a1b071b072a032a0a3726072b052b071a051a1b071b032a02150
private theorem box30328_13_gram226_checked : box30328_13_gram226.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram225_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram226_run (by decide +kernel)

private def box30328_13_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram225_right.bind (run row30328Orientation.signs 32 0x91849872917281728732984171b072a032a0813082b680b692a6a2b5a0b5b1a5b0a58653825397a26572a37291726072b0526532a051ba21a6b0a1b071b0b2a072a032a0652063b853b792a6a2b5a0b5b1a5b0a586738273875397a2a672a3726072b052a051ba21a6b0a1b0b2a072a032a0b3706370b310531063b892a6a2b5a0b5b1a5b0a586738753a672a3726072b052a051ba21a6b0a1b0b2a072a032a063703170b310531063b853b7a2b5a0b5b1a5b0a5a37231726072b05286b1a051ba21a1b071b0b2a072a032a0b310a2b5a0b5b1a5b0a5a37261723172b052a051ba21a1b0b2a072a032a0a2b5a0b5b1a5b0a5a372b052a051ba21a1b0b2a072a032a0a0b5b0a5a372b052b271a051ba21a1b071b072a032a02150))).map Grid.toRows)
private def box30328_13_gram227_run0 : Option (Grid 12) := box30328_13_gram227_run0Rows.map Grid.ofRows
private theorem box30328_13_gram227_run0_eq : (box30328_13_gram225_right.bind (run row30328Orientation.signs 32 0x91849872917281728732984171b072a032a0813082b680b692a6a2b5a0b5b1a5b0a58653825397a26572a37291726072b0526532a051ba21a6b0a1b071b0b2a072a032a0652063b853b792a6a2b5a0b5b1a5b0a586738273875397a2a672a3726072b052a051ba21a6b0a1b0b2a072a032a0b3706370b310531063b892a6a2b5a0b5b1a5b0a586738753a672a3726072b052a051ba21a6b0a1b0b2a072a032a063703170b310531063b853b7a2b5a0b5b1a5b0a5a37231726072b05286b1a051ba21a1b071b0b2a072a032a0b310a2b5a0b5b1a5b0a5a37261723172b052a051ba21a1b0b2a072a032a0a2b5a0b5b1a5b0a5a372b052a051ba21a1b0b2a072a032a0a0b5b0a5a372b052b271a051ba21a1b071b072a032a02150)) = box30328_13_gram227_run0 := by decide +kernel

private def box30328_13_gram227_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram227_run0.bind (run row30328Orientation.signs 32 0x91849872917281728732984171b072a032a0813082b680b692a6a2b5a0b5b1a5b0a58653825397a26572a37291726072b0526532a051ba21a6b0a1b071b0b2a072a032a0652063b853b792a6a2b5a0b5b1a5b0a586738273875397a2a672a3726072b052a051ba21a6b0a1b0b2a072a032a0b3706370b310531063b892a6a2b5a0b5b1a5b0a586738753a672a3726072b052a051ba21a6b0a1b0b2a072a032a063703170b310531063b853b7a2b5a0b5b1a5b0a5a37231726072b05286b1a051ba21a1b071b0b2a072a032a0b310a2b5a0b5b1a5b0a5a3726172))).map Grid.toRows)
private def box30328_13_gram227_run32 : Option (Grid 12) := box30328_13_gram227_run32Rows.map Grid.ofRows
private theorem box30328_13_gram227_run32_eq : (box30328_13_gram227_run0.bind (run row30328Orientation.signs 32 0x91849872917281728732984171b072a032a0813082b680b692a6a2b5a0b5b1a5b0a58653825397a26572a37291726072b0526532a051ba21a6b0a1b071b0b2a072a032a0652063b853b792a6a2b5a0b5b1a5b0a586738273875397a2a672a3726072b052a051ba21a6b0a1b0b2a072a032a0b3706370b310531063b892a6a2b5a0b5b1a5b0a586738753a672a3726072b052a051ba21a6b0a1b0b2a072a032a063703170b310531063b853b7a2b5a0b5b1a5b0a5a37231726072b05286b1a051ba21a1b071b0b2a072a032a0b310a2b5a0b5b1a5b0a5a3726172)) = box30328_13_gram227_run32 := by decide +kernel

private def box30328_13_gram227_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram227_run32.bind (run row30328Orientation.signs 32 0x91849872917281728732984171b072a032a0813082b680b692a6a2b5a0b5b1a5b0a58653825397a26572a37291726072b0526532a051ba21a6b0a1b071b0b2a072a032a0652063b853b792a6a2b5a0b5b1a5b0a586738273875397a2a672a3726072b052a051ba21a6b0a1b0b2a072a032a0b3706370b310531063b892a6a2b5a0b5b1a5b0a586738753a672a3726072b052a051ba21a6b0a1b0))).map Grid.toRows)
private def box30328_13_gram227_run64 : Option (Grid 12) := box30328_13_gram227_run64Rows.map Grid.ofRows
private theorem box30328_13_gram227_run64_eq : (box30328_13_gram227_run32.bind (run row30328Orientation.signs 32 0x91849872917281728732984171b072a032a0813082b680b692a6a2b5a0b5b1a5b0a58653825397a26572a37291726072b0526532a051ba21a6b0a1b071b0b2a072a032a0652063b853b792a6a2b5a0b5b1a5b0a586738273875397a2a672a3726072b052a051ba21a6b0a1b0b2a072a032a0b3706370b310531063b892a6a2b5a0b5b1a5b0a586738753a672a3726072b052a051ba21a6b0a1b0)) = box30328_13_gram227_run64 := by decide +kernel

private def box30328_13_gram227_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram227_run64.bind (run row30328Orientation.signs 32 0x91849872917281728732984171b072a032a0813082b680b692a6a2b5a0b5b1a5b0a58653825397a26572a37291726072b0526532a051ba21a6b0a1b071b0b2a072a032a0652063b853b792a6a2b5a0b5b1a5b0a5867382738753))).map Grid.toRows)
private def box30328_13_gram227_run96 : Option (Grid 12) := box30328_13_gram227_run96Rows.map Grid.ofRows
private theorem box30328_13_gram227_run96_eq : (box30328_13_gram227_run64.bind (run row30328Orientation.signs 32 0x91849872917281728732984171b072a032a0813082b680b692a6a2b5a0b5b1a5b0a58653825397a26572a37291726072b0526532a051ba21a6b0a1b071b0b2a072a032a0652063b853b792a6a2b5a0b5b1a5b0a5867382738753)) = box30328_13_gram227_run96 := by decide +kernel

private def box30328_13_gram227_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram227_run96.bind (run row30328Orientation.signs 13 0x91849872917281728732984171b072a032a0813082b680b692a6))).map Grid.toRows)
private def box30328_13_gram227_run128 : Option (Grid 12) := box30328_13_gram227_run128Rows.map Grid.ofRows
private theorem box30328_13_gram227_run128_eq : (box30328_13_gram227_run96.bind (run row30328Orientation.signs 13 0x91849872917281728732984171b072a032a0813082b680b692a6)) = box30328_13_gram227_run128 := by decide +kernel

private theorem box30328_13_gram227_run : box30328_13_gram225_right.bind (run row30328Orientation.signs 141 0x91849872917281728732984171b072a032a0813082b680b692a6a2b5a0b5b1a5b0a58653825397a26572a37291726072b0526532a051ba21a6b0a1b071b0b2a072a032a0652063b853b792a6a2b5a0b5b1a5b0a586738273875397a2a672a3726072b052a051ba21a6b0a1b0b2a072a032a0b3706370b310531063b892a6a2b5a0b5b1a5b0a586738753a672a3726072b052a051ba21a6b0a1b0b2a072a032a063703170b310531063b853b7a2b5a0b5b1a5b0a5a37231726072b05286b1a051ba21a1b071b0b2a072a032a0b310a2b5a0b5b1a5b0a5a37261723172b052a051ba21a1b0b2a072a032a0a2b5a0b5b1a5b0a5a372b052a051ba21a1b0b2a072a032a0a0b5b0a5a372b052b271a051ba21a1b071b072a032a02150) = box30328_13_gram227_run128 :=
  run_from_eq row30328Orientation.signs 32 109 0x91849872917281728732984171b072a032a0813082b680b692a6a2b5a0b5b1a5b0a58653825397a26572a37291726072b0526532a051ba21a6b0a1b071b0b2a072a032a0652063b853b792a6a2b5a0b5b1a5b0a586738273875397a2a672a3726072b052a051ba21a6b0a1b0b2a072a032a0b3706370b310531063b892a6a2b5a0b5b1a5b0a586738753a672a3726072b052a051ba21a6b0a1b0b2a072a032a063703170b310531063b853b7a2b5a0b5b1a5b0a5a37231726072b05286b1a051ba21a1b071b0b2a072a032a0b310a2b5a0b5b1a5b0a5a37261723172b052a051ba21a1b0b2a072a032a0a2b5a0b5b1a5b0a5a372b052a051ba21a1b0b2a072a032a0a0b5b0a5a372b052b271a051ba21a1b071b072a032a02150 box30328_13_gram227_run0_eq (run_from_eq row30328Orientation.signs 32 77 0x91849872917281728732984171b072a032a0813082b680b692a6a2b5a0b5b1a5b0a58653825397a26572a37291726072b0526532a051ba21a6b0a1b071b0b2a072a032a0652063b853b792a6a2b5a0b5b1a5b0a586738273875397a2a672a3726072b052a051ba21a6b0a1b0b2a072a032a0b3706370b310531063b892a6a2b5a0b5b1a5b0a586738753a672a3726072b052a051ba21a6b0a1b0b2a072a032a063703170b310531063b853b7a2b5a0b5b1a5b0a5a37231726072b05286b1a051ba21a1b071b0b2a072a032a0b310a2b5a0b5b1a5b0a5a3726172 box30328_13_gram227_run32_eq (run_from_eq row30328Orientation.signs 32 45 0x91849872917281728732984171b072a032a0813082b680b692a6a2b5a0b5b1a5b0a58653825397a26572a37291726072b0526532a051ba21a6b0a1b071b0b2a072a032a0652063b853b792a6a2b5a0b5b1a5b0a586738273875397a2a672a3726072b052a051ba21a6b0a1b0b2a072a032a0b3706370b310531063b892a6a2b5a0b5b1a5b0a586738753a672a3726072b052a051ba21a6b0a1b0 box30328_13_gram227_run64_eq (run_from_eq row30328Orientation.signs 32 13 0x91849872917281728732984171b072a032a0813082b680b692a6a2b5a0b5b1a5b0a58653825397a26572a37291726072b0526532a051ba21a6b0a1b071b0b2a072a032a0652063b853b792a6a2b5a0b5b1a5b0a5867382738753 box30328_13_gram227_run96_eq (box30328_13_gram227_run128_eq))))

def box30328_13_gram227 : Tree 12 := .close 141 0x91849872917281728732984171b072a032a0813082b680b692a6a2b5a0b5b1a5b0a58653825397a26572a37291726072b0526532a051ba21a6b0a1b071b0b2a072a032a0652063b853b792a6a2b5a0b5b1a5b0a586738273875397a2a672a3726072b052a051ba21a6b0a1b0b2a072a032a0b3706370b310531063b892a6a2b5a0b5b1a5b0a586738753a672a3726072b052a051ba21a6b0a1b0b2a072a032a063703170b310531063b853b7a2b5a0b5b1a5b0a5a37231726072b05286b1a051ba21a1b071b0b2a072a032a0b310a2b5a0b5b1a5b0a5a37261723172b052a051ba21a1b0b2a072a032a0a2b5a0b5b1a5b0a5a372b052a051ba21a1b0b2a072a032a0a0b5b0a5a372b052b271a051ba21a1b071b072a032a02150
private theorem box30328_13_gram227_checked : box30328_13_gram227.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram225_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram227_run (by decide +kernel)

def box30328_13_gram225 : Tree 12 := .split 55 0xa372a07272a032a0a372a072b052b071a051a1b071b0b2a072a0a072b052b071a051a1b071b0b2a072a0327072b571a56372a072b052b271b071a051a1b071b072a0327072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 0 5 (171542280333921) box30328_13_gram226 box30328_13_gram227
private theorem box30328_13_gram225_checked : box30328_13_gram225.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram221_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram225_run box30328_13_gram225_left_eq box30328_13_gram225_right_eq box30328_13_gram226_checked box30328_13_gram227_checked

def box30328_13_gram221 : Tree 12 := .split 0 0x0 5 7 (-184436386170806) box30328_13_gram222 box30328_13_gram225
private theorem box30328_13_gram221_checked : box30328_13_gram221.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram220_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram221_run box30328_13_gram221_left_eq box30328_13_gram221_right_eq box30328_13_gram222_checked box30328_13_gram225_checked

private theorem box30328_13_gram228_run : box30328_13_gram220_right.bind (run row30328Orientation.signs 0 0x0) = box30328_13_gram220_right :=
  run_from_zero row30328Orientation.signs 0 box30328_13_gram220_right

private def box30328_13_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram220_right 0 0 5 7 (-184436386170806) false).map Grid.toRows)
private def box30328_13_gram228_left : Option (Grid 12) := box30328_13_gram228_leftRows.map Grid.ofRows
private theorem box30328_13_gram228_left_eq : splitChild? row30328Orientation.signs box30328_13_gram220_right 0 0 5 7 (-184436386170806) false = box30328_13_gram228_left := by decide +kernel

private def box30328_13_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram220_right 0 0 5 7 (-184436386170806) true).map Grid.toRows)
private def box30328_13_gram228_right : Option (Grid 12) := box30328_13_gram228_rightRows.map Grid.ofRows
private theorem box30328_13_gram228_right_eq : splitChild? row30328Orientation.signs box30328_13_gram220_right 0 0 5 7 (-184436386170806) true = box30328_13_gram228_right := by decide +kernel

private def box30328_13_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram228_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_13_gram229_run0 : Option (Grid 12) := box30328_13_gram229_run0Rows.map Grid.ofRows
private theorem box30328_13_gram229_run0_eq : (box30328_13_gram228_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_13_gram229_run0 := by decide +kernel

private theorem box30328_13_gram229_run : box30328_13_gram228_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_13_gram229_run0 :=
  box30328_13_gram229_run0_eq

def box30328_13_gram229 : Tree 12 := .close 1 0x7150
private theorem box30328_13_gram229_checked : box30328_13_gram229.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram228_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram229_run (by decide +kernel)

private def box30328_13_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram228_right.bind (run row30328Orientation.signs 9 0xa0b5b052b2a0a0b5b0a5b052a051a1b5ba75))).map Grid.toRows)
private def box30328_13_gram230_run0 : Option (Grid 12) := box30328_13_gram230_run0Rows.map Grid.ofRows
private theorem box30328_13_gram230_run0_eq : (box30328_13_gram228_right.bind (run row30328Orientation.signs 9 0xa0b5b052b2a0a0b5b0a5b052a051a1b5ba75)) = box30328_13_gram230_run0 := by decide +kernel

private theorem box30328_13_gram230_run : box30328_13_gram228_right.bind (run row30328Orientation.signs 9 0xa0b5b052b2a0a0b5b0a5b052a051a1b5ba75) = box30328_13_gram230_run0 :=
  box30328_13_gram230_run0_eq

private def box30328_13_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram230_run0 0 0 0 5 (171542280333921) false).map Grid.toRows)
private def box30328_13_gram230_left : Option (Grid 12) := box30328_13_gram230_leftRows.map Grid.ofRows
private theorem box30328_13_gram230_left_eq : splitChild? row30328Orientation.signs box30328_13_gram230_run0 0 0 0 5 (171542280333921) false = box30328_13_gram230_left := by decide +kernel

private def box30328_13_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram230_run0 0 0 0 5 (171542280333921) true).map Grid.toRows)
private def box30328_13_gram230_right : Option (Grid 12) := box30328_13_gram230_rightRows.map Grid.ofRows
private theorem box30328_13_gram230_right_eq : splitChild? row30328Orientation.signs box30328_13_gram230_run0 0 0 0 5 (171542280333921) true = box30328_13_gram230_right := by decide +kernel

private def box30328_13_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram230_left.bind (run row30328Orientation.signs 30 0x3172b3a032a0a372b052a051a1b072b5b2a032a08230a0b571a5b0a58073b052a05187b0a1b0b2a032a0a370a0b5b0a58073b052a051a1b0b2a02150))).map Grid.toRows)
private def box30328_13_gram231_run0 : Option (Grid 12) := box30328_13_gram231_run0Rows.map Grid.ofRows
private theorem box30328_13_gram231_run0_eq : (box30328_13_gram230_left.bind (run row30328Orientation.signs 30 0x3172b3a032a0a372b052a051a1b072b5b2a032a08230a0b571a5b0a58073b052a05187b0a1b0b2a032a0a370a0b5b0a58073b052a051a1b0b2a02150)) = box30328_13_gram231_run0 := by decide +kernel

private theorem box30328_13_gram231_run : box30328_13_gram230_left.bind (run row30328Orientation.signs 30 0x3172b3a032a0a372b052a051a1b072b5b2a032a08230a0b571a5b0a58073b052a05187b0a1b0b2a032a0a370a0b5b0a58073b052a051a1b0b2a02150) = box30328_13_gram231_run0 :=
  box30328_13_gram231_run0_eq

private def box30328_13_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram231_run0 0 0 0 7 (101878972027678) false).map Grid.toRows)
private def box30328_13_gram231_left : Option (Grid 12) := box30328_13_gram231_leftRows.map Grid.ofRows
private theorem box30328_13_gram231_left_eq : splitChild? row30328Orientation.signs box30328_13_gram231_run0 0 0 0 7 (101878972027678) false = box30328_13_gram231_left := by decide +kernel

private def box30328_13_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram231_run0 0 0 0 7 (101878972027678) true).map Grid.toRows)
private def box30328_13_gram231_right : Option (Grid 12) := box30328_13_gram231_rightRows.map Grid.ofRows
private theorem box30328_13_gram231_right_eq : splitChild? row30328Orientation.signs box30328_13_gram231_run0 0 0 0 7 (101878972027678) true = box30328_13_gram231_right := by decide +kernel

private def box30328_13_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram231_left.bind (run row30328Orientation.signs 26 0x852082b68073876286b086a08073a85387538253a37282a053103210a8b753b78073a8538753a672607272a0b370537031707150))).map Grid.toRows)
private def box30328_13_gram232_run0 : Option (Grid 12) := box30328_13_gram232_run0Rows.map Grid.ofRows
private theorem box30328_13_gram232_run0_eq : (box30328_13_gram231_left.bind (run row30328Orientation.signs 26 0x852082b68073876286b086a08073a85387538253a37282a053103210a8b753b78073a8538753a672607272a0b370537031707150)) = box30328_13_gram232_run0 := by decide +kernel

private theorem box30328_13_gram232_run : box30328_13_gram231_left.bind (run row30328Orientation.signs 26 0x852082b68073876286b086a08073a85387538253a37282a053103210a8b753b78073a8538753a672607272a0b370537031707150) = box30328_13_gram232_run0 :=
  box30328_13_gram232_run0_eq

def box30328_13_gram232 : Tree 12 := .close 26 0x852082b68073876286b086a08073a85387538253a37282a053103210a8b753b78073a8538753a672607272a0b370537031707150
private theorem box30328_13_gram232_checked : box30328_13_gram232.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram231_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram232_run (by decide +kernel)

private def box30328_13_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram231_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_13_gram233_run0 : Option (Grid 12) := box30328_13_gram233_run0Rows.map Grid.ofRows
private theorem box30328_13_gram233_run0_eq : (box30328_13_gram231_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_13_gram233_run0 := by decide +kernel

private theorem box30328_13_gram233_run : box30328_13_gram231_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_13_gram233_run0 :=
  box30328_13_gram233_run0_eq

def box30328_13_gram233 : Tree 12 := .close 1 0x7150
private theorem box30328_13_gram233_checked : box30328_13_gram233.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram231_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram233_run (by decide +kernel)

def box30328_13_gram231 : Tree 12 := .split 30 0x3172b3a032a0a372b052a051a1b072b5b2a032a08230a0b571a5b0a58073b052a05187b0a1b0b2a032a0a370a0b5b0a58073b052a051a1b0b2a02150 0 7 (101878972027678) box30328_13_gram232 box30328_13_gram233
private theorem box30328_13_gram231_checked : box30328_13_gram231.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram230_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram231_run box30328_13_gram231_left_eq box30328_13_gram231_right_eq box30328_13_gram232_checked box30328_13_gram233_checked

private def box30328_13_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram230_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_13_gram234_run0 : Option (Grid 12) := box30328_13_gram234_run0Rows.map Grid.ofRows
private theorem box30328_13_gram234_run0_eq : (box30328_13_gram230_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_13_gram234_run0 := by decide +kernel

private theorem box30328_13_gram234_run : box30328_13_gram230_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_13_gram234_run0 :=
  box30328_13_gram234_run0_eq

def box30328_13_gram234 : Tree 12 := .close 1 0x7150
private theorem box30328_13_gram234_checked : box30328_13_gram234.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram230_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram234_run (by decide +kernel)

def box30328_13_gram230 : Tree 12 := .split 9 0xa0b5b052b2a0a0b5b0a5b052a051a1b5ba75 0 5 (171542280333921) box30328_13_gram231 box30328_13_gram234
private theorem box30328_13_gram230_checked : box30328_13_gram230.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram228_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram230_run box30328_13_gram230_left_eq box30328_13_gram230_right_eq box30328_13_gram231_checked box30328_13_gram234_checked

def box30328_13_gram228 : Tree 12 := .split 0 0x0 5 7 (-184436386170806) box30328_13_gram229 box30328_13_gram230
private theorem box30328_13_gram228_checked : box30328_13_gram228.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram220_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram228_run box30328_13_gram228_left_eq box30328_13_gram228_right_eq box30328_13_gram229_checked box30328_13_gram230_checked

def box30328_13_gram220 : Tree 12 := .split 1 0x2150 0 7 (90268420643304) box30328_13_gram221 box30328_13_gram228
private theorem box30328_13_gram220_checked : box30328_13_gram220.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram219_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram220_run box30328_13_gram220_left_eq box30328_13_gram220_right_eq box30328_13_gram221_checked box30328_13_gram228_checked

private def box30328_13_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram219_right.bind (run row30328Orientation.signs 2 0xa1522150))).map Grid.toRows)
private def box30328_13_gram235_run0 : Option (Grid 12) := box30328_13_gram235_run0Rows.map Grid.ofRows
private theorem box30328_13_gram235_run0_eq : (box30328_13_gram219_right.bind (run row30328Orientation.signs 2 0xa1522150)) = box30328_13_gram235_run0 := by decide +kernel

private theorem box30328_13_gram235_run : box30328_13_gram219_right.bind (run row30328Orientation.signs 2 0xa1522150) = box30328_13_gram235_run0 :=
  box30328_13_gram235_run0_eq

private def box30328_13_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram235_run0 0 0 0 7 (90268420643304) false).map Grid.toRows)
private def box30328_13_gram235_left : Option (Grid 12) := box30328_13_gram235_leftRows.map Grid.ofRows
private theorem box30328_13_gram235_left_eq : splitChild? row30328Orientation.signs box30328_13_gram235_run0 0 0 0 7 (90268420643304) false = box30328_13_gram235_left := by decide +kernel

private def box30328_13_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram235_run0 0 0 0 7 (90268420643304) true).map Grid.toRows)
private def box30328_13_gram235_right : Option (Grid 12) := box30328_13_gram235_rightRows.map Grid.ofRows
private theorem box30328_13_gram235_right_eq : splitChild? row30328Orientation.signs box30328_13_gram235_run0 0 0 0 7 (90268420643304) true = box30328_13_gram235_right := by decide +kernel

private def box30328_13_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram235_left.bind (run row30328Orientation.signs 10 0xa172b27171a5a17272b5b27172b571a572507150))).map Grid.toRows)
private def box30328_13_gram236_run0 : Option (Grid 12) := box30328_13_gram236_run0Rows.map Grid.ofRows
private theorem box30328_13_gram236_run0_eq : (box30328_13_gram235_left.bind (run row30328Orientation.signs 10 0xa172b27171a5a17272b5b27172b571a572507150)) = box30328_13_gram236_run0 := by decide +kernel

private theorem box30328_13_gram236_run : box30328_13_gram235_left.bind (run row30328Orientation.signs 10 0xa172b27171a5a17272b5b27172b571a572507150) = box30328_13_gram236_run0 :=
  box30328_13_gram236_run0_eq

private def box30328_13_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram236_run0 0 0 5 7 (-184436386170806) false).map Grid.toRows)
private def box30328_13_gram236_left : Option (Grid 12) := box30328_13_gram236_leftRows.map Grid.ofRows
private theorem box30328_13_gram236_left_eq : splitChild? row30328Orientation.signs box30328_13_gram236_run0 0 0 5 7 (-184436386170806) false = box30328_13_gram236_left := by decide +kernel

private def box30328_13_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram236_run0 0 0 5 7 (-184436386170806) true).map Grid.toRows)
private def box30328_13_gram236_right : Option (Grid 12) := box30328_13_gram236_rightRows.map Grid.ofRows
private theorem box30328_13_gram236_right_eq : splitChild? row30328Orientation.signs box30328_13_gram236_run0 0 0 5 7 (-184436386170806) true = box30328_13_gram236_right := by decide +kernel

private def box30328_13_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram236_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_13_gram237_run0 : Option (Grid 12) := box30328_13_gram237_run0Rows.map Grid.ofRows
private theorem box30328_13_gram237_run0_eq : (box30328_13_gram236_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_13_gram237_run0 := by decide +kernel

private theorem box30328_13_gram237_run : box30328_13_gram236_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_13_gram237_run0 :=
  box30328_13_gram237_run0_eq

def box30328_13_gram237 : Tree 12 := .close 1 0x7150
private theorem box30328_13_gram237_checked : box30328_13_gram237.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram236_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram237_run (by decide +kernel)

private def box30328_13_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram236_right.bind (run row30328Orientation.signs 32 0x63b8a0b58653b0a2a0b163b882b68673b0a2a0b163b8a8b78673b0a2a172a0b1ba2163b88673b3a2b0a2a0b1b27121ba63b8867363b8b3a2b0a2a051ba2186706370652021baa3726372a1726072b052b271327021ba72b571a5ba758073a85387535370))).map Grid.toRows)
private def box30328_13_gram238_run0 : Option (Grid 12) := box30328_13_gram238_run0Rows.map Grid.ofRows
private theorem box30328_13_gram238_run0_eq : (box30328_13_gram236_right.bind (run row30328Orientation.signs 32 0x63b8a0b58653b0a2a0b163b882b68673b0a2a0b163b8a8b78673b0a2a172a0b1ba2163b88673b3a2b0a2a0b1b27121ba63b8867363b8b3a2b0a2a051ba2186706370652021baa3726372a1726072b052b271327021ba72b571a5ba758073a85387535370)) = box30328_13_gram238_run0 := by decide +kernel

private def box30328_13_gram238_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram238_run0.bind (run row30328Orientation.signs 18 0x63b8a0b58653b0a2a0b163b882b68673b0a2a0b163b8a8b78673b0a2a172a0b1ba2163b8))).map Grid.toRows)
private def box30328_13_gram238_run32 : Option (Grid 12) := box30328_13_gram238_run32Rows.map Grid.ofRows
private theorem box30328_13_gram238_run32_eq : (box30328_13_gram238_run0.bind (run row30328Orientation.signs 18 0x63b8a0b58653b0a2a0b163b882b68673b0a2a0b163b8a8b78673b0a2a172a0b1ba2163b8)) = box30328_13_gram238_run32 := by decide +kernel

private theorem box30328_13_gram238_run : box30328_13_gram236_right.bind (run row30328Orientation.signs 50 0x63b8a0b58653b0a2a0b163b882b68673b0a2a0b163b8a8b78673b0a2a172a0b1ba2163b88673b3a2b0a2a0b1b27121ba63b8867363b8b3a2b0a2a051ba2186706370652021baa3726372a1726072b052b271327021ba72b571a5ba758073a85387535370) = box30328_13_gram238_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x63b8a0b58653b0a2a0b163b882b68673b0a2a0b163b8a8b78673b0a2a172a0b1ba2163b88673b3a2b0a2a0b1b27121ba63b8867363b8b3a2b0a2a051ba2186706370652021baa3726372a1726072b052b271327021ba72b571a5ba758073a85387535370 box30328_13_gram238_run0_eq (box30328_13_gram238_run32_eq)

private def box30328_13_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram238_run32 0 0 0 5 (194763383102669) false).map Grid.toRows)
private def box30328_13_gram238_left : Option (Grid 12) := box30328_13_gram238_leftRows.map Grid.ofRows
private theorem box30328_13_gram238_left_eq : splitChild? row30328Orientation.signs box30328_13_gram238_run32 0 0 0 5 (194763383102669) false = box30328_13_gram238_left := by decide +kernel

private def box30328_13_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram238_run32 0 0 0 5 (194763383102669) true).map Grid.toRows)
private def box30328_13_gram238_right : Option (Grid 12) := box30328_13_gram238_rightRows.map Grid.ofRows
private theorem box30328_13_gram238_right_eq : splitChild? row30328Orientation.signs box30328_13_gram238_run32 0 0 0 5 (194763383102669) true = box30328_13_gram238_right := by decide +kernel

private def box30328_13_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram238_left.bind (run row30328Orientation.signs 32 0x61a991849872a67291728172a6b0a1b0873082b692a6865397a28052a051ba21a6b063b882b692a6a2b5a0b5b0a58073875386538253a672a17261726072b052b271a051ba2182a0537032707250715021506520))).map Grid.toRows)
private def box30328_13_gram239_run0 : Option (Grid 12) := box30328_13_gram239_run0Rows.map Grid.ofRows
private theorem box30328_13_gram239_run0_eq : (box30328_13_gram238_left.bind (run row30328Orientation.signs 32 0x61a991849872a67291728172a6b0a1b0873082b692a6865397a28052a051ba21a6b063b882b692a6a2b5a0b5b0a58073875386538253a672a17261726072b052b271a051ba2182a0537032707250715021506520)) = box30328_13_gram239_run0 := by decide +kernel

private def box30328_13_gram239_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram239_run0.bind (run row30328Orientation.signs 10 0x61a991849872a67291728172a6b0a1b0873082b6))).map Grid.toRows)
private def box30328_13_gram239_run32 : Option (Grid 12) := box30328_13_gram239_run32Rows.map Grid.ofRows
private theorem box30328_13_gram239_run32_eq : (box30328_13_gram239_run0.bind (run row30328Orientation.signs 10 0x61a991849872a67291728172a6b0a1b0873082b6)) = box30328_13_gram239_run32 := by decide +kernel

private theorem box30328_13_gram239_run : box30328_13_gram238_left.bind (run row30328Orientation.signs 42 0x61a991849872a67291728172a6b0a1b0873082b692a6865397a28052a051ba21a6b063b882b692a6a2b5a0b5b0a58073875386538253a672a17261726072b052b271a051ba2182a0537032707250715021506520) = box30328_13_gram239_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x61a991849872a67291728172a6b0a1b0873082b692a6865397a28052a051ba21a6b063b882b692a6a2b5a0b5b0a58073875386538253a672a17261726072b052b271a051ba2182a0537032707250715021506520 box30328_13_gram239_run0_eq (box30328_13_gram239_run32_eq)

def box30328_13_gram239 : Tree 12 := .close 42 0x61a991849872a67291728172a6b0a1b0873082b692a6865397a28052a051ba21a6b063b882b692a6a2b5a0b5b0a58073875386538253a672a17261726072b052b271a051ba2182a0537032707250715021506520
private theorem box30328_13_gram239_checked : box30328_13_gram239.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram238_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram239_run (by decide +kernel)

private def box30328_13_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram238_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_13_gram240_run0 : Option (Grid 12) := box30328_13_gram240_run0Rows.map Grid.ofRows
private theorem box30328_13_gram240_run0_eq : (box30328_13_gram238_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_13_gram240_run0 := by decide +kernel

private theorem box30328_13_gram240_run : box30328_13_gram238_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_13_gram240_run0 :=
  box30328_13_gram240_run0_eq

def box30328_13_gram240 : Tree 12 := .close 1 0x7150
private theorem box30328_13_gram240_checked : box30328_13_gram240.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram238_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram240_run (by decide +kernel)

def box30328_13_gram238 : Tree 12 := .split 50 0x63b8a0b58653b0a2a0b163b882b68673b0a2a0b163b8a8b78673b0a2a172a0b1ba2163b88673b3a2b0a2a0b1b27121ba63b8867363b8b3a2b0a2a051ba2186706370652021baa3726372a1726072b052b271327021ba72b571a5ba758073a85387535370 0 5 (194763383102669) box30328_13_gram239 box30328_13_gram240
private theorem box30328_13_gram238_checked : box30328_13_gram238.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram236_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram238_run box30328_13_gram238_left_eq box30328_13_gram238_right_eq box30328_13_gram239_checked box30328_13_gram240_checked

def box30328_13_gram236 : Tree 12 := .split 10 0xa172b27171a5a17272b5b27172b571a572507150 5 7 (-184436386170806) box30328_13_gram237 box30328_13_gram238
private theorem box30328_13_gram236_checked : box30328_13_gram236.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram235_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram236_run box30328_13_gram236_left_eq box30328_13_gram236_right_eq box30328_13_gram237_checked box30328_13_gram238_checked

private def box30328_13_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram235_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_13_gram241_run0 : Option (Grid 12) := box30328_13_gram241_run0Rows.map Grid.ofRows
private theorem box30328_13_gram241_run0_eq : (box30328_13_gram235_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_13_gram241_run0 := by decide +kernel

private theorem box30328_13_gram241_run : box30328_13_gram235_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_13_gram241_run0 :=
  box30328_13_gram241_run0_eq

def box30328_13_gram241 : Tree 12 := .close 1 0x7150
private theorem box30328_13_gram241_checked : box30328_13_gram241.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram235_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram241_run (by decide +kernel)

def box30328_13_gram235 : Tree 12 := .split 2 0xa1522150 0 7 (90268420643304) box30328_13_gram236 box30328_13_gram241
private theorem box30328_13_gram235_checked : box30328_13_gram235.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram219_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram235_run box30328_13_gram235_left_eq box30328_13_gram235_right_eq box30328_13_gram236_checked box30328_13_gram241_checked

def box30328_13_gram219 : Tree 12 := .split 2 0xb2a5ba75 0 5 (183152831718295) box30328_13_gram220 box30328_13_gram235
theorem box30328_13_gram219_checked : box30328_13_gram219.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram218_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram219_run box30328_13_gram219_left_eq box30328_13_gram219_right_eq box30328_13_gram220_checked box30328_13_gram235_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
