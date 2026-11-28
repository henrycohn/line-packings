module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_15_gram1987_run : box17503_15_gram1986_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1986_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1986_left

private def box17503_15_gram1987_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1986_left 0 0 1 8 (129488755795221) false).map Grid.toRows)
private def box17503_15_gram1987_left : Option (Grid 11) := box17503_15_gram1987_leftRows.map Grid.ofRows
private theorem box17503_15_gram1987_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1986_left 0 0 1 8 (129488755795221) false = box17503_15_gram1987_left := by decide +kernel

private def box17503_15_gram1987_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1986_left 0 0 1 8 (129488755795221) true).map Grid.toRows)
private def box17503_15_gram1987_right : Option (Grid 11) := box17503_15_gram1987_rightRows.map Grid.ofRows
private theorem box17503_15_gram1987_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1986_left 0 0 1 8 (129488755795221) true = box17503_15_gram1987_right := by decide +kernel

private def box17503_15_gram1988_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1987_left.bind (run row17503Orientation.signs 4 0x9041a08140818031))).map Grid.toRows)
private def box17503_15_gram1988_run0 : Option (Grid 11) := box17503_15_gram1988_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1988_run0_eq : (box17503_15_gram1987_left.bind (run row17503Orientation.signs 4 0x9041a08140818031)) = box17503_15_gram1988_run0 := by decide +kernel

private theorem box17503_15_gram1988_run : box17503_15_gram1987_left.bind (run row17503Orientation.signs 4 0x9041a08140818031) = box17503_15_gram1988_run0 :=
  box17503_15_gram1988_run0_eq

private def box17503_15_gram1988_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1988_run0 0 0 1 10 (139702372770378) false).map Grid.toRows)
private def box17503_15_gram1988_left : Option (Grid 11) := box17503_15_gram1988_leftRows.map Grid.ofRows
private theorem box17503_15_gram1988_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1988_run0 0 0 1 10 (139702372770378) false = box17503_15_gram1988_left := by decide +kernel

private def box17503_15_gram1988_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1988_run0 0 0 1 10 (139702372770378) true).map Grid.toRows)
private def box17503_15_gram1988_right : Option (Grid 11) := box17503_15_gram1988_rightRows.map Grid.ofRows
private theorem box17503_15_gram1988_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1988_run0 0 0 1 10 (139702372770378) true = box17503_15_gram1988_right := by decide +kernel

private def box17503_15_gram1989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1988_left.bind (run row17503Orientation.signs 8 0x8094906260329231324021304310918442939231403184a042a032a0213043104298a28582a032a0a285403182a0a2854381923182a09381a2512130321051a8918484a021a05180a310431050a840a1a081))).map Grid.toRows)
private def box17503_15_gram1989_run0 : Option (Grid 11) := box17503_15_gram1989_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1989_run0_eq : (box17503_15_gram1988_left.bind (run row17503Orientation.signs 8 0x8094906260329231324021304310918442939231403184a042a032a0213043104298a28582a032a0a285403182a0a2854381923182a09381a2512130321051a8918484a021a05180a310431050a840a1a081)) = box17503_15_gram1989_run0 := by decide +kernel

private def box17503_15_gram1989_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1989_run0.bind (run row17503Orientation.signs 8 0x8094906260329231324021304310918442939231403184a042a032a0213043104298a28582a032a0a285403182a0a2854381923182a09381a2512130321051a89184))).map Grid.toRows)
private def box17503_15_gram1989_run8 : Option (Grid 11) := box17503_15_gram1989_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1989_run8_eq : (box17503_15_gram1989_run0.bind (run row17503Orientation.signs 8 0x8094906260329231324021304310918442939231403184a042a032a0213043104298a28582a032a0a285403182a0a2854381923182a09381a2512130321051a89184)) = box17503_15_gram1989_run8 := by decide +kernel

private def box17503_15_gram1989_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1989_run8.bind (run row17503Orientation.signs 8 0x8094906260329231324021304310918442939231403184a042a032a0213043104298a28582a032a0a285403182a0a2854381))).map Grid.toRows)
private def box17503_15_gram1989_run16 : Option (Grid 11) := box17503_15_gram1989_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1989_run16_eq : (box17503_15_gram1989_run8.bind (run row17503Orientation.signs 8 0x8094906260329231324021304310918442939231403184a042a032a0213043104298a28582a032a0a285403182a0a2854381)) = box17503_15_gram1989_run16 := by decide +kernel

private def box17503_15_gram1989_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1989_run16.bind (run row17503Orientation.signs 8 0x8094906260329231324021304310918442939231403184a042a032a0213043104298))).map Grid.toRows)
private def box17503_15_gram1989_run24 : Option (Grid 11) := box17503_15_gram1989_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1989_run24_eq : (box17503_15_gram1989_run16.bind (run row17503Orientation.signs 8 0x8094906260329231324021304310918442939231403184a042a032a0213043104298)) = box17503_15_gram1989_run24 := by decide +kernel

private def box17503_15_gram1989_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1989_run24.bind (run row17503Orientation.signs 8 0x809490626032923132402130431091844293))).map Grid.toRows)
private def box17503_15_gram1989_run32 : Option (Grid 11) := box17503_15_gram1989_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1989_run32_eq : (box17503_15_gram1989_run24.bind (run row17503Orientation.signs 8 0x809490626032923132402130431091844293)) = box17503_15_gram1989_run32 := by decide +kernel

private def box17503_15_gram1989_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1989_run32.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_15_gram1989_run40 : Option (Grid 11) := box17503_15_gram1989_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1989_run40_eq : (box17503_15_gram1989_run32.bind (run row17503Orientation.signs 1 0x8094)) = box17503_15_gram1989_run40 := by decide +kernel

private theorem box17503_15_gram1989_run : box17503_15_gram1988_left.bind (run row17503Orientation.signs 41 0x8094906260329231324021304310918442939231403184a042a032a0213043104298a28582a032a0a285403182a0a2854381923182a09381a2512130321051a8918484a021a05180a310431050a840a1a081) = box17503_15_gram1989_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x8094906260329231324021304310918442939231403184a042a032a0213043104298a28582a032a0a285403182a0a2854381923182a09381a2512130321051a8918484a021a05180a310431050a840a1a081 box17503_15_gram1989_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x8094906260329231324021304310918442939231403184a042a032a0213043104298a28582a032a0a285403182a0a2854381923182a09381a2512130321051a89184 box17503_15_gram1989_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x8094906260329231324021304310918442939231403184a042a032a0213043104298a28582a032a0a285403182a0a2854381 box17503_15_gram1989_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x8094906260329231324021304310918442939231403184a042a032a0213043104298 box17503_15_gram1989_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x809490626032923132402130431091844293 box17503_15_gram1989_run32_eq (box17503_15_gram1989_run40_eq)))))

def box17503_15_gram1989 : Tree 11 := .close 41 0x8094906260329231324021304310918442939231403184a042a032a0213043104298a28582a032a0a285403182a0a2854381923182a09381a2512130321051a8918484a021a05180a310431050a840a1a081
private theorem box17503_15_gram1989_checked : box17503_15_gram1989.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1988_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1989_run (by decide +kernel)

private def box17503_15_gram1990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1988_right.bind (run row17503Orientation.signs 8 0x4031431091844381403184a043104381403184a043104381403184a04381403184a04381a04184a0))).map Grid.toRows)
private def box17503_15_gram1990_run0 : Option (Grid 11) := box17503_15_gram1990_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1990_run0_eq : (box17503_15_gram1988_right.bind (run row17503Orientation.signs 8 0x4031431091844381403184a043104381403184a043104381403184a04381403184a04381a04184a0)) = box17503_15_gram1990_run0 := by decide +kernel

private def box17503_15_gram1990_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1990_run0.bind (run row17503Orientation.signs 8 0x4031431091844381403184a043104381403184a043104381))).map Grid.toRows)
private def box17503_15_gram1990_run8 : Option (Grid 11) := box17503_15_gram1990_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1990_run8_eq : (box17503_15_gram1990_run0.bind (run row17503Orientation.signs 8 0x4031431091844381403184a043104381403184a043104381)) = box17503_15_gram1990_run8 := by decide +kernel

private def box17503_15_gram1990_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1990_run8.bind (run row17503Orientation.signs 4 0x4031431091844381))).map Grid.toRows)
private def box17503_15_gram1990_run16 : Option (Grid 11) := box17503_15_gram1990_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1990_run16_eq : (box17503_15_gram1990_run8.bind (run row17503Orientation.signs 4 0x4031431091844381)) = box17503_15_gram1990_run16 := by decide +kernel

private theorem box17503_15_gram1990_run : box17503_15_gram1988_right.bind (run row17503Orientation.signs 20 0x4031431091844381403184a043104381403184a043104381403184a04381403184a04381a04184a0) = box17503_15_gram1990_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x4031431091844381403184a043104381403184a043104381403184a04381403184a04381a04184a0 box17503_15_gram1990_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x4031431091844381403184a043104381403184a043104381 box17503_15_gram1990_run8_eq (box17503_15_gram1990_run16_eq))

private def box17503_15_gram1990_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1990_run16 0 0 8 10 (-41473249224938) false).map Grid.toRows)
private def box17503_15_gram1990_left : Option (Grid 11) := box17503_15_gram1990_leftRows.map Grid.ofRows
private theorem box17503_15_gram1990_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1990_run16 0 0 8 10 (-41473249224938) false = box17503_15_gram1990_left := by decide +kernel

private def box17503_15_gram1990_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1990_run16 0 0 8 10 (-41473249224938) true).map Grid.toRows)
private def box17503_15_gram1990_right : Option (Grid 11) := box17503_15_gram1990_rightRows.map Grid.ofRows
private theorem box17503_15_gram1990_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1990_run16 0 0 8 10 (-41473249224938) true = box17503_15_gram1990_right := by decide +kernel

private def box17503_15_gram1991_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1990_left.bind (run row17503Orientation.signs 8 0x431040989052923132a021a09580a285918490849381403184a082a0a250431095a850a89184a981a3814381403184a04310))).map Grid.toRows)
private def box17503_15_gram1991_run0 : Option (Grid 11) := box17503_15_gram1991_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1991_run0_eq : (box17503_15_gram1990_left.bind (run row17503Orientation.signs 8 0x431040989052923132a021a09580a285918490849381403184a082a0a250431095a850a89184a981a3814381403184a04310)) = box17503_15_gram1991_run0 := by decide +kernel

private def box17503_15_gram1991_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1991_run0.bind (run row17503Orientation.signs 8 0x431040989052923132a021a09580a285918490849381403184a082a0a250431095a8))).map Grid.toRows)
private def box17503_15_gram1991_run8 : Option (Grid 11) := box17503_15_gram1991_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1991_run8_eq : (box17503_15_gram1991_run0.bind (run row17503Orientation.signs 8 0x431040989052923132a021a09580a285918490849381403184a082a0a250431095a8)) = box17503_15_gram1991_run8 := by decide +kernel

private def box17503_15_gram1991_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1991_run8.bind (run row17503Orientation.signs 8 0x431040989052923132a021a09580a2859184))).map Grid.toRows)
private def box17503_15_gram1991_run16 : Option (Grid 11) := box17503_15_gram1991_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1991_run16_eq : (box17503_15_gram1991_run8.bind (run row17503Orientation.signs 8 0x431040989052923132a021a09580a2859184)) = box17503_15_gram1991_run16 := by decide +kernel

private def box17503_15_gram1991_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1991_run16.bind (run row17503Orientation.signs 1 0x4310))).map Grid.toRows)
private def box17503_15_gram1991_run24 : Option (Grid 11) := box17503_15_gram1991_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1991_run24_eq : (box17503_15_gram1991_run16.bind (run row17503Orientation.signs 1 0x4310)) = box17503_15_gram1991_run24 := by decide +kernel

private theorem box17503_15_gram1991_run : box17503_15_gram1990_left.bind (run row17503Orientation.signs 25 0x431040989052923132a021a09580a285918490849381403184a082a0a250431095a850a89184a981a3814381403184a04310) = box17503_15_gram1991_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x431040989052923132a021a09580a285918490849381403184a082a0a250431095a850a89184a981a3814381403184a04310 box17503_15_gram1991_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x431040989052923132a021a09580a285918490849381403184a082a0a250431095a8 box17503_15_gram1991_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x431040989052923132a021a09580a2859184 box17503_15_gram1991_run16_eq (box17503_15_gram1991_run24_eq)))

def box17503_15_gram1991 : Tree 11 := .close 25 0x431040989052923132a021a09580a285918490849381403184a082a0a250431095a850a89184a981a3814381403184a04310
private theorem box17503_15_gram1991_checked : box17503_15_gram1991.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1990_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1991_run (by decide +kernel)

private def box17503_15_gram1992_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1990_right.bind (run row17503Orientation.signs 8 0x8094906260329231403184a032a021304310a285918421939381403184a082a032a021a0a250a31050a891844381a08184a0))).map Grid.toRows)
private def box17503_15_gram1992_run0 : Option (Grid 11) := box17503_15_gram1992_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1992_run0_eq : (box17503_15_gram1990_right.bind (run row17503Orientation.signs 8 0x8094906260329231403184a032a021304310a285918421939381403184a082a032a021a0a250a31050a891844381a08184a0)) = box17503_15_gram1992_run0 := by decide +kernel

private def box17503_15_gram1992_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1992_run0.bind (run row17503Orientation.signs 8 0x8094906260329231403184a032a021304310a285918421939381403184a082a032a0))).map Grid.toRows)
private def box17503_15_gram1992_run8 : Option (Grid 11) := box17503_15_gram1992_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1992_run8_eq : (box17503_15_gram1992_run0.bind (run row17503Orientation.signs 8 0x8094906260329231403184a032a021304310a285918421939381403184a082a032a0)) = box17503_15_gram1992_run8 := by decide +kernel

private def box17503_15_gram1992_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1992_run8.bind (run row17503Orientation.signs 8 0x8094906260329231403184a032a021304310))).map Grid.toRows)
private def box17503_15_gram1992_run16 : Option (Grid 11) := box17503_15_gram1992_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1992_run16_eq : (box17503_15_gram1992_run8.bind (run row17503Orientation.signs 8 0x8094906260329231403184a032a021304310)) = box17503_15_gram1992_run16 := by decide +kernel

private def box17503_15_gram1992_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1992_run16.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_15_gram1992_run24 : Option (Grid 11) := box17503_15_gram1992_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1992_run24_eq : (box17503_15_gram1992_run16.bind (run row17503Orientation.signs 1 0x8094)) = box17503_15_gram1992_run24 := by decide +kernel

private theorem box17503_15_gram1992_run : box17503_15_gram1990_right.bind (run row17503Orientation.signs 25 0x8094906260329231403184a032a021304310a285918421939381403184a082a032a021a0a250a31050a891844381a08184a0) = box17503_15_gram1992_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x8094906260329231403184a032a021304310a285918421939381403184a082a032a021a0a250a31050a891844381a08184a0 box17503_15_gram1992_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x8094906260329231403184a032a021304310a285918421939381403184a082a032a0 box17503_15_gram1992_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x8094906260329231403184a032a021304310 box17503_15_gram1992_run16_eq (box17503_15_gram1992_run24_eq)))

def box17503_15_gram1992 : Tree 11 := .close 25 0x8094906260329231403184a032a021304310a285918421939381403184a082a032a021a0a250a31050a891844381a08184a0
private theorem box17503_15_gram1992_checked : box17503_15_gram1992.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1990_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1992_run (by decide +kernel)

def box17503_15_gram1990 : Tree 11 := .split 20 0x4031431091844381403184a043104381403184a043104381403184a04381403184a04381a04184a0 8 10 (-41473249224938) box17503_15_gram1991 box17503_15_gram1992
private theorem box17503_15_gram1990_checked : box17503_15_gram1990.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1988_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1990_run box17503_15_gram1990_left_eq box17503_15_gram1990_right_eq box17503_15_gram1991_checked box17503_15_gram1992_checked

def box17503_15_gram1988 : Tree 11 := .split 4 0x9041a08140818031 1 10 (139702372770378) box17503_15_gram1989 box17503_15_gram1990
private theorem box17503_15_gram1988_checked : box17503_15_gram1988.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1987_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1988_run box17503_15_gram1988_left_eq box17503_15_gram1988_right_eq box17503_15_gram1989_checked box17503_15_gram1990_checked

private def box17503_15_gram1993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1987_right.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_15_gram1993_run0 : Option (Grid 11) := box17503_15_gram1993_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1993_run0_eq : (box17503_15_gram1987_right.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_15_gram1993_run0 := by decide +kernel

private theorem box17503_15_gram1993_run : box17503_15_gram1987_right.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_15_gram1993_run0 :=
  box17503_15_gram1993_run0_eq

private def box17503_15_gram1993_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1993_run0 0 0 1 10 (139702372770378) false).map Grid.toRows)
private def box17503_15_gram1993_left : Option (Grid 11) := box17503_15_gram1993_leftRows.map Grid.ofRows
private theorem box17503_15_gram1993_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1993_run0 0 0 1 10 (139702372770378) false = box17503_15_gram1993_left := by decide +kernel

private def box17503_15_gram1993_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1993_run0 0 0 1 10 (139702372770378) true).map Grid.toRows)
private def box17503_15_gram1993_right : Option (Grid 11) := box17503_15_gram1993_rightRows.map Grid.ofRows
private theorem box17503_15_gram1993_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1993_run0 0 0 1 10 (139702372770378) true = box17503_15_gram1993_right := by decide +kernel

private def box17503_15_gram1994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1993_left.bind (run row17503Orientation.signs 3 0x904140a1a081))).map Grid.toRows)
private def box17503_15_gram1994_run0 : Option (Grid 11) := box17503_15_gram1994_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1994_run0_eq : (box17503_15_gram1993_left.bind (run row17503Orientation.signs 3 0x904140a1a081)) = box17503_15_gram1994_run0 := by decide +kernel

private theorem box17503_15_gram1994_run : box17503_15_gram1993_left.bind (run row17503Orientation.signs 3 0x904140a1a081) = box17503_15_gram1994_run0 :=
  box17503_15_gram1994_run0_eq

private def box17503_15_gram1994_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1994_run0 0 0 8 10 (-41473249224938) false).map Grid.toRows)
private def box17503_15_gram1994_left : Option (Grid 11) := box17503_15_gram1994_leftRows.map Grid.ofRows
private theorem box17503_15_gram1994_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1994_run0 0 0 8 10 (-41473249224938) false = box17503_15_gram1994_left := by decide +kernel

private def box17503_15_gram1994_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1994_run0 0 0 8 10 (-41473249224938) true).map Grid.toRows)
private def box17503_15_gram1994_right : Option (Grid 11) := box17503_15_gram1994_rightRows.map Grid.ofRows
private theorem box17503_15_gram1994_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1994_run0 0 0 8 10 (-41473249224938) true = box17503_15_gram1994_right := by decide +kernel

private def box17503_15_gram1995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1994_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a084a0a25151a8))).map Grid.toRows)
private def box17503_15_gram1995_run0 : Option (Grid 11) := box17503_15_gram1995_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1995_run0_eq : (box17503_15_gram1994_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a084a0a25151a8)) = box17503_15_gram1995_run0 := by decide +kernel

private def box17503_15_gram1995_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1995_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_15_gram1995_run8 : Option (Grid 11) := box17503_15_gram1995_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1995_run8_eq : (box17503_15_gram1995_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a0a285)) = box17503_15_gram1995_run8 := by decide +kernel

private theorem box17503_15_gram1995_run : box17503_15_gram1994_left.bind (run row17503Orientation.signs 15 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a084a0a25151a8) = box17503_15_gram1995_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a084a0a25151a8 box17503_15_gram1995_run0_eq (box17503_15_gram1995_run8_eq)

private def box17503_15_gram1995_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1995_run8 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram1995_left : Option (Grid 11) := box17503_15_gram1995_leftRows.map Grid.ofRows
private theorem box17503_15_gram1995_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1995_run8 0 0 1 8 (141423225660397) false = box17503_15_gram1995_left := by decide +kernel

private def box17503_15_gram1995_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1995_run8 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram1995_right : Option (Grid 11) := box17503_15_gram1995_rightRows.map Grid.ofRows
private theorem box17503_15_gram1995_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1995_run8 0 0 1 8 (141423225660397) true = box17503_15_gram1995_right := by decide +kernel

private def box17503_15_gram1996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1995_left.bind (run row17503Orientation.signs 8 0x809490626032923184a021a032404298918492a1a98193814381408184a082a042a09184a0814081803121a0))).map Grid.toRows)
private def box17503_15_gram1996_run0 : Option (Grid 11) := box17503_15_gram1996_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1996_run0_eq : (box17503_15_gram1995_left.bind (run row17503Orientation.signs 8 0x809490626032923184a021a032404298918492a1a98193814381408184a082a042a09184a0814081803121a0)) = box17503_15_gram1996_run0 := by decide +kernel

private def box17503_15_gram1996_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1996_run0.bind (run row17503Orientation.signs 8 0x809490626032923184a021a032404298918492a1a981938143814081))).map Grid.toRows)
private def box17503_15_gram1996_run8 : Option (Grid 11) := box17503_15_gram1996_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1996_run8_eq : (box17503_15_gram1996_run0.bind (run row17503Orientation.signs 8 0x809490626032923184a021a032404298918492a1a981938143814081)) = box17503_15_gram1996_run8 := by decide +kernel

private def box17503_15_gram1996_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1996_run8.bind (run row17503Orientation.signs 6 0x809490626032923184a021a0))).map Grid.toRows)
private def box17503_15_gram1996_run16 : Option (Grid 11) := box17503_15_gram1996_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1996_run16_eq : (box17503_15_gram1996_run8.bind (run row17503Orientation.signs 6 0x809490626032923184a021a0)) = box17503_15_gram1996_run16 := by decide +kernel

private theorem box17503_15_gram1996_run : box17503_15_gram1995_left.bind (run row17503Orientation.signs 22 0x809490626032923184a021a032404298918492a1a98193814381408184a082a042a09184a0814081803121a0) = box17503_15_gram1996_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x809490626032923184a021a032404298918492a1a98193814381408184a082a042a09184a0814081803121a0 box17503_15_gram1996_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x809490626032923184a021a032404298918492a1a981938143814081 box17503_15_gram1996_run8_eq (box17503_15_gram1996_run16_eq))

def box17503_15_gram1996 : Tree 11 := .close 22 0x809490626032923184a021a032404298918492a1a98193814381408184a082a042a09184a0814081803121a0
private theorem box17503_15_gram1996_checked : box17503_15_gram1996.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1995_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1996_run (by decide +kernel)

private def box17503_15_gram1997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1995_right.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809580a9409540409891a49084509295829052408184a0a920a28592859084954395829052a98193814381408184a082a0a28592859184954354a193814381408184a082a053a851a850a8a285918484a1a381a0814081803182a0))).map Grid.toRows)
private def box17503_15_gram1997_run0 : Option (Grid 11) := box17503_15_gram1997_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1997_run0_eq : (box17503_15_gram1995_right.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809580a9409540409891a49084509295829052408184a0a920a28592859084954395829052a98193814381408184a082a0a28592859184954354a193814381408184a082a053a851a850a8a285918484a1a381a0814081803182a0)) = box17503_15_gram1997_run0 := by decide +kernel

private def box17503_15_gram1997_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1997_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809580a9409540409891a49084509295829052408184a0a920a28592859084954395829052a98193814381408184a082a0a28592859184954354a193814381408184a082a053a851a850a8))).map Grid.toRows)
private def box17503_15_gram1997_run8 : Option (Grid 11) := box17503_15_gram1997_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1997_run8_eq : (box17503_15_gram1997_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809580a9409540409891a49084509295829052408184a0a920a28592859084954395829052a98193814381408184a082a0a28592859184954354a193814381408184a082a053a851a850a8)) = box17503_15_gram1997_run8 := by decide +kernel

private def box17503_15_gram1997_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1997_run8.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809580a9409540409891a49084509295829052408184a0a920a28592859084954395829052a98193814381408184a082a0a28592859184954354a1))).map Grid.toRows)
private def box17503_15_gram1997_run16 : Option (Grid 11) := box17503_15_gram1997_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1997_run16_eq : (box17503_15_gram1997_run8.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809580a9409540409891a49084509295829052408184a0a920a28592859084954395829052a98193814381408184a082a0a28592859184954354a1)) = box17503_15_gram1997_run16 := by decide +kernel

private def box17503_15_gram1997_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1997_run16.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809580a9409540409891a49084509295829052408184a0a920a28592859084954395829052a98193814381))).map Grid.toRows)
private def box17503_15_gram1997_run24 : Option (Grid 11) := box17503_15_gram1997_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1997_run24_eq : (box17503_15_gram1997_run16.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809580a9409540409891a49084509295829052408184a0a920a28592859084954395829052a98193814381)) = box17503_15_gram1997_run24 := by decide +kernel

private def box17503_15_gram1997_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1997_run24.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809580a9409540409891a49084509295829052408184a0a920a285))).map Grid.toRows)
private def box17503_15_gram1997_run32 : Option (Grid 11) := box17503_15_gram1997_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1997_run32_eq : (box17503_15_gram1997_run24.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809580a9409540409891a49084509295829052408184a0a920a285)) = box17503_15_gram1997_run32 := by decide +kernel

private def box17503_15_gram1997_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1997_run32.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809580a9409540409891a4))).map Grid.toRows)
private def box17503_15_gram1997_run40 : Option (Grid 11) := box17503_15_gram1997_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1997_run40_eq : (box17503_15_gram1997_run32.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809580a9409540409891a4)) = box17503_15_gram1997_run40 := by decide +kernel

private def box17503_15_gram1997_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1997_run40.bind (run row17503Orientation.signs 2 0x905290a1))).map Grid.toRows)
private def box17503_15_gram1997_run48 : Option (Grid 11) := box17503_15_gram1997_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1997_run48_eq : (box17503_15_gram1997_run40.bind (run row17503Orientation.signs 2 0x905290a1)) = box17503_15_gram1997_run48 := by decide +kernel

private theorem box17503_15_gram1997_run : box17503_15_gram1995_right.bind (run row17503Orientation.signs 50 0x905290a150a1a041a9809580a9409540409891a49084509295829052408184a0a920a28592859084954395829052a98193814381408184a082a0a28592859184954354a193814381408184a082a053a851a850a8a285918484a1a381a0814081803182a0) = box17503_15_gram1997_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x905290a150a1a041a9809580a9409540409891a49084509295829052408184a0a920a28592859084954395829052a98193814381408184a082a0a28592859184954354a193814381408184a082a053a851a850a8a285918484a1a381a0814081803182a0 box17503_15_gram1997_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x905290a150a1a041a9809580a9409540409891a49084509295829052408184a0a920a28592859084954395829052a98193814381408184a082a0a28592859184954354a193814381408184a082a053a851a850a8 box17503_15_gram1997_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x905290a150a1a041a9809580a9409540409891a49084509295829052408184a0a920a28592859084954395829052a98193814381408184a082a0a28592859184954354a1 box17503_15_gram1997_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x905290a150a1a041a9809580a9409540409891a49084509295829052408184a0a920a28592859084954395829052a98193814381 box17503_15_gram1997_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x905290a150a1a041a9809580a9409540409891a49084509295829052408184a0a920a285 box17503_15_gram1997_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x905290a150a1a041a9809580a9409540409891a4 box17503_15_gram1997_run40_eq (box17503_15_gram1997_run48_eq))))))

def box17503_15_gram1997 : Tree 11 := .close 50 0x905290a150a1a041a9809580a9409540409891a49084509295829052408184a0a920a28592859084954395829052a98193814381408184a082a0a28592859184954354a193814381408184a082a053a851a850a8a285918484a1a381a0814081803182a0
private theorem box17503_15_gram1997_checked : box17503_15_gram1997.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1995_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1997_run (by decide +kernel)

def box17503_15_gram1995 : Tree 11 := .split 15 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a084a0a25151a8 1 8 (141423225660397) box17503_15_gram1996 box17503_15_gram1997
private theorem box17503_15_gram1995_checked : box17503_15_gram1995.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1994_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1995_run box17503_15_gram1995_left_eq box17503_15_gram1995_right_eq box17503_15_gram1996_checked box17503_15_gram1997_checked

private def box17503_15_gram1998_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1994_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a25184a051a8a081))).map Grid.toRows)
private def box17503_15_gram1998_run0 : Option (Grid 11) := box17503_15_gram1998_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1998_run0_eq : (box17503_15_gram1994_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a25184a051a8a081)) = box17503_15_gram1998_run0 := by decide +kernel

private def box17503_15_gram1998_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1998_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_15_gram1998_run8 : Option (Grid 11) := box17503_15_gram1998_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1998_run8_eq : (box17503_15_gram1998_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_15_gram1998_run8 := by decide +kernel

private theorem box17503_15_gram1998_run : box17503_15_gram1994_right.bind (run row17503Orientation.signs 12 0xa28582a0a28582a0a28582a0a28582a0a25184a051a8a081) = box17503_15_gram1998_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a0a28582a0a28582a0a25184a051a8a081 box17503_15_gram1998_run0_eq (box17503_15_gram1998_run8_eq)

private def box17503_15_gram1998_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1998_run8 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram1998_left : Option (Grid 11) := box17503_15_gram1998_leftRows.map Grid.ofRows
private theorem box17503_15_gram1998_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1998_run8 0 0 1 8 (141423225660397) false = box17503_15_gram1998_left := by decide +kernel

private def box17503_15_gram1998_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1998_run8 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram1998_right : Option (Grid 11) := box17503_15_gram1998_rightRows.map Grid.ofRows
private theorem box17503_15_gram1998_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1998_run8 0 0 1 8 (141423225660397) true = box17503_15_gram1998_right := by decide +kernel

private def box17503_15_gram1999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1998_left.bind (run row17503Orientation.signs 8 0x8094906260329231403184a03240213042989184938143814081923184a082a042a032a021a0213032a8a285918484a1a3819381a0814081803182a0))).map Grid.toRows)
private def box17503_15_gram1999_run0 : Option (Grid 11) := box17503_15_gram1999_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1999_run0_eq : (box17503_15_gram1998_left.bind (run row17503Orientation.signs 8 0x8094906260329231403184a03240213042989184938143814081923184a082a042a032a021a0213032a8a285918484a1a3819381a0814081803182a0)) = box17503_15_gram1999_run0 := by decide +kernel

private def box17503_15_gram1999_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1999_run0.bind (run row17503Orientation.signs 8 0x8094906260329231403184a03240213042989184938143814081923184a082a042a032a021a0213032a8a285))).map Grid.toRows)
private def box17503_15_gram1999_run8 : Option (Grid 11) := box17503_15_gram1999_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1999_run8_eq : (box17503_15_gram1999_run0.bind (run row17503Orientation.signs 8 0x8094906260329231403184a03240213042989184938143814081923184a082a042a032a021a0213032a8a285)) = box17503_15_gram1999_run8 := by decide +kernel

private def box17503_15_gram1999_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1999_run8.bind (run row17503Orientation.signs 8 0x8094906260329231403184a032402130429891849381438140819231))).map Grid.toRows)
private def box17503_15_gram1999_run16 : Option (Grid 11) := box17503_15_gram1999_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1999_run16_eq : (box17503_15_gram1999_run8.bind (run row17503Orientation.signs 8 0x8094906260329231403184a032402130429891849381438140819231)) = box17503_15_gram1999_run16 := by decide +kernel

private def box17503_15_gram1999_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1999_run16.bind (run row17503Orientation.signs 6 0x8094906260329231403184a0))).map Grid.toRows)
private def box17503_15_gram1999_run24 : Option (Grid 11) := box17503_15_gram1999_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1999_run24_eq : (box17503_15_gram1999_run16.bind (run row17503Orientation.signs 6 0x8094906260329231403184a0)) = box17503_15_gram1999_run24 := by decide +kernel

private theorem box17503_15_gram1999_run : box17503_15_gram1998_left.bind (run row17503Orientation.signs 30 0x8094906260329231403184a03240213042989184938143814081923184a082a042a032a021a0213032a8a285918484a1a3819381a0814081803182a0) = box17503_15_gram1999_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x8094906260329231403184a03240213042989184938143814081923184a082a042a032a021a0213032a8a285918484a1a3819381a0814081803182a0 box17503_15_gram1999_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x8094906260329231403184a03240213042989184938143814081923184a082a042a032a021a0213032a8a285 box17503_15_gram1999_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x8094906260329231403184a032402130429891849381438140819231 box17503_15_gram1999_run16_eq (box17503_15_gram1999_run24_eq)))

def box17503_15_gram1999 : Tree 11 := .close 30 0x8094906260329231403184a03240213042989184938143814081923184a082a042a032a021a0213032a8a285918484a1a3819381a0814081803182a0
private theorem box17503_15_gram1999_checked : box17503_15_gram1999.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1998_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1999_run (by decide +kernel)

private def box17503_15_gram2000_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1998_right.bind (run row17503Orientation.signs 8 0x809490629243607284a042a0324042987296a28592439781938182a042a0324070a84298a28592859184954387a154a193814381408184a082a042a053a8a285918487a3a381a0814081803182a0))).map Grid.toRows)
private def box17503_15_gram2000_run0 : Option (Grid 11) := box17503_15_gram2000_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2000_run0_eq : (box17503_15_gram1998_right.bind (run row17503Orientation.signs 8 0x809490629243607284a042a0324042987296a28592439781938182a042a0324070a84298a28592859184954387a154a193814381408184a082a042a053a8a285918487a3a381a0814081803182a0)) = box17503_15_gram2000_run0 := by decide +kernel

private def box17503_15_gram2000_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2000_run0.bind (run row17503Orientation.signs 8 0x809490629243607284a042a0324042987296a28592439781938182a042a0324070a84298a28592859184954387a154a193814381408184a082a042a053a8))).map Grid.toRows)
private def box17503_15_gram2000_run8 : Option (Grid 11) := box17503_15_gram2000_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2000_run8_eq : (box17503_15_gram2000_run0.bind (run row17503Orientation.signs 8 0x809490629243607284a042a0324042987296a28592439781938182a042a0324070a84298a28592859184954387a154a193814381408184a082a042a053a8)) = box17503_15_gram2000_run8 := by decide +kernel

private def box17503_15_gram2000_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2000_run8.bind (run row17503Orientation.signs 8 0x809490629243607284a042a0324042987296a28592439781938182a042a0324070a84298a28592859184954387a1))).map Grid.toRows)
private def box17503_15_gram2000_run16 : Option (Grid 11) := box17503_15_gram2000_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2000_run16_eq : (box17503_15_gram2000_run8.bind (run row17503Orientation.signs 8 0x809490629243607284a042a0324042987296a28592439781938182a042a0324070a84298a28592859184954387a1)) = box17503_15_gram2000_run16 := by decide +kernel

private def box17503_15_gram2000_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2000_run16.bind (run row17503Orientation.signs 8 0x809490629243607284a042a0324042987296a28592439781938182a042a0))).map Grid.toRows)
private def box17503_15_gram2000_run24 : Option (Grid 11) := box17503_15_gram2000_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2000_run24_eq : (box17503_15_gram2000_run16.bind (run row17503Orientation.signs 8 0x809490629243607284a042a0324042987296a28592439781938182a042a0)) = box17503_15_gram2000_run24 := by decide +kernel

private def box17503_15_gram2000_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2000_run24.bind (run row17503Orientation.signs 7 0x809490629243607284a042a03240))).map Grid.toRows)
private def box17503_15_gram2000_run32 : Option (Grid 11) := box17503_15_gram2000_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2000_run32_eq : (box17503_15_gram2000_run24.bind (run row17503Orientation.signs 7 0x809490629243607284a042a03240)) = box17503_15_gram2000_run32 := by decide +kernel

private theorem box17503_15_gram2000_run : box17503_15_gram1998_right.bind (run row17503Orientation.signs 39 0x809490629243607284a042a0324042987296a28592439781938182a042a0324070a84298a28592859184954387a154a193814381408184a082a042a053a8a285918487a3a381a0814081803182a0) = box17503_15_gram2000_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x809490629243607284a042a0324042987296a28592439781938182a042a0324070a84298a28592859184954387a154a193814381408184a082a042a053a8a285918487a3a381a0814081803182a0 box17503_15_gram2000_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x809490629243607284a042a0324042987296a28592439781938182a042a0324070a84298a28592859184954387a154a193814381408184a082a042a053a8 box17503_15_gram2000_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x809490629243607284a042a0324042987296a28592439781938182a042a0324070a84298a28592859184954387a1 box17503_15_gram2000_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x809490629243607284a042a0324042987296a28592439781938182a042a0 box17503_15_gram2000_run24_eq (box17503_15_gram2000_run32_eq))))

def box17503_15_gram2000 : Tree 11 := .close 39 0x809490629243607284a042a0324042987296a28592439781938182a042a0324070a84298a28592859184954387a154a193814381408184a082a042a053a8a285918487a3a381a0814081803182a0
private theorem box17503_15_gram2000_checked : box17503_15_gram2000.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1998_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2000_run (by decide +kernel)

def box17503_15_gram1998 : Tree 11 := .split 12 0xa28582a0a28582a0a28582a0a28582a0a25184a051a8a081 1 8 (141423225660397) box17503_15_gram1999 box17503_15_gram2000
private theorem box17503_15_gram1998_checked : box17503_15_gram1998.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1994_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1998_run box17503_15_gram1998_left_eq box17503_15_gram1998_right_eq box17503_15_gram1999_checked box17503_15_gram2000_checked

def box17503_15_gram1994 : Tree 11 := .split 3 0x904140a1a081 8 10 (-41473249224938) box17503_15_gram1995 box17503_15_gram1998
private theorem box17503_15_gram1994_checked : box17503_15_gram1994.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1993_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1994_run box17503_15_gram1994_left_eq box17503_15_gram1994_right_eq box17503_15_gram1995_checked box17503_15_gram1998_checked

private def box17503_15_gram2001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1993_right.bind (run row17503Orientation.signs 6 0x904151a4918484a140a1a041))).map Grid.toRows)
private def box17503_15_gram2001_run0 : Option (Grid 11) := box17503_15_gram2001_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2001_run0_eq : (box17503_15_gram1993_right.bind (run row17503Orientation.signs 6 0x904151a4918484a140a1a041)) = box17503_15_gram2001_run0 := by decide +kernel

private theorem box17503_15_gram2001_run : box17503_15_gram1993_right.bind (run row17503Orientation.signs 6 0x904151a4918484a140a1a041) = box17503_15_gram2001_run0 :=
  box17503_15_gram2001_run0_eq

private def box17503_15_gram2001_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2001_run0 0 0 8 10 (-41473249224938) false).map Grid.toRows)
private def box17503_15_gram2001_left : Option (Grid 11) := box17503_15_gram2001_leftRows.map Grid.ofRows
private theorem box17503_15_gram2001_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2001_run0 0 0 8 10 (-41473249224938) false = box17503_15_gram2001_left := by decide +kernel

private def box17503_15_gram2001_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2001_run0 0 0 8 10 (-41473249224938) true).map Grid.toRows)
private def box17503_15_gram2001_right : Option (Grid 11) := box17503_15_gram2001_rightRows.map Grid.ofRows
private theorem box17503_15_gram2001_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2001_run0 0 0 8 10 (-41473249224938) true = box17503_15_gram2001_right := by decide +kernel

private def box17503_15_gram2002_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2001_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a25195a851a8))).map Grid.toRows)
private def box17503_15_gram2002_run0 : Option (Grid 11) := box17503_15_gram2002_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2002_run0_eq : (box17503_15_gram2001_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a25195a851a8)) = box17503_15_gram2002_run0 := by decide +kernel

private def box17503_15_gram2002_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2002_run0.bind (run row17503Orientation.signs 3 0xa28582a0a285))).map Grid.toRows)
private def box17503_15_gram2002_run8 : Option (Grid 11) := box17503_15_gram2002_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2002_run8_eq : (box17503_15_gram2002_run0.bind (run row17503Orientation.signs 3 0xa28582a0a285)) = box17503_15_gram2002_run8 := by decide +kernel

private theorem box17503_15_gram2002_run : box17503_15_gram2001_left.bind (run row17503Orientation.signs 11 0xa28582a0a28582a0a28582a0a28582a0a25195a851a8) = box17503_15_gram2002_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa28582a0a28582a0a28582a0a28582a0a25195a851a8 box17503_15_gram2002_run0_eq (box17503_15_gram2002_run8_eq)

private def box17503_15_gram2002_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2002_run8 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram2002_left : Option (Grid 11) := box17503_15_gram2002_leftRows.map Grid.ofRows
private theorem box17503_15_gram2002_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2002_run8 0 0 1 8 (141423225660397) false = box17503_15_gram2002_left := by decide +kernel

private def box17503_15_gram2002_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2002_run8 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram2002_right : Option (Grid 11) := box17503_15_gram2002_rightRows.map Grid.ofRows
private theorem box17503_15_gram2002_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2002_run8 0 0 1 8 (141423225660397) true = box17503_15_gram2002_right := by decide +kernel

private def box17503_15_gram2003_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2002_left.bind (run row17503Orientation.signs 8 0x321021a4329442939243938142a021a032404298a285918492a1a9814381408184a082a042a0a285918484a140a1a081803182a0))).map Grid.toRows)
private def box17503_15_gram2003_run0 : Option (Grid 11) := box17503_15_gram2003_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2003_run0_eq : (box17503_15_gram2002_left.bind (run row17503Orientation.signs 8 0x321021a4329442939243938142a021a032404298a285918492a1a9814381408184a082a042a0a285918484a140a1a081803182a0)) = box17503_15_gram2003_run0 := by decide +kernel

private def box17503_15_gram2003_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2003_run0.bind (run row17503Orientation.signs 8 0x321021a4329442939243938142a021a032404298a285918492a1a9814381408184a082a0))).map Grid.toRows)
private def box17503_15_gram2003_run8 : Option (Grid 11) := box17503_15_gram2003_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2003_run8_eq : (box17503_15_gram2003_run0.bind (run row17503Orientation.signs 8 0x321021a4329442939243938142a021a032404298a285918492a1a9814381408184a082a0)) = box17503_15_gram2003_run8 := by decide +kernel

private def box17503_15_gram2003_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2003_run8.bind (run row17503Orientation.signs 8 0x321021a4329442939243938142a021a032404298))).map Grid.toRows)
private def box17503_15_gram2003_run16 : Option (Grid 11) := box17503_15_gram2003_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2003_run16_eq : (box17503_15_gram2003_run8.bind (run row17503Orientation.signs 8 0x321021a4329442939243938142a021a032404298)) = box17503_15_gram2003_run16 := by decide +kernel

private def box17503_15_gram2003_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2003_run16.bind (run row17503Orientation.signs 2 0x321021a4))).map Grid.toRows)
private def box17503_15_gram2003_run24 : Option (Grid 11) := box17503_15_gram2003_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2003_run24_eq : (box17503_15_gram2003_run16.bind (run row17503Orientation.signs 2 0x321021a4)) = box17503_15_gram2003_run24 := by decide +kernel

private theorem box17503_15_gram2003_run : box17503_15_gram2002_left.bind (run row17503Orientation.signs 26 0x321021a4329442939243938142a021a032404298a285918492a1a9814381408184a082a042a0a285918484a140a1a081803182a0) = box17503_15_gram2003_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x321021a4329442939243938142a021a032404298a285918492a1a9814381408184a082a042a0a285918484a140a1a081803182a0 box17503_15_gram2003_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x321021a4329442939243938142a021a032404298a285918492a1a9814381408184a082a0 box17503_15_gram2003_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x321021a4329442939243938142a021a032404298 box17503_15_gram2003_run16_eq (box17503_15_gram2003_run24_eq)))

def box17503_15_gram2003 : Tree 11 := .close 26 0x321021a4329442939243938142a021a032404298a285918492a1a9814381408184a082a042a0a285918484a140a1a081803182a0
private theorem box17503_15_gram2003_checked : box17503_15_gram2003.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2002_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2003_run (by decide +kernel)

private def box17503_15_gram2004_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2002_right.bind (run row17503Orientation.signs 8 0x809490a2905240818490a94092a89052a94095a8928595439052a98143819081408184a082a0a980a28592859052408182a0a2859285954354a19381438182a053a851a850a8a2859184908484a1a381a081803182a0))).map Grid.toRows)
private def box17503_15_gram2004_run0 : Option (Grid 11) := box17503_15_gram2004_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2004_run0_eq : (box17503_15_gram2002_right.bind (run row17503Orientation.signs 8 0x809490a2905240818490a94092a89052a94095a8928595439052a98143819081408184a082a0a980a28592859052408182a0a2859285954354a19381438182a053a851a850a8a2859184908484a1a381a081803182a0)) = box17503_15_gram2004_run0 := by decide +kernel

private def box17503_15_gram2004_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2004_run0.bind (run row17503Orientation.signs 8 0x809490a2905240818490a94092a89052a94095a8928595439052a98143819081408184a082a0a980a28592859052408182a0a2859285954354a19381438182a053a851a850a8))).map Grid.toRows)
private def box17503_15_gram2004_run8 : Option (Grid 11) := box17503_15_gram2004_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2004_run8_eq : (box17503_15_gram2004_run0.bind (run row17503Orientation.signs 8 0x809490a2905240818490a94092a89052a94095a8928595439052a98143819081408184a082a0a980a28592859052408182a0a2859285954354a19381438182a053a851a850a8)) = box17503_15_gram2004_run8 := by decide +kernel

private def box17503_15_gram2004_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2004_run8.bind (run row17503Orientation.signs 8 0x809490a2905240818490a94092a89052a94095a8928595439052a98143819081408184a082a0a980a28592859052408182a0a2859285))).map Grid.toRows)
private def box17503_15_gram2004_run16 : Option (Grid 11) := box17503_15_gram2004_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2004_run16_eq : (box17503_15_gram2004_run8.bind (run row17503Orientation.signs 8 0x809490a2905240818490a94092a89052a94095a8928595439052a98143819081408184a082a0a980a28592859052408182a0a2859285)) = box17503_15_gram2004_run16 := by decide +kernel

private def box17503_15_gram2004_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2004_run16.bind (run row17503Orientation.signs 8 0x809490a2905240818490a94092a89052a94095a8928595439052a98143819081408184a082a0))).map Grid.toRows)
private def box17503_15_gram2004_run24 : Option (Grid 11) := box17503_15_gram2004_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2004_run24_eq : (box17503_15_gram2004_run16.bind (run row17503Orientation.signs 8 0x809490a2905240818490a94092a89052a94095a8928595439052a98143819081408184a082a0)) = box17503_15_gram2004_run24 := by decide +kernel

private def box17503_15_gram2004_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2004_run24.bind (run row17503Orientation.signs 8 0x809490a2905240818490a94092a89052a94095a89285))).map Grid.toRows)
private def box17503_15_gram2004_run32 : Option (Grid 11) := box17503_15_gram2004_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2004_run32_eq : (box17503_15_gram2004_run24.bind (run row17503Orientation.signs 8 0x809490a2905240818490a94092a89052a94095a89285)) = box17503_15_gram2004_run32 := by decide +kernel

private def box17503_15_gram2004_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2004_run32.bind (run row17503Orientation.signs 3 0x809490a29052))).map Grid.toRows)
private def box17503_15_gram2004_run40 : Option (Grid 11) := box17503_15_gram2004_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2004_run40_eq : (box17503_15_gram2004_run32.bind (run row17503Orientation.signs 3 0x809490a29052)) = box17503_15_gram2004_run40 := by decide +kernel

private theorem box17503_15_gram2004_run : box17503_15_gram2002_right.bind (run row17503Orientation.signs 43 0x809490a2905240818490a94092a89052a94095a8928595439052a98143819081408184a082a0a980a28592859052408182a0a2859285954354a19381438182a053a851a850a8a2859184908484a1a381a081803182a0) = box17503_15_gram2004_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x809490a2905240818490a94092a89052a94095a8928595439052a98143819081408184a082a0a980a28592859052408182a0a2859285954354a19381438182a053a851a850a8a2859184908484a1a381a081803182a0 box17503_15_gram2004_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x809490a2905240818490a94092a89052a94095a8928595439052a98143819081408184a082a0a980a28592859052408182a0a2859285954354a19381438182a053a851a850a8 box17503_15_gram2004_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x809490a2905240818490a94092a89052a94095a8928595439052a98143819081408184a082a0a980a28592859052408182a0a2859285 box17503_15_gram2004_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x809490a2905240818490a94092a89052a94095a8928595439052a98143819081408184a082a0 box17503_15_gram2004_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x809490a2905240818490a94092a89052a94095a89285 box17503_15_gram2004_run32_eq (box17503_15_gram2004_run40_eq)))))

def box17503_15_gram2004 : Tree 11 := .close 43 0x809490a2905240818490a94092a89052a94095a8928595439052a98143819081408184a082a0a980a28592859052408182a0a2859285954354a19381438182a053a851a850a8a2859184908484a1a381a081803182a0
private theorem box17503_15_gram2004_checked : box17503_15_gram2004.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2002_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2004_run (by decide +kernel)

def box17503_15_gram2002 : Tree 11 := .split 11 0xa28582a0a28582a0a28582a0a28582a0a25195a851a8 1 8 (141423225660397) box17503_15_gram2003 box17503_15_gram2004
private theorem box17503_15_gram2002_checked : box17503_15_gram2002.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2001_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2002_run box17503_15_gram2002_left_eq box17503_15_gram2002_right_eq box17503_15_gram2003_checked box17503_15_gram2004_checked

private def box17503_15_gram2005_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2001_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25184a051a8a081))).map Grid.toRows)
private def box17503_15_gram2005_run0 : Option (Grid 11) := box17503_15_gram2005_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2005_run0_eq : (box17503_15_gram2001_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25184a051a8a081)) = box17503_15_gram2005_run0 := by decide +kernel

private def box17503_15_gram2005_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2005_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_15_gram2005_run8 : Option (Grid 11) := box17503_15_gram2005_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2005_run8_eq : (box17503_15_gram2005_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0)) = box17503_15_gram2005_run8 := by decide +kernel

private def box17503_15_gram2005_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2005_run8.bind (run row17503Orientation.signs 2 0xa28582a0))).map Grid.toRows)
private def box17503_15_gram2005_run16 : Option (Grid 11) := box17503_15_gram2005_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2005_run16_eq : (box17503_15_gram2005_run8.bind (run row17503Orientation.signs 2 0xa28582a0)) = box17503_15_gram2005_run16 := by decide +kernel

private theorem box17503_15_gram2005_run : box17503_15_gram2001_right.bind (run row17503Orientation.signs 18 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25184a051a8a081) = box17503_15_gram2005_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25184a051a8a081 box17503_15_gram2005_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa28582a0a28582a0a28582a0a28582a0a28582a0 box17503_15_gram2005_run8_eq (box17503_15_gram2005_run16_eq))

private def box17503_15_gram2005_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2005_run16 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram2005_left : Option (Grid 11) := box17503_15_gram2005_leftRows.map Grid.ofRows
private theorem box17503_15_gram2005_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2005_run16 0 0 1 8 (141423225660397) false = box17503_15_gram2005_left := by decide +kernel

private def box17503_15_gram2005_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2005_run16 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram2005_right : Option (Grid 11) := box17503_15_gram2005_rightRows.map Grid.ofRows
private theorem box17503_15_gram2005_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2005_run16 0 0 1 8 (141423225660397) true = box17503_15_gram2005_right := by decide +kernel

private def box17503_15_gram2006_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2005_left.bind (run row17503Orientation.signs 8 0x40988094906260324081923184a021a032404298a28592859184954354a193814381408184a082a042a053a8918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_15_gram2006_run0 : Option (Grid 11) := box17503_15_gram2006_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2006_run0_eq : (box17503_15_gram2005_left.bind (run row17503Orientation.signs 8 0x40988094906260324081923184a021a032404298a28592859184954354a193814381408184a082a042a053a8918484a140a1a381a0818031)) = box17503_15_gram2006_run0 := by decide +kernel

private def box17503_15_gram2006_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2006_run0.bind (run row17503Orientation.signs 8 0x40988094906260324081923184a021a032404298a28592859184954354a193814381408184a082a0))).map Grid.toRows)
private def box17503_15_gram2006_run8 : Option (Grid 11) := box17503_15_gram2006_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2006_run8_eq : (box17503_15_gram2006_run0.bind (run row17503Orientation.signs 8 0x40988094906260324081923184a021a032404298a28592859184954354a193814381408184a082a0)) = box17503_15_gram2006_run8 := by decide +kernel

private def box17503_15_gram2006_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2006_run8.bind (run row17503Orientation.signs 8 0x40988094906260324081923184a021a032404298a2859285))).map Grid.toRows)
private def box17503_15_gram2006_run16 : Option (Grid 11) := box17503_15_gram2006_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2006_run16_eq : (box17503_15_gram2006_run8.bind (run row17503Orientation.signs 8 0x40988094906260324081923184a021a032404298a2859285)) = box17503_15_gram2006_run16 := by decide +kernel

private def box17503_15_gram2006_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2006_run16.bind (run row17503Orientation.signs 4 0x4098809490626032))).map Grid.toRows)
private def box17503_15_gram2006_run24 : Option (Grid 11) := box17503_15_gram2006_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2006_run24_eq : (box17503_15_gram2006_run16.bind (run row17503Orientation.signs 4 0x4098809490626032)) = box17503_15_gram2006_run24 := by decide +kernel

private theorem box17503_15_gram2006_run : box17503_15_gram2005_left.bind (run row17503Orientation.signs 28 0x40988094906260324081923184a021a032404298a28592859184954354a193814381408184a082a042a053a8918484a140a1a381a0818031) = box17503_15_gram2006_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x40988094906260324081923184a021a032404298a28592859184954354a193814381408184a082a042a053a8918484a140a1a381a0818031 box17503_15_gram2006_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x40988094906260324081923184a021a032404298a28592859184954354a193814381408184a082a0 box17503_15_gram2006_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x40988094906260324081923184a021a032404298a2859285 box17503_15_gram2006_run16_eq (box17503_15_gram2006_run24_eq)))

def box17503_15_gram2006 : Tree 11 := .close 28 0x40988094906260324081923184a021a032404298a28592859184954354a193814381408184a082a042a053a8918484a140a1a381a0818031
private theorem box17503_15_gram2006_checked : box17503_15_gram2006.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2005_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2006_run (by decide +kernel)

private def box17503_15_gram2007_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2005_right.bind (run row17503Orientation.signs 8 0x92a891a421a4429390529581903182a0a980a940213095a893a891a49052a980a940324095a892a84298a2859052a98182a042a0a98095a892a8a28591a4905284a082a0a98095a8a285905282a0a98095a892a8a2859052408182a0a98092a8a2859052a98182a092a8a285918495439582a981438184a082a093a892a8a28591849243a9814381408184a082a042a032404298a285928591849543408184a082a0a285908454a193814381408184a082a042a053a851a850a8a285918484a1a381a0814081803182a0))).map Grid.toRows)
private def box17503_15_gram2007_run0 : Option (Grid 11) := box17503_15_gram2007_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2007_run0_eq : (box17503_15_gram2005_right.bind (run row17503Orientation.signs 8 0x92a891a421a4429390529581903182a0a980a940213095a893a891a49052a980a940324095a892a84298a2859052a98182a042a0a98095a892a8a28591a4905284a082a0a98095a8a285905282a0a98095a892a8a2859052408182a0a98092a8a2859052a98182a092a8a285918495439582a981438184a082a093a892a8a28591849243a9814381408184a082a042a032404298a285928591849543408184a082a0a285908454a193814381408184a082a042a053a851a850a8a285918484a1a381a0814081803182a0)) = box17503_15_gram2007_run0 := by decide +kernel

private def box17503_15_gram2007_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2007_run0.bind (run row17503Orientation.signs 8 0x92a891a421a4429390529581903182a0a980a940213095a893a891a49052a980a940324095a892a84298a2859052a98182a042a0a98095a892a8a28591a4905284a082a0a98095a8a285905282a0a98095a892a8a2859052408182a0a98092a8a2859052a98182a092a8a285918495439582a981438184a082a093a892a8a28591849243a9814381408184a082a042a032404298a285928591849543408184a082a0a285908454a193814381408184a082a042a053a851a850a8))).map Grid.toRows)
private def box17503_15_gram2007_run8 : Option (Grid 11) := box17503_15_gram2007_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2007_run8_eq : (box17503_15_gram2007_run0.bind (run row17503Orientation.signs 8 0x92a891a421a4429390529581903182a0a980a940213095a893a891a49052a980a940324095a892a84298a2859052a98182a042a0a98095a892a8a28591a4905284a082a0a98095a8a285905282a0a98095a892a8a2859052408182a0a98092a8a2859052a98182a092a8a285918495439582a981438184a082a093a892a8a28591849243a9814381408184a082a042a032404298a285928591849543408184a082a0a285908454a193814381408184a082a042a053a851a850a8)) = box17503_15_gram2007_run8 := by decide +kernel

private def box17503_15_gram2007_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2007_run8.bind (run row17503Orientation.signs 8 0x92a891a421a4429390529581903182a0a980a940213095a893a891a49052a980a940324095a892a84298a2859052a98182a042a0a98095a892a8a28591a4905284a082a0a98095a8a285905282a0a98095a892a8a2859052408182a0a98092a8a2859052a98182a092a8a285918495439582a981438184a082a093a892a8a28591849243a9814381408184a082a042a032404298a285928591849543408184a082a0a285908454a19381))).map Grid.toRows)
private def box17503_15_gram2007_run16 : Option (Grid 11) := box17503_15_gram2007_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2007_run16_eq : (box17503_15_gram2007_run8.bind (run row17503Orientation.signs 8 0x92a891a421a4429390529581903182a0a980a940213095a893a891a49052a980a940324095a892a84298a2859052a98182a042a0a98095a892a8a28591a4905284a082a0a98095a8a285905282a0a98095a892a8a2859052408182a0a98092a8a2859052a98182a092a8a285918495439582a981438184a082a093a892a8a28591849243a9814381408184a082a042a032404298a285928591849543408184a082a0a285908454a19381)) = box17503_15_gram2007_run16 := by decide +kernel

private def box17503_15_gram2007_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2007_run16.bind (run row17503Orientation.signs 8 0x92a891a421a4429390529581903182a0a980a940213095a893a891a49052a980a940324095a892a84298a2859052a98182a042a0a98095a892a8a28591a4905284a082a0a98095a8a285905282a0a98095a892a8a2859052408182a0a98092a8a2859052a98182a092a8a285918495439582a981438184a082a093a892a8a28591849243a9814381408184a082a042a032404298a28592859184))).map Grid.toRows)
private def box17503_15_gram2007_run24 : Option (Grid 11) := box17503_15_gram2007_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2007_run24_eq : (box17503_15_gram2007_run16.bind (run row17503Orientation.signs 8 0x92a891a421a4429390529581903182a0a980a940213095a893a891a49052a980a940324095a892a84298a2859052a98182a042a0a98095a892a8a28591a4905284a082a0a98095a8a285905282a0a98095a892a8a2859052408182a0a98092a8a2859052a98182a092a8a285918495439582a981438184a082a093a892a8a28591849243a9814381408184a082a042a032404298a28592859184)) = box17503_15_gram2007_run24 := by decide +kernel

private def box17503_15_gram2007_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2007_run24.bind (run row17503Orientation.signs 8 0x92a891a421a4429390529581903182a0a980a940213095a893a891a49052a980a940324095a892a84298a2859052a98182a042a0a98095a892a8a28591a4905284a082a0a98095a8a285905282a0a98095a892a8a2859052408182a0a98092a8a2859052a98182a092a8a285918495439582a981438184a082a093a892a8a28591849243a98143814081))).map Grid.toRows)
private def box17503_15_gram2007_run32 : Option (Grid 11) := box17503_15_gram2007_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2007_run32_eq : (box17503_15_gram2007_run24.bind (run row17503Orientation.signs 8 0x92a891a421a4429390529581903182a0a980a940213095a893a891a49052a980a940324095a892a84298a2859052a98182a042a0a98095a892a8a28591a4905284a082a0a98095a8a285905282a0a98095a892a8a2859052408182a0a98092a8a2859052a98182a092a8a285918495439582a981438184a082a093a892a8a28591849243a98143814081)) = box17503_15_gram2007_run32 := by decide +kernel

private def box17503_15_gram2007_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2007_run32.bind (run row17503Orientation.signs 8 0x92a891a421a4429390529581903182a0a980a940213095a893a891a49052a980a940324095a892a84298a2859052a98182a042a0a98095a892a8a28591a4905284a082a0a98095a8a285905282a0a98095a892a8a2859052408182a0a98092a8a2859052a98182a092a8a285918495439582a981438184a082a0))).map Grid.toRows)
private def box17503_15_gram2007_run40 : Option (Grid 11) := box17503_15_gram2007_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2007_run40_eq : (box17503_15_gram2007_run32.bind (run row17503Orientation.signs 8 0x92a891a421a4429390529581903182a0a980a940213095a893a891a49052a980a940324095a892a84298a2859052a98182a042a0a98095a892a8a28591a4905284a082a0a98095a8a285905282a0a98095a892a8a2859052408182a0a98092a8a2859052a98182a092a8a285918495439582a981438184a082a0)) = box17503_15_gram2007_run40 := by decide +kernel

private def box17503_15_gram2007_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2007_run40.bind (run row17503Orientation.signs 8 0x92a891a421a4429390529581903182a0a980a940213095a893a891a49052a980a940324095a892a84298a2859052a98182a042a0a98095a892a8a28591a4905284a082a0a98095a8a285905282a0a98095a892a8a2859052408182a0a98092a8a2859052a98182a092a8))).map Grid.toRows)
private def box17503_15_gram2007_run48 : Option (Grid 11) := box17503_15_gram2007_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2007_run48_eq : (box17503_15_gram2007_run40.bind (run row17503Orientation.signs 8 0x92a891a421a4429390529581903182a0a980a940213095a893a891a49052a980a940324095a892a84298a2859052a98182a042a0a98095a892a8a28591a4905284a082a0a98095a8a285905282a0a98095a892a8a2859052408182a0a98092a8a2859052a98182a092a8)) = box17503_15_gram2007_run48 := by decide +kernel

private def box17503_15_gram2007_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2007_run48.bind (run row17503Orientation.signs 8 0x92a891a421a4429390529581903182a0a980a940213095a893a891a49052a980a940324095a892a84298a2859052a98182a042a0a98095a892a8a28591a4905284a082a0a98095a8a285905282a0a98095a892a8a28590524081))).map Grid.toRows)
private def box17503_15_gram2007_run56 : Option (Grid 11) := box17503_15_gram2007_run56Rows.map Grid.ofRows
private theorem box17503_15_gram2007_run56_eq : (box17503_15_gram2007_run48.bind (run row17503Orientation.signs 8 0x92a891a421a4429390529581903182a0a980a940213095a893a891a49052a980a940324095a892a84298a2859052a98182a042a0a98095a892a8a28591a4905284a082a0a98095a8a285905282a0a98095a892a8a28590524081)) = box17503_15_gram2007_run56 := by decide +kernel

private def box17503_15_gram2007_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2007_run56.bind (run row17503Orientation.signs 8 0x92a891a421a4429390529581903182a0a980a940213095a893a891a49052a980a940324095a892a84298a2859052a98182a042a0a98095a892a8a28591a4905284a082a0a98095a8a285))).map Grid.toRows)
private def box17503_15_gram2007_run64 : Option (Grid 11) := box17503_15_gram2007_run64Rows.map Grid.ofRows
private theorem box17503_15_gram2007_run64_eq : (box17503_15_gram2007_run56.bind (run row17503Orientation.signs 8 0x92a891a421a4429390529581903182a0a980a940213095a893a891a49052a980a940324095a892a84298a2859052a98182a042a0a98095a892a8a28591a4905284a082a0a98095a8a285)) = box17503_15_gram2007_run64 := by decide +kernel

private def box17503_15_gram2007_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2007_run64.bind (run row17503Orientation.signs 8 0x92a891a421a4429390529581903182a0a980a940213095a893a891a49052a980a940324095a892a84298a2859052a98182a042a0a98095a892a8))).map Grid.toRows)
private def box17503_15_gram2007_run72 : Option (Grid 11) := box17503_15_gram2007_run72Rows.map Grid.ofRows
private theorem box17503_15_gram2007_run72_eq : (box17503_15_gram2007_run64.bind (run row17503Orientation.signs 8 0x92a891a421a4429390529581903182a0a980a940213095a893a891a49052a980a940324095a892a84298a2859052a98182a042a0a98095a892a8)) = box17503_15_gram2007_run72 := by decide +kernel

private def box17503_15_gram2007_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2007_run72.bind (run row17503Orientation.signs 8 0x92a891a421a4429390529581903182a0a980a940213095a893a891a49052a980a940324095a892a84298))).map Grid.toRows)
private def box17503_15_gram2007_run80 : Option (Grid 11) := box17503_15_gram2007_run80Rows.map Grid.ofRows
private theorem box17503_15_gram2007_run80_eq : (box17503_15_gram2007_run72.bind (run row17503Orientation.signs 8 0x92a891a421a4429390529581903182a0a980a940213095a893a891a49052a980a940324095a892a84298)) = box17503_15_gram2007_run80 := by decide +kernel

private def box17503_15_gram2007_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2007_run80.bind (run row17503Orientation.signs 8 0x92a891a421a4429390529581903182a0a980a940213095a893a8))).map Grid.toRows)
private def box17503_15_gram2007_run88 : Option (Grid 11) := box17503_15_gram2007_run88Rows.map Grid.ofRows
private theorem box17503_15_gram2007_run88_eq : (box17503_15_gram2007_run80.bind (run row17503Orientation.signs 8 0x92a891a421a4429390529581903182a0a980a940213095a893a8)) = box17503_15_gram2007_run88 := by decide +kernel

private def box17503_15_gram2007_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2007_run88.bind (run row17503Orientation.signs 5 0x92a891a421a442939052))).map Grid.toRows)
private def box17503_15_gram2007_run96 : Option (Grid 11) := box17503_15_gram2007_run96Rows.map Grid.ofRows
private theorem box17503_15_gram2007_run96_eq : (box17503_15_gram2007_run88.bind (run row17503Orientation.signs 5 0x92a891a421a442939052)) = box17503_15_gram2007_run96 := by decide +kernel

private theorem box17503_15_gram2007_run : box17503_15_gram2005_right.bind (run row17503Orientation.signs 101 0x92a891a421a4429390529581903182a0a980a940213095a893a891a49052a980a940324095a892a84298a2859052a98182a042a0a98095a892a8a28591a4905284a082a0a98095a8a285905282a0a98095a892a8a2859052408182a0a98092a8a2859052a98182a092a8a285918495439582a981438184a082a093a892a8a28591849243a9814381408184a082a042a032404298a285928591849543408184a082a0a285908454a193814381408184a082a042a053a851a850a8a285918484a1a381a0814081803182a0) = box17503_15_gram2007_run96 :=
  run_from_eq row17503Orientation.signs 8 93 0x92a891a421a4429390529581903182a0a980a940213095a893a891a49052a980a940324095a892a84298a2859052a98182a042a0a98095a892a8a28591a4905284a082a0a98095a8a285905282a0a98095a892a8a2859052408182a0a98092a8a2859052a98182a092a8a285918495439582a981438184a082a093a892a8a28591849243a9814381408184a082a042a032404298a285928591849543408184a082a0a285908454a193814381408184a082a042a053a851a850a8a285918484a1a381a0814081803182a0 box17503_15_gram2007_run0_eq (run_from_eq row17503Orientation.signs 8 85 0x92a891a421a4429390529581903182a0a980a940213095a893a891a49052a980a940324095a892a84298a2859052a98182a042a0a98095a892a8a28591a4905284a082a0a98095a8a285905282a0a98095a892a8a2859052408182a0a98092a8a2859052a98182a092a8a285918495439582a981438184a082a093a892a8a28591849243a9814381408184a082a042a032404298a285928591849543408184a082a0a285908454a193814381408184a082a042a053a851a850a8 box17503_15_gram2007_run8_eq (run_from_eq row17503Orientation.signs 8 77 0x92a891a421a4429390529581903182a0a980a940213095a893a891a49052a980a940324095a892a84298a2859052a98182a042a0a98095a892a8a28591a4905284a082a0a98095a8a285905282a0a98095a892a8a2859052408182a0a98092a8a2859052a98182a092a8a285918495439582a981438184a082a093a892a8a28591849243a9814381408184a082a042a032404298a285928591849543408184a082a0a285908454a19381 box17503_15_gram2007_run16_eq (run_from_eq row17503Orientation.signs 8 69 0x92a891a421a4429390529581903182a0a980a940213095a893a891a49052a980a940324095a892a84298a2859052a98182a042a0a98095a892a8a28591a4905284a082a0a98095a8a285905282a0a98095a892a8a2859052408182a0a98092a8a2859052a98182a092a8a285918495439582a981438184a082a093a892a8a28591849243a9814381408184a082a042a032404298a28592859184 box17503_15_gram2007_run24_eq (run_from_eq row17503Orientation.signs 8 61 0x92a891a421a4429390529581903182a0a980a940213095a893a891a49052a980a940324095a892a84298a2859052a98182a042a0a98095a892a8a28591a4905284a082a0a98095a8a285905282a0a98095a892a8a2859052408182a0a98092a8a2859052a98182a092a8a285918495439582a981438184a082a093a892a8a28591849243a98143814081 box17503_15_gram2007_run32_eq (run_from_eq row17503Orientation.signs 8 53 0x92a891a421a4429390529581903182a0a980a940213095a893a891a49052a980a940324095a892a84298a2859052a98182a042a0a98095a892a8a28591a4905284a082a0a98095a8a285905282a0a98095a892a8a2859052408182a0a98092a8a2859052a98182a092a8a285918495439582a981438184a082a0 box17503_15_gram2007_run40_eq (run_from_eq row17503Orientation.signs 8 45 0x92a891a421a4429390529581903182a0a980a940213095a893a891a49052a980a940324095a892a84298a2859052a98182a042a0a98095a892a8a28591a4905284a082a0a98095a8a285905282a0a98095a892a8a2859052408182a0a98092a8a2859052a98182a092a8 box17503_15_gram2007_run48_eq (run_from_eq row17503Orientation.signs 8 37 0x92a891a421a4429390529581903182a0a980a940213095a893a891a49052a980a940324095a892a84298a2859052a98182a042a0a98095a892a8a28591a4905284a082a0a98095a8a285905282a0a98095a892a8a28590524081 box17503_15_gram2007_run56_eq (run_from_eq row17503Orientation.signs 8 29 0x92a891a421a4429390529581903182a0a980a940213095a893a891a49052a980a940324095a892a84298a2859052a98182a042a0a98095a892a8a28591a4905284a082a0a98095a8a285 box17503_15_gram2007_run64_eq (run_from_eq row17503Orientation.signs 8 21 0x92a891a421a4429390529581903182a0a980a940213095a893a891a49052a980a940324095a892a84298a2859052a98182a042a0a98095a892a8 box17503_15_gram2007_run72_eq (run_from_eq row17503Orientation.signs 8 13 0x92a891a421a4429390529581903182a0a980a940213095a893a891a49052a980a940324095a892a84298 box17503_15_gram2007_run80_eq (run_from_eq row17503Orientation.signs 8 5 0x92a891a421a4429390529581903182a0a980a940213095a893a8 box17503_15_gram2007_run88_eq (box17503_15_gram2007_run96_eq))))))))))))

private def box17503_15_gram2007_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2007_run96 0 0 1 10 (145841692991968) false).map Grid.toRows)
private def box17503_15_gram2007_left : Option (Grid 11) := box17503_15_gram2007_leftRows.map Grid.ofRows
private theorem box17503_15_gram2007_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2007_run96 0 0 1 10 (145841692991968) false = box17503_15_gram2007_left := by decide +kernel

private def box17503_15_gram2007_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2007_run96 0 0 1 10 (145841692991968) true).map Grid.toRows)
private def box17503_15_gram2007_right : Option (Grid 11) := box17503_15_gram2007_rightRows.map Grid.ofRows
private theorem box17503_15_gram2007_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2007_run96 0 0 1 10 (145841692991968) true = box17503_15_gram2007_right := by decide +kernel

private def box17503_15_gram2008_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2007_left.bind (run row17503Orientation.signs 7 0xa941a921918021309120a2103210))).map Grid.toRows)
private def box17503_15_gram2008_run0 : Option (Grid 11) := box17503_15_gram2008_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2008_run0_eq : (box17503_15_gram2007_left.bind (run row17503Orientation.signs 7 0xa941a921918021309120a2103210)) = box17503_15_gram2008_run0 := by decide +kernel

private theorem box17503_15_gram2008_run : box17503_15_gram2007_left.bind (run row17503Orientation.signs 7 0xa941a921918021309120a2103210) = box17503_15_gram2008_run0 :=
  box17503_15_gram2008_run0_eq

def box17503_15_gram2008 : Tree 11 := .close 7 0xa941a921918021309120a2103210
private theorem box17503_15_gram2008_checked : box17503_15_gram2008.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2007_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2008_run (by decide +kernel)

private def box17503_15_gram2009_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2007_right.bind (run row17503Orientation.signs 6 0xa941a9219180213091203210))).map Grid.toRows)
private def box17503_15_gram2009_run0 : Option (Grid 11) := box17503_15_gram2009_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2009_run0_eq : (box17503_15_gram2007_right.bind (run row17503Orientation.signs 6 0xa941a9219180213091203210)) = box17503_15_gram2009_run0 := by decide +kernel

private theorem box17503_15_gram2009_run : box17503_15_gram2007_right.bind (run row17503Orientation.signs 6 0xa941a9219180213091203210) = box17503_15_gram2009_run0 :=
  box17503_15_gram2009_run0_eq

def box17503_15_gram2009 : Tree 11 := .close 6 0xa941a9219180213091203210
private theorem box17503_15_gram2009_checked : box17503_15_gram2009.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2007_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2009_run (by decide +kernel)

def box17503_15_gram2007 : Tree 11 := .split 101 0x92a891a421a4429390529581903182a0a980a940213095a893a891a49052a980a940324095a892a84298a2859052a98182a042a0a98095a892a8a28591a4905284a082a0a98095a8a285905282a0a98095a892a8a2859052408182a0a98092a8a2859052a98182a092a8a285918495439582a981438184a082a093a892a8a28591849243a9814381408184a082a042a032404298a285928591849543408184a082a0a285908454a193814381408184a082a042a053a851a850a8a285918484a1a381a0814081803182a0 1 10 (145841692991968) box17503_15_gram2008 box17503_15_gram2009
private theorem box17503_15_gram2007_checked : box17503_15_gram2007.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2005_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2007_run box17503_15_gram2007_left_eq box17503_15_gram2007_right_eq box17503_15_gram2008_checked box17503_15_gram2009_checked

def box17503_15_gram2005 : Tree 11 := .split 18 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25184a051a8a081 1 8 (141423225660397) box17503_15_gram2006 box17503_15_gram2007
private theorem box17503_15_gram2005_checked : box17503_15_gram2005.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2001_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2005_run box17503_15_gram2005_left_eq box17503_15_gram2005_right_eq box17503_15_gram2006_checked box17503_15_gram2007_checked

def box17503_15_gram2001 : Tree 11 := .split 6 0x904151a4918484a140a1a041 8 10 (-41473249224938) box17503_15_gram2002 box17503_15_gram2005
private theorem box17503_15_gram2001_checked : box17503_15_gram2001.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1993_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2001_run box17503_15_gram2001_left_eq box17503_15_gram2001_right_eq box17503_15_gram2002_checked box17503_15_gram2005_checked

def box17503_15_gram1993 : Tree 11 := .split 2 0xa0818031 1 10 (139702372770378) box17503_15_gram1994 box17503_15_gram2001
private theorem box17503_15_gram1993_checked : box17503_15_gram1993.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1987_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1993_run box17503_15_gram1993_left_eq box17503_15_gram1993_right_eq box17503_15_gram1994_checked box17503_15_gram2001_checked

def box17503_15_gram1987 : Tree 11 := .split 0 0x0 1 8 (129488755795221) box17503_15_gram1988 box17503_15_gram1993
theorem box17503_15_gram1987_checked : box17503_15_gram1987.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1986_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1987_run box17503_15_gram1987_left_eq box17503_15_gram1987_right_eq box17503_15_gram1988_checked box17503_15_gram1993_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
