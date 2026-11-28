module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

/-! # Gram checks for row 17503 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_8_gram1465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1441_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_8_gram1465_run0 : Option (Grid 11) := box17503_8_gram1465_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1465_run0_eq : (box17503_8_gram1441_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_8_gram1465_run0 := by decide +kernel

private theorem box17503_8_gram1465_run : box17503_8_gram1441_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_8_gram1465_run0 :=
  box17503_8_gram1465_run0_eq

private def box17503_8_gram1465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1465_run0 0 0 8 10 (-21366643384857) false).map Grid.toRows)
private def box17503_8_gram1465_left : Option (Grid 11) := box17503_8_gram1465_leftRows.map Grid.ofRows
private theorem box17503_8_gram1465_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1465_run0 0 0 8 10 (-21366643384857) false = box17503_8_gram1465_left := by decide +kernel

private def box17503_8_gram1465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1465_run0 0 0 8 10 (-21366643384857) true).map Grid.toRows)
private def box17503_8_gram1465_right : Option (Grid 11) := box17503_8_gram1465_rightRows.map Grid.ofRows
private theorem box17503_8_gram1465_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1465_run0 0 0 8 10 (-21366643384857) true = box17503_8_gram1465_right := by decide +kernel

private theorem box17503_8_gram1466_run : box17503_8_gram1465_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram1465_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram1465_left

private def box17503_8_gram1466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1465_left 0 0 1 8 (124662301298082) false).map Grid.toRows)
private def box17503_8_gram1466_left : Option (Grid 11) := box17503_8_gram1466_leftRows.map Grid.ofRows
private theorem box17503_8_gram1466_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1465_left 0 0 1 8 (124662301298082) false = box17503_8_gram1466_left := by decide +kernel

private def box17503_8_gram1466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1465_left 0 0 1 8 (124662301298082) true).map Grid.toRows)
private def box17503_8_gram1466_right : Option (Grid 11) := box17503_8_gram1466_rightRows.map Grid.ofRows
private theorem box17503_8_gram1466_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1465_left 0 0 1 8 (124662301298082) true = box17503_8_gram1466_right := by decide +kernel

private def box17503_8_gram1467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1466_left.bind (run row17503Orientation.signs 8 0xa28582a0a2859084904182a0a2859184408184a082a0a08140818031))).map Grid.toRows)
private def box17503_8_gram1467_run0 : Option (Grid 11) := box17503_8_gram1467_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1467_run0_eq : (box17503_8_gram1466_left.bind (run row17503Orientation.signs 8 0xa28582a0a2859084904182a0a2859184408184a082a0a08140818031)) = box17503_8_gram1467_run0 := by decide +kernel

private def box17503_8_gram1467_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1467_run0.bind (run row17503Orientation.signs 6 0xa28582a0a2859084904182a0))).map Grid.toRows)
private def box17503_8_gram1467_run8 : Option (Grid 11) := box17503_8_gram1467_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1467_run8_eq : (box17503_8_gram1467_run0.bind (run row17503Orientation.signs 6 0xa28582a0a2859084904182a0)) = box17503_8_gram1467_run8 := by decide +kernel

private theorem box17503_8_gram1467_run : box17503_8_gram1466_left.bind (run row17503Orientation.signs 14 0xa28582a0a2859084904182a0a2859184408184a082a0a08140818031) = box17503_8_gram1467_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa28582a0a2859084904182a0a2859184408184a082a0a08140818031 box17503_8_gram1467_run0_eq (box17503_8_gram1467_run8_eq)

private def box17503_8_gram1467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1467_run8 0 0 1 10 (185463671228634) false).map Grid.toRows)
private def box17503_8_gram1467_left : Option (Grid 11) := box17503_8_gram1467_leftRows.map Grid.ofRows
private theorem box17503_8_gram1467_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1467_run8 0 0 1 10 (185463671228634) false = box17503_8_gram1467_left := by decide +kernel

private def box17503_8_gram1467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1467_run8 0 0 1 10 (185463671228634) true).map Grid.toRows)
private def box17503_8_gram1467_right : Option (Grid 11) := box17503_8_gram1467_rightRows.map Grid.ofRows
private theorem box17503_8_gram1467_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1467_run8 0 0 1 10 (185463671228634) true = box17503_8_gram1467_right := by decide +kernel

private def box17503_8_gram1468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1467_left.bind (run row17503Orientation.signs 8 0x80949052923121a0958032404298a2859285918493814381908184a082a042a09580431050a8918484a140a1a081))).map Grid.toRows)
private def box17503_8_gram1468_run0 : Option (Grid 11) := box17503_8_gram1468_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1468_run0_eq : (box17503_8_gram1467_left.bind (run row17503Orientation.signs 8 0x80949052923121a0958032404298a2859285918493814381908184a082a042a09580431050a8918484a140a1a081)) = box17503_8_gram1468_run0 := by decide +kernel

private def box17503_8_gram1468_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1468_run0.bind (run row17503Orientation.signs 8 0x80949052923121a0958032404298a2859285918493814381908184a082a0))).map Grid.toRows)
private def box17503_8_gram1468_run8 : Option (Grid 11) := box17503_8_gram1468_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1468_run8_eq : (box17503_8_gram1468_run0.bind (run row17503Orientation.signs 8 0x80949052923121a0958032404298a2859285918493814381908184a082a0)) = box17503_8_gram1468_run8 := by decide +kernel

private def box17503_8_gram1468_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1468_run8.bind (run row17503Orientation.signs 7 0x80949052923121a0958032404298))).map Grid.toRows)
private def box17503_8_gram1468_run16 : Option (Grid 11) := box17503_8_gram1468_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1468_run16_eq : (box17503_8_gram1468_run8.bind (run row17503Orientation.signs 7 0x80949052923121a0958032404298)) = box17503_8_gram1468_run16 := by decide +kernel

private theorem box17503_8_gram1468_run : box17503_8_gram1467_left.bind (run row17503Orientation.signs 23 0x80949052923121a0958032404298a2859285918493814381908184a082a042a09580431050a8918484a140a1a081) = box17503_8_gram1468_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x80949052923121a0958032404298a2859285918493814381908184a082a042a09580431050a8918484a140a1a081 box17503_8_gram1468_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x80949052923121a0958032404298a2859285918493814381908184a082a0 box17503_8_gram1468_run8_eq (box17503_8_gram1468_run16_eq))

def box17503_8_gram1468 : Tree 11 := .close 23 0x80949052923121a0958032404298a2859285918493814381908184a082a042a09580431050a8918484a140a1a081
private theorem box17503_8_gram1468_checked : box17503_8_gram1468.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1467_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1468_run (by decide +kernel)

private def box17503_8_gram1469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1467_right.bind (run row17503Orientation.signs 8 0x938190819184438184a082a032a09580a310431050a850a240a1a041))).map Grid.toRows)
private def box17503_8_gram1469_run0 : Option (Grid 11) := box17503_8_gram1469_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1469_run0_eq : (box17503_8_gram1467_right.bind (run row17503Orientation.signs 8 0x938190819184438184a082a032a09580a310431050a850a240a1a041)) = box17503_8_gram1469_run0 := by decide +kernel

private def box17503_8_gram1469_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1469_run0.bind (run row17503Orientation.signs 6 0x938190819184438184a082a0))).map Grid.toRows)
private def box17503_8_gram1469_run8 : Option (Grid 11) := box17503_8_gram1469_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1469_run8_eq : (box17503_8_gram1469_run0.bind (run row17503Orientation.signs 6 0x938190819184438184a082a0)) = box17503_8_gram1469_run8 := by decide +kernel

private theorem box17503_8_gram1469_run : box17503_8_gram1467_right.bind (run row17503Orientation.signs 14 0x938190819184438184a082a032a09580a310431050a850a240a1a041) = box17503_8_gram1469_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x938190819184438184a082a032a09580a310431050a850a240a1a041 box17503_8_gram1469_run0_eq (box17503_8_gram1469_run8_eq)

private def box17503_8_gram1469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1469_run8 0 0 8 10 (-33989491680532) false).map Grid.toRows)
private def box17503_8_gram1469_left : Option (Grid 11) := box17503_8_gram1469_leftRows.map Grid.ofRows
private theorem box17503_8_gram1469_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1469_run8 0 0 8 10 (-33989491680532) false = box17503_8_gram1469_left := by decide +kernel

private def box17503_8_gram1469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1469_run8 0 0 8 10 (-33989491680532) true).map Grid.toRows)
private def box17503_8_gram1469_right : Option (Grid 11) := box17503_8_gram1469_rightRows.map Grid.ofRows
private theorem box17503_8_gram1469_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1469_run8 0 0 8 10 (-33989491680532) true = box17503_8_gram1469_right := by decide +kernel

private def box17503_8_gram1470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1469_left.bind (run row17503Orientation.signs 8 0x90a2a0929052a932a3219580213032a993a892a890a850a8a28592a3a943a980))).map Grid.toRows)
private def box17503_8_gram1470_run0 : Option (Grid 11) := box17503_8_gram1470_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1470_run0_eq : (box17503_8_gram1469_left.bind (run row17503Orientation.signs 8 0x90a2a0929052a932a3219580213032a993a892a890a850a8a28592a3a943a980)) = box17503_8_gram1470_run0 := by decide +kernel

private def box17503_8_gram1470_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1470_run0.bind (run row17503Orientation.signs 8 0x90a2a0929052a932a3219580213032a9))).map Grid.toRows)
private def box17503_8_gram1470_run8 : Option (Grid 11) := box17503_8_gram1470_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1470_run8_eq : (box17503_8_gram1470_run0.bind (run row17503Orientation.signs 8 0x90a2a0929052a932a3219580213032a9)) = box17503_8_gram1470_run8 := by decide +kernel

private theorem box17503_8_gram1470_run : box17503_8_gram1469_left.bind (run row17503Orientation.signs 16 0x90a2a0929052a932a3219580213032a993a892a890a850a8a28592a3a943a980) = box17503_8_gram1470_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x90a2a0929052a932a3219580213032a993a892a890a850a8a28592a3a943a980 box17503_8_gram1470_run0_eq (box17503_8_gram1470_run8_eq)

def box17503_8_gram1470 : Tree 11 := .close 16 0x90a2a0929052a932a3219580213032a993a892a890a850a8a28592a3a943a980
private theorem box17503_8_gram1470_checked : box17503_8_gram1470.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1469_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1470_run (by decide +kernel)

private def box17503_8_gram1471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1469_right.bind (run row17503Orientation.signs 8 0xa298a2859285829495a392a3a943938184a042a0a310431053a832a84298a2859285918440a1a08184a082a0a980))).map Grid.toRows)
private def box17503_8_gram1471_run0 : Option (Grid 11) := box17503_8_gram1471_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1471_run0_eq : (box17503_8_gram1469_right.bind (run row17503Orientation.signs 8 0xa298a2859285829495a392a3a943938184a042a0a310431053a832a84298a2859285918440a1a08184a082a0a980)) = box17503_8_gram1471_run0 := by decide +kernel

private def box17503_8_gram1471_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1471_run0.bind (run row17503Orientation.signs 8 0xa298a2859285829495a392a3a943938184a042a0a310431053a832a84298))).map Grid.toRows)
private def box17503_8_gram1471_run8 : Option (Grid 11) := box17503_8_gram1471_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1471_run8_eq : (box17503_8_gram1471_run0.bind (run row17503Orientation.signs 8 0xa298a2859285829495a392a3a943938184a042a0a310431053a832a84298)) = box17503_8_gram1471_run8 := by decide +kernel

private def box17503_8_gram1471_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1471_run8.bind (run row17503Orientation.signs 7 0xa298a2859285829495a392a3a943))).map Grid.toRows)
private def box17503_8_gram1471_run16 : Option (Grid 11) := box17503_8_gram1471_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1471_run16_eq : (box17503_8_gram1471_run8.bind (run row17503Orientation.signs 7 0xa298a2859285829495a392a3a943)) = box17503_8_gram1471_run16 := by decide +kernel

private theorem box17503_8_gram1471_run : box17503_8_gram1469_right.bind (run row17503Orientation.signs 23 0xa298a2859285829495a392a3a943938184a042a0a310431053a832a84298a2859285918440a1a08184a082a0a980) = box17503_8_gram1471_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa298a2859285829495a392a3a943938184a042a0a310431053a832a84298a2859285918440a1a08184a082a0a980 box17503_8_gram1471_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa298a2859285829495a392a3a943938184a042a0a310431053a832a84298 box17503_8_gram1471_run8_eq (box17503_8_gram1471_run16_eq))

def box17503_8_gram1471 : Tree 11 := .close 23 0xa298a2859285829495a392a3a943938184a042a0a310431053a832a84298a2859285918440a1a08184a082a0a980
private theorem box17503_8_gram1471_checked : box17503_8_gram1471.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1469_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1471_run (by decide +kernel)

def box17503_8_gram1469 : Tree 11 := .split 14 0x938190819184438184a082a032a09580a310431050a850a240a1a041 8 10 (-33989491680532) box17503_8_gram1470 box17503_8_gram1471
private theorem box17503_8_gram1469_checked : box17503_8_gram1469.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1467_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1469_run box17503_8_gram1469_left_eq box17503_8_gram1469_right_eq box17503_8_gram1470_checked box17503_8_gram1471_checked

def box17503_8_gram1467 : Tree 11 := .split 14 0xa28582a0a2859084904182a0a2859184408184a082a0a08140818031 1 10 (185463671228634) box17503_8_gram1468 box17503_8_gram1469
private theorem box17503_8_gram1467_checked : box17503_8_gram1467.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1466_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1467_run box17503_8_gram1467_left_eq box17503_8_gram1467_right_eq box17503_8_gram1468_checked box17503_8_gram1469_checked

private def box17503_8_gram1472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1466_right.bind (run row17503Orientation.signs 4 0x51a484a0a0818031))).map Grid.toRows)
private def box17503_8_gram1472_run0 : Option (Grid 11) := box17503_8_gram1472_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1472_run0_eq : (box17503_8_gram1466_right.bind (run row17503Orientation.signs 4 0x51a484a0a0818031)) = box17503_8_gram1472_run0 := by decide +kernel

private theorem box17503_8_gram1472_run : box17503_8_gram1466_right.bind (run row17503Orientation.signs 4 0x51a484a0a0818031) = box17503_8_gram1472_run0 :=
  box17503_8_gram1472_run0_eq

private def box17503_8_gram1472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1472_run0 0 0 1 10 (185463671228634) false).map Grid.toRows)
private def box17503_8_gram1472_left : Option (Grid 11) := box17503_8_gram1472_leftRows.map Grid.ofRows
private theorem box17503_8_gram1472_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1472_run0 0 0 1 10 (185463671228634) false = box17503_8_gram1472_left := by decide +kernel

private def box17503_8_gram1472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1472_run0 0 0 1 10 (185463671228634) true).map Grid.toRows)
private def box17503_8_gram1472_right : Option (Grid 11) := box17503_8_gram1472_rightRows.map Grid.ofRows
private theorem box17503_8_gram1472_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1472_run0 0 0 1 10 (185463671228634) true = box17503_8_gram1472_right := by decide +kernel

private def box17503_8_gram1473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1472_left.bind (run row17503Orientation.signs 3 0x51a454a1a081))).map Grid.toRows)
private def box17503_8_gram1473_run0 : Option (Grid 11) := box17503_8_gram1473_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1473_run0_eq : (box17503_8_gram1472_left.bind (run row17503Orientation.signs 3 0x51a454a1a081)) = box17503_8_gram1473_run0 := by decide +kernel

private theorem box17503_8_gram1473_run : box17503_8_gram1472_left.bind (run row17503Orientation.signs 3 0x51a454a1a081) = box17503_8_gram1473_run0 :=
  box17503_8_gram1473_run0_eq

private def box17503_8_gram1473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1473_run0 0 0 8 10 (-33989491680532) false).map Grid.toRows)
private def box17503_8_gram1473_left : Option (Grid 11) := box17503_8_gram1473_leftRows.map Grid.ofRows
private theorem box17503_8_gram1473_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1473_run0 0 0 8 10 (-33989491680532) false = box17503_8_gram1473_left := by decide +kernel

private def box17503_8_gram1473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1473_run0 0 0 8 10 (-33989491680532) true).map Grid.toRows)
private def box17503_8_gram1473_right : Option (Grid 11) := box17503_8_gram1473_rightRows.map Grid.ofRows
private theorem box17503_8_gram1473_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1473_run0 0 0 8 10 (-33989491680532) true = box17503_8_gram1473_right := by decide +kernel

private def box17503_8_gram1474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1473_left.bind (run row17503Orientation.signs 7 0xa28582a0a28582a050a1a25151a8))).map Grid.toRows)
private def box17503_8_gram1474_run0 : Option (Grid 11) := box17503_8_gram1474_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1474_run0_eq : (box17503_8_gram1473_left.bind (run row17503Orientation.signs 7 0xa28582a0a28582a050a1a25151a8)) = box17503_8_gram1474_run0 := by decide +kernel

private theorem box17503_8_gram1474_run : box17503_8_gram1473_left.bind (run row17503Orientation.signs 7 0xa28582a0a28582a050a1a25151a8) = box17503_8_gram1474_run0 :=
  box17503_8_gram1474_run0_eq

private def box17503_8_gram1474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1474_run0 0 0 1 8 (136899671002453) false).map Grid.toRows)
private def box17503_8_gram1474_left : Option (Grid 11) := box17503_8_gram1474_leftRows.map Grid.ofRows
private theorem box17503_8_gram1474_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1474_run0 0 0 1 8 (136899671002453) false = box17503_8_gram1474_left := by decide +kernel

private def box17503_8_gram1474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1474_run0 0 0 1 8 (136899671002453) true).map Grid.toRows)
private def box17503_8_gram1474_right : Option (Grid 11) := box17503_8_gram1474_rightRows.map Grid.ofRows
private theorem box17503_8_gram1474_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1474_run0 0 0 1 8 (136899671002453) true = box17503_8_gram1474_right := by decide +kernel

private def box17503_8_gram1475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1474_left.bind (run row17503Orientation.signs 8 0x40934392905242a13240213032a993a892a832a84298a2859285a943954354a1a98193814381904182a042a053a851a850a8918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_8_gram1475_run0 : Option (Grid 11) := box17503_8_gram1475_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1475_run0_eq : (box17503_8_gram1474_left.bind (run row17503Orientation.signs 8 0x40934392905242a13240213032a993a892a832a84298a2859285a943954354a1a98193814381904182a042a053a851a850a8918484a140a1a381a0818031)) = box17503_8_gram1475_run0 := by decide +kernel

private def box17503_8_gram1475_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1475_run0.bind (run row17503Orientation.signs 8 0x40934392905242a13240213032a993a892a832a84298a2859285a943954354a1a98193814381904182a042a053a8))).map Grid.toRows)
private def box17503_8_gram1475_run8 : Option (Grid 11) := box17503_8_gram1475_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1475_run8_eq : (box17503_8_gram1475_run0.bind (run row17503Orientation.signs 8 0x40934392905242a13240213032a993a892a832a84298a2859285a943954354a1a98193814381904182a042a053a8)) = box17503_8_gram1475_run8 := by decide +kernel

private def box17503_8_gram1475_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1475_run8.bind (run row17503Orientation.signs 8 0x40934392905242a13240213032a993a892a832a84298a2859285a9439543))).map Grid.toRows)
private def box17503_8_gram1475_run16 : Option (Grid 11) := box17503_8_gram1475_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1475_run16_eq : (box17503_8_gram1475_run8.bind (run row17503Orientation.signs 8 0x40934392905242a13240213032a993a892a832a84298a2859285a9439543)) = box17503_8_gram1475_run16 := by decide +kernel

private def box17503_8_gram1475_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1475_run16.bind (run row17503Orientation.signs 7 0x40934392905242a13240213032a9))).map Grid.toRows)
private def box17503_8_gram1475_run24 : Option (Grid 11) := box17503_8_gram1475_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1475_run24_eq : (box17503_8_gram1475_run16.bind (run row17503Orientation.signs 7 0x40934392905242a13240213032a9)) = box17503_8_gram1475_run24 := by decide +kernel

private theorem box17503_8_gram1475_run : box17503_8_gram1474_left.bind (run row17503Orientation.signs 31 0x40934392905242a13240213032a993a892a832a84298a2859285a943954354a1a98193814381904182a042a053a851a850a8918484a140a1a381a0818031) = box17503_8_gram1475_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x40934392905242a13240213032a993a892a832a84298a2859285a943954354a1a98193814381904182a042a053a851a850a8918484a140a1a381a0818031 box17503_8_gram1475_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x40934392905242a13240213032a993a892a832a84298a2859285a943954354a1a98193814381904182a042a053a8 box17503_8_gram1475_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x40934392905242a13240213032a993a892a832a84298a2859285a9439543 box17503_8_gram1475_run16_eq (box17503_8_gram1475_run24_eq)))

def box17503_8_gram1475 : Tree 11 := .close 31 0x40934392905242a13240213032a993a892a832a84298a2859285a943954354a1a98193814381904182a042a053a851a850a8918484a140a1a381a0818031
private theorem box17503_8_gram1475_checked : box17503_8_gram1475.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1474_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1475_run (by decide +kernel)

private def box17503_8_gram1476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1474_right.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_8_gram1476_run0 : Option (Grid 11) := box17503_8_gram1476_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1476_run0_eq : (box17503_8_gram1474_right.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031)) = box17503_8_gram1476_run0 := by decide +kernel

private def box17503_8_gram1476_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1476_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a981938143814081))).map Grid.toRows)
private def box17503_8_gram1476_run8 : Option (Grid 11) := box17503_8_gram1476_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1476_run8_eq : (box17503_8_gram1476_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a981938143814081)) = box17503_8_gram1476_run8 := by decide +kernel

private def box17503_8_gram1476_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1476_run8.bind (run row17503Orientation.signs 4 0x8094905292a8a285))).map Grid.toRows)
private def box17503_8_gram1476_run16 : Option (Grid 11) := box17503_8_gram1476_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1476_run16_eq : (box17503_8_gram1476_run8.bind (run row17503Orientation.signs 4 0x8094905292a8a285)) = box17503_8_gram1476_run16 := by decide +kernel

private theorem box17503_8_gram1476_run : box17503_8_gram1474_right.bind (run row17503Orientation.signs 20 0x8094905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031) = box17503_8_gram1476_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x8094905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031 box17503_8_gram1476_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x8094905292a8a2859285a943954354a1a981938143814081 box17503_8_gram1476_run8_eq (box17503_8_gram1476_run16_eq))

def box17503_8_gram1476 : Tree 11 := .close 20 0x8094905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031
private theorem box17503_8_gram1476_checked : box17503_8_gram1476.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1474_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1476_run (by decide +kernel)

def box17503_8_gram1474 : Tree 11 := .split 7 0xa28582a0a28582a050a1a25151a8 1 8 (136899671002453) box17503_8_gram1475 box17503_8_gram1476
private theorem box17503_8_gram1474_checked : box17503_8_gram1474.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1473_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1474_run box17503_8_gram1474_left_eq box17503_8_gram1474_right_eq box17503_8_gram1475_checked box17503_8_gram1476_checked

private def box17503_8_gram1477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1473_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a054a150a1a25153a851a8918484a1a381a081))).map Grid.toRows)
private def box17503_8_gram1477_run0 : Option (Grid 11) := box17503_8_gram1477_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1477_run0_eq : (box17503_8_gram1473_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a054a150a1a25153a851a8918484a1a381a081)) = box17503_8_gram1477_run0 := by decide +kernel

private def box17503_8_gram1477_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1477_run0.bind (run row17503Orientation.signs 5 0xa28582a0a28582a054a1))).map Grid.toRows)
private def box17503_8_gram1477_run8 : Option (Grid 11) := box17503_8_gram1477_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1477_run8_eq : (box17503_8_gram1477_run0.bind (run row17503Orientation.signs 5 0xa28582a0a28582a054a1)) = box17503_8_gram1477_run8 := by decide +kernel

private theorem box17503_8_gram1477_run : box17503_8_gram1473_right.bind (run row17503Orientation.signs 13 0xa28582a0a28582a054a150a1a25153a851a8918484a1a381a081) = box17503_8_gram1477_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa28582a0a28582a054a150a1a25153a851a8918484a1a381a081 box17503_8_gram1477_run0_eq (box17503_8_gram1477_run8_eq)

private def box17503_8_gram1477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1477_run8 0 0 1 8 (136899671002453) false).map Grid.toRows)
private def box17503_8_gram1477_left : Option (Grid 11) := box17503_8_gram1477_leftRows.map Grid.ofRows
private theorem box17503_8_gram1477_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1477_run8 0 0 1 8 (136899671002453) false = box17503_8_gram1477_left := by decide +kernel

private def box17503_8_gram1477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1477_run8 0 0 1 8 (136899671002453) true).map Grid.toRows)
private def box17503_8_gram1477_right : Option (Grid 11) := box17503_8_gram1477_rightRows.map Grid.ofRows
private theorem box17503_8_gram1477_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1477_run8 0 0 1 8 (136899671002453) true = box17503_8_gram1477_right := by decide +kernel

private def box17503_8_gram1478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1477_left.bind (run row17503Orientation.signs 8 0x328082a932a993a892a8a298a28592a3a943a981938182a04310918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_8_gram1478_run0 : Option (Grid 11) := box17503_8_gram1478_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1478_run0_eq : (box17503_8_gram1477_left.bind (run row17503Orientation.signs 8 0x328082a932a993a892a8a298a28592a3a943a981938182a04310918484a140a1a381a0818031)) = box17503_8_gram1478_run0 := by decide +kernel

private def box17503_8_gram1478_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1478_run0.bind (run row17503Orientation.signs 8 0x328082a932a993a892a8a298a28592a3a943a9819381))).map Grid.toRows)
private def box17503_8_gram1478_run8 : Option (Grid 11) := box17503_8_gram1478_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1478_run8_eq : (box17503_8_gram1478_run0.bind (run row17503Orientation.signs 8 0x328082a932a993a892a8a298a28592a3a943a9819381)) = box17503_8_gram1478_run8 := by decide +kernel

private def box17503_8_gram1478_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1478_run8.bind (run row17503Orientation.signs 3 0x328082a932a9))).map Grid.toRows)
private def box17503_8_gram1478_run16 : Option (Grid 11) := box17503_8_gram1478_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1478_run16_eq : (box17503_8_gram1478_run8.bind (run row17503Orientation.signs 3 0x328082a932a9)) = box17503_8_gram1478_run16 := by decide +kernel

private theorem box17503_8_gram1478_run : box17503_8_gram1477_left.bind (run row17503Orientation.signs 19 0x328082a932a993a892a8a298a28592a3a943a981938182a04310918484a140a1a381a0818031) = box17503_8_gram1478_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x328082a932a993a892a8a298a28592a3a943a981938182a04310918484a140a1a381a0818031 box17503_8_gram1478_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x328082a932a993a892a8a298a28592a3a943a9819381 box17503_8_gram1478_run8_eq (box17503_8_gram1478_run16_eq))

def box17503_8_gram1478 : Tree 11 := .close 19 0x328082a932a993a892a8a298a28592a3a943a981938182a04310918484a140a1a381a0818031
private theorem box17503_8_gram1478_checked : box17503_8_gram1478.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1477_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1478_run (by decide +kernel)

private def box17503_8_gram1479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1477_right.bind (run row17503Orientation.signs 8 0x8094905292a850a89285a943954384a140a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_8_gram1479_run0 : Option (Grid 11) := box17503_8_gram1479_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1479_run0_eq : (box17503_8_gram1477_right.bind (run row17503Orientation.signs 8 0x8094905292a850a89285a943954384a140a1a981a38193814381a0818031)) = box17503_8_gram1479_run0 := by decide +kernel

private def box17503_8_gram1479_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1479_run0.bind (run row17503Orientation.signs 7 0x8094905292a850a89285a9439543))).map Grid.toRows)
private def box17503_8_gram1479_run8 : Option (Grid 11) := box17503_8_gram1479_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1479_run8_eq : (box17503_8_gram1479_run0.bind (run row17503Orientation.signs 7 0x8094905292a850a89285a9439543)) = box17503_8_gram1479_run8 := by decide +kernel

private theorem box17503_8_gram1479_run : box17503_8_gram1477_right.bind (run row17503Orientation.signs 15 0x8094905292a850a89285a943954384a140a1a981a38193814381a0818031) = box17503_8_gram1479_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x8094905292a850a89285a943954384a140a1a981a38193814381a0818031 box17503_8_gram1479_run0_eq (box17503_8_gram1479_run8_eq)

def box17503_8_gram1479 : Tree 11 := .close 15 0x8094905292a850a89285a943954384a140a1a981a38193814381a0818031
private theorem box17503_8_gram1479_checked : box17503_8_gram1479.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1477_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1479_run (by decide +kernel)

def box17503_8_gram1477 : Tree 11 := .split 13 0xa28582a0a28582a054a150a1a25153a851a8918484a1a381a081 1 8 (136899671002453) box17503_8_gram1478 box17503_8_gram1479
private theorem box17503_8_gram1477_checked : box17503_8_gram1477.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1473_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1477_run box17503_8_gram1477_left_eq box17503_8_gram1477_right_eq box17503_8_gram1478_checked box17503_8_gram1479_checked

def box17503_8_gram1473 : Tree 11 := .split 3 0x51a454a1a081 8 10 (-33989491680532) box17503_8_gram1474 box17503_8_gram1477
private theorem box17503_8_gram1473_checked : box17503_8_gram1473.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1472_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1473_run box17503_8_gram1473_left_eq box17503_8_gram1473_right_eq box17503_8_gram1474_checked box17503_8_gram1477_checked

private def box17503_8_gram1480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1472_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_8_gram1480_run0 : Option (Grid 11) := box17503_8_gram1480_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1480_run0_eq : (box17503_8_gram1472_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_8_gram1480_run0 := by decide +kernel

private theorem box17503_8_gram1480_run : box17503_8_gram1472_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_8_gram1480_run0 :=
  box17503_8_gram1480_run0_eq

private def box17503_8_gram1480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1480_run0 0 0 8 10 (-33989491680532) false).map Grid.toRows)
private def box17503_8_gram1480_left : Option (Grid 11) := box17503_8_gram1480_leftRows.map Grid.ofRows
private theorem box17503_8_gram1480_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1480_run0 0 0 8 10 (-33989491680532) false = box17503_8_gram1480_left := by decide +kernel

private def box17503_8_gram1480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1480_run0 0 0 8 10 (-33989491680532) true).map Grid.toRows)
private def box17503_8_gram1480_right : Option (Grid 11) := box17503_8_gram1480_rightRows.map Grid.ofRows
private theorem box17503_8_gram1480_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1480_run0 0 0 8 10 (-33989491680532) true = box17503_8_gram1480_right := by decide +kernel

private def box17503_8_gram1481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1480_left.bind (run row17503Orientation.signs 8 0x50a191a451a454a1a98191a451a487a3a981a371a27151a891a4718387a1))).map Grid.toRows)
private def box17503_8_gram1481_run0 : Option (Grid 11) := box17503_8_gram1481_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1481_run0_eq : (box17503_8_gram1480_left.bind (run row17503Orientation.signs 8 0x50a191a451a454a1a98191a451a487a3a981a371a27151a891a4718387a1)) = box17503_8_gram1481_run0 := by decide +kernel

private def box17503_8_gram1481_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1481_run0.bind (run row17503Orientation.signs 7 0x50a191a451a454a1a98191a451a4))).map Grid.toRows)
private def box17503_8_gram1481_run8 : Option (Grid 11) := box17503_8_gram1481_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1481_run8_eq : (box17503_8_gram1481_run0.bind (run row17503Orientation.signs 7 0x50a191a451a454a1a98191a451a4)) = box17503_8_gram1481_run8 := by decide +kernel

private theorem box17503_8_gram1481_run : box17503_8_gram1480_left.bind (run row17503Orientation.signs 15 0x50a191a451a454a1a98191a451a487a3a981a371a27151a891a4718387a1) = box17503_8_gram1481_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x50a191a451a454a1a98191a451a487a3a981a371a27151a891a4718387a1 box17503_8_gram1481_run0_eq (box17503_8_gram1481_run8_eq)

private def box17503_8_gram1481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1481_run8 0 0 1 8 (136899671002453) false).map Grid.toRows)
private def box17503_8_gram1481_left : Option (Grid 11) := box17503_8_gram1481_leftRows.map Grid.ofRows
private theorem box17503_8_gram1481_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1481_run8 0 0 1 8 (136899671002453) false = box17503_8_gram1481_left := by decide +kernel

private def box17503_8_gram1481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1481_run8 0 0 1 8 (136899671002453) true).map Grid.toRows)
private def box17503_8_gram1481_right : Option (Grid 11) := box17503_8_gram1481_rightRows.map Grid.ofRows
private theorem box17503_8_gram1481_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1481_run8 0 0 1 8 (136899671002453) true = box17503_8_gram1481_right := by decide +kernel

private def box17503_8_gram1482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1481_left.bind (run row17503Orientation.signs 8 0x8094905292a8a285928595a3a94382a0a285a98193814381408182a053a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_8_gram1482_run0 : Option (Grid 11) := box17503_8_gram1482_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1482_run0_eq : (box17503_8_gram1481_left.bind (run row17503Orientation.signs 8 0x8094905292a8a285928595a3a94382a0a285a98193814381408182a053a850a8918484a1a381a0818031)) = box17503_8_gram1482_run0 := by decide +kernel

private def box17503_8_gram1482_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1482_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a285928595a3a94382a0a285a981938143814081))).map Grid.toRows)
private def box17503_8_gram1482_run8 : Option (Grid 11) := box17503_8_gram1482_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1482_run8_eq : (box17503_8_gram1482_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a285928595a3a94382a0a285a981938143814081)) = box17503_8_gram1482_run8 := by decide +kernel

private def box17503_8_gram1482_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1482_run8.bind (run row17503Orientation.signs 5 0x8094905292a8a2859285))).map Grid.toRows)
private def box17503_8_gram1482_run16 : Option (Grid 11) := box17503_8_gram1482_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1482_run16_eq : (box17503_8_gram1482_run8.bind (run row17503Orientation.signs 5 0x8094905292a8a2859285)) = box17503_8_gram1482_run16 := by decide +kernel

private theorem box17503_8_gram1482_run : box17503_8_gram1481_left.bind (run row17503Orientation.signs 21 0x8094905292a8a285928595a3a94382a0a285a98193814381408182a053a850a8918484a1a381a0818031) = box17503_8_gram1482_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x8094905292a8a285928595a3a94382a0a285a98193814381408182a053a850a8918484a1a381a0818031 box17503_8_gram1482_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x8094905292a8a285928595a3a94382a0a285a981938143814081 box17503_8_gram1482_run8_eq (box17503_8_gram1482_run16_eq))

def box17503_8_gram1482 : Tree 11 := .close 21 0x8094905292a8a285928595a3a94382a0a285a98193814381408182a053a850a8918484a1a381a0818031
private theorem box17503_8_gram1482_checked : box17503_8_gram1482.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1481_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1482_run (by decide +kernel)

private def box17503_8_gram1483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1481_right.bind (run row17503Orientation.signs 8 0x321032a993a8219882a5a285928591a4a293a94382a0321095a893a8a28595a3a9434381a37182a0215053a891a851a850a87183a08387a184a150a1a981a3819381a0818031))).map Grid.toRows)
private def box17503_8_gram1483_run0 : Option (Grid 11) := box17503_8_gram1483_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1483_run0_eq : (box17503_8_gram1481_right.bind (run row17503Orientation.signs 8 0x321032a993a8219882a5a285928591a4a293a94382a0321095a893a8a28595a3a9434381a37182a0215053a891a851a850a87183a08387a184a150a1a981a3819381a0818031)) = box17503_8_gram1483_run0 := by decide +kernel

private def box17503_8_gram1483_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1483_run0.bind (run row17503Orientation.signs 8 0x321032a993a8219882a5a285928591a4a293a94382a0321095a893a8a28595a3a9434381a37182a0215053a891a851a850a87183a083))).map Grid.toRows)
private def box17503_8_gram1483_run8 : Option (Grid 11) := box17503_8_gram1483_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1483_run8_eq : (box17503_8_gram1483_run0.bind (run row17503Orientation.signs 8 0x321032a993a8219882a5a285928591a4a293a94382a0321095a893a8a28595a3a9434381a37182a0215053a891a851a850a87183a083)) = box17503_8_gram1483_run8 := by decide +kernel

private def box17503_8_gram1483_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1483_run8.bind (run row17503Orientation.signs 8 0x321032a993a8219882a5a285928591a4a293a94382a0321095a893a8a28595a3a9434381a371))).map Grid.toRows)
private def box17503_8_gram1483_run16 : Option (Grid 11) := box17503_8_gram1483_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1483_run16_eq : (box17503_8_gram1483_run8.bind (run row17503Orientation.signs 8 0x321032a993a8219882a5a285928591a4a293a94382a0321095a893a8a28595a3a9434381a371)) = box17503_8_gram1483_run16 := by decide +kernel

private def box17503_8_gram1483_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1483_run16.bind (run row17503Orientation.signs 8 0x321032a993a8219882a5a285928591a4a293a94382a0))).map Grid.toRows)
private def box17503_8_gram1483_run24 : Option (Grid 11) := box17503_8_gram1483_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1483_run24_eq : (box17503_8_gram1483_run16.bind (run row17503Orientation.signs 8 0x321032a993a8219882a5a285928591a4a293a94382a0)) = box17503_8_gram1483_run24 := by decide +kernel

private def box17503_8_gram1483_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1483_run24.bind (run row17503Orientation.signs 3 0x321032a993a8))).map Grid.toRows)
private def box17503_8_gram1483_run32 : Option (Grid 11) := box17503_8_gram1483_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1483_run32_eq : (box17503_8_gram1483_run24.bind (run row17503Orientation.signs 3 0x321032a993a8)) = box17503_8_gram1483_run32 := by decide +kernel

private theorem box17503_8_gram1483_run : box17503_8_gram1481_right.bind (run row17503Orientation.signs 35 0x321032a993a8219882a5a285928591a4a293a94382a0321095a893a8a28595a3a9434381a37182a0215053a891a851a850a87183a08387a184a150a1a981a3819381a0818031) = box17503_8_gram1483_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x321032a993a8219882a5a285928591a4a293a94382a0321095a893a8a28595a3a9434381a37182a0215053a891a851a850a87183a08387a184a150a1a981a3819381a0818031 box17503_8_gram1483_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x321032a993a8219882a5a285928591a4a293a94382a0321095a893a8a28595a3a9434381a37182a0215053a891a851a850a87183a083 box17503_8_gram1483_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x321032a993a8219882a5a285928591a4a293a94382a0321095a893a8a28595a3a9434381a371 box17503_8_gram1483_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a993a8219882a5a285928591a4a293a94382a0 box17503_8_gram1483_run24_eq (box17503_8_gram1483_run32_eq))))

def box17503_8_gram1483 : Tree 11 := .close 35 0x321032a993a8219882a5a285928591a4a293a94382a0321095a893a8a28595a3a9434381a37182a0215053a891a851a850a87183a08387a184a150a1a981a3819381a0818031
private theorem box17503_8_gram1483_checked : box17503_8_gram1483.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1481_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1483_run (by decide +kernel)

def box17503_8_gram1481 : Tree 11 := .split 15 0x50a191a451a454a1a98191a451a487a3a981a371a27151a891a4718387a1 1 8 (136899671002453) box17503_8_gram1482 box17503_8_gram1483
private theorem box17503_8_gram1481_checked : box17503_8_gram1481.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1480_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1481_run box17503_8_gram1481_left_eq box17503_8_gram1481_right_eq box17503_8_gram1482_checked box17503_8_gram1483_checked

private def box17503_8_gram1484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1480_right.bind (run row17503Orientation.signs 8 0xa28551a454a182a0a28551a454a182a0a28582a0a28582a051a8a081))).map Grid.toRows)
private def box17503_8_gram1484_run0 : Option (Grid 11) := box17503_8_gram1484_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1484_run0_eq : (box17503_8_gram1480_right.bind (run row17503Orientation.signs 8 0xa28551a454a182a0a28551a454a182a0a28582a0a28582a051a8a081)) = box17503_8_gram1484_run0 := by decide +kernel

private def box17503_8_gram1484_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1484_run0.bind (run row17503Orientation.signs 6 0xa28551a454a182a0a28551a4))).map Grid.toRows)
private def box17503_8_gram1484_run8 : Option (Grid 11) := box17503_8_gram1484_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1484_run8_eq : (box17503_8_gram1484_run0.bind (run row17503Orientation.signs 6 0xa28551a454a182a0a28551a4)) = box17503_8_gram1484_run8 := by decide +kernel

private theorem box17503_8_gram1484_run : box17503_8_gram1480_right.bind (run row17503Orientation.signs 14 0xa28551a454a182a0a28551a454a182a0a28582a0a28582a051a8a081) = box17503_8_gram1484_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa28551a454a182a0a28551a454a182a0a28582a0a28582a051a8a081 box17503_8_gram1484_run0_eq (box17503_8_gram1484_run8_eq)

private def box17503_8_gram1484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1484_run8 0 0 1 8 (136899671002453) false).map Grid.toRows)
private def box17503_8_gram1484_left : Option (Grid 11) := box17503_8_gram1484_leftRows.map Grid.ofRows
private theorem box17503_8_gram1484_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1484_run8 0 0 1 8 (136899671002453) false = box17503_8_gram1484_left := by decide +kernel

private def box17503_8_gram1484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1484_run8 0 0 1 8 (136899671002453) true).map Grid.toRows)
private def box17503_8_gram1484_right : Option (Grid 11) := box17503_8_gram1484_rightRows.map Grid.ofRows
private theorem box17503_8_gram1484_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1484_run8 0 0 1 8 (136899671002453) true = box17503_8_gram1484_right := by decide +kernel

private def box17503_8_gram1485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1484_left.bind (run row17503Orientation.signs 8 0x328082a932a993a892a8a28592a3a943a9819381438182a0918484a1a381a0818031))).map Grid.toRows)
private def box17503_8_gram1485_run0 : Option (Grid 11) := box17503_8_gram1485_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1485_run0_eq : (box17503_8_gram1484_left.bind (run row17503Orientation.signs 8 0x328082a932a993a892a8a28592a3a943a9819381438182a0918484a1a381a0818031)) = box17503_8_gram1485_run0 := by decide +kernel

private def box17503_8_gram1485_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1485_run0.bind (run row17503Orientation.signs 8 0x328082a932a993a892a8a28592a3a943a981))).map Grid.toRows)
private def box17503_8_gram1485_run8 : Option (Grid 11) := box17503_8_gram1485_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1485_run8_eq : (box17503_8_gram1485_run0.bind (run row17503Orientation.signs 8 0x328082a932a993a892a8a28592a3a943a981)) = box17503_8_gram1485_run8 := by decide +kernel

private def box17503_8_gram1485_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1485_run8.bind (run row17503Orientation.signs 1 0x3280))).map Grid.toRows)
private def box17503_8_gram1485_run16 : Option (Grid 11) := box17503_8_gram1485_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1485_run16_eq : (box17503_8_gram1485_run8.bind (run row17503Orientation.signs 1 0x3280)) = box17503_8_gram1485_run16 := by decide +kernel

private theorem box17503_8_gram1485_run : box17503_8_gram1484_left.bind (run row17503Orientation.signs 17 0x328082a932a993a892a8a28592a3a943a9819381438182a0918484a1a381a0818031) = box17503_8_gram1485_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x328082a932a993a892a8a28592a3a943a9819381438182a0918484a1a381a0818031 box17503_8_gram1485_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x328082a932a993a892a8a28592a3a943a981 box17503_8_gram1485_run8_eq (box17503_8_gram1485_run16_eq))

def box17503_8_gram1485 : Tree 11 := .close 17 0x328082a932a993a892a8a28592a3a943a9819381438182a0918484a1a381a0818031
private theorem box17503_8_gram1485_checked : box17503_8_gram1485.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1484_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1485_run (by decide +kernel)

private def box17503_8_gram1486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1484_right.bind (run row17503Orientation.signs 8 0x80944093905293a892a890a8a285928595a3a943a981938143814081903182a053a850a8918484a1a3819381a08150818031))).map Grid.toRows)
private def box17503_8_gram1486_run0 : Option (Grid 11) := box17503_8_gram1486_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1486_run0_eq : (box17503_8_gram1484_right.bind (run row17503Orientation.signs 8 0x80944093905293a892a890a8a285928595a3a943a981938143814081903182a053a850a8918484a1a3819381a08150818031)) = box17503_8_gram1486_run0 := by decide +kernel

private def box17503_8_gram1486_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1486_run0.bind (run row17503Orientation.signs 8 0x80944093905293a892a890a8a285928595a3a943a981938143814081903182a053a8))).map Grid.toRows)
private def box17503_8_gram1486_run8 : Option (Grid 11) := box17503_8_gram1486_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1486_run8_eq : (box17503_8_gram1486_run0.bind (run row17503Orientation.signs 8 0x80944093905293a892a890a8a285928595a3a943a981938143814081903182a053a8)) = box17503_8_gram1486_run8 := by decide +kernel

private def box17503_8_gram1486_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1486_run8.bind (run row17503Orientation.signs 8 0x80944093905293a892a890a8a285928595a3))).map Grid.toRows)
private def box17503_8_gram1486_run16 : Option (Grid 11) := box17503_8_gram1486_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1486_run16_eq : (box17503_8_gram1486_run8.bind (run row17503Orientation.signs 8 0x80944093905293a892a890a8a285928595a3)) = box17503_8_gram1486_run16 := by decide +kernel

private def box17503_8_gram1486_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1486_run16.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_8_gram1486_run24 : Option (Grid 11) := box17503_8_gram1486_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1486_run24_eq : (box17503_8_gram1486_run16.bind (run row17503Orientation.signs 1 0x8094)) = box17503_8_gram1486_run24 := by decide +kernel

private theorem box17503_8_gram1486_run : box17503_8_gram1484_right.bind (run row17503Orientation.signs 25 0x80944093905293a892a890a8a285928595a3a943a981938143814081903182a053a850a8918484a1a3819381a08150818031) = box17503_8_gram1486_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x80944093905293a892a890a8a285928595a3a943a981938143814081903182a053a850a8918484a1a3819381a08150818031 box17503_8_gram1486_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x80944093905293a892a890a8a285928595a3a943a981938143814081903182a053a8 box17503_8_gram1486_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x80944093905293a892a890a8a285928595a3 box17503_8_gram1486_run16_eq (box17503_8_gram1486_run24_eq)))

def box17503_8_gram1486 : Tree 11 := .close 25 0x80944093905293a892a890a8a285928595a3a943a981938143814081903182a053a850a8918484a1a3819381a08150818031
private theorem box17503_8_gram1486_checked : box17503_8_gram1486.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1484_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1486_run (by decide +kernel)

def box17503_8_gram1484 : Tree 11 := .split 14 0xa28551a454a182a0a28551a454a182a0a28582a0a28582a051a8a081 1 8 (136899671002453) box17503_8_gram1485 box17503_8_gram1486
private theorem box17503_8_gram1484_checked : box17503_8_gram1484.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1480_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1484_run box17503_8_gram1484_left_eq box17503_8_gram1484_right_eq box17503_8_gram1485_checked box17503_8_gram1486_checked

def box17503_8_gram1480 : Tree 11 := .split 1 0xa041 8 10 (-33989491680532) box17503_8_gram1481 box17503_8_gram1484
private theorem box17503_8_gram1480_checked : box17503_8_gram1480.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1472_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1480_run box17503_8_gram1480_left_eq box17503_8_gram1480_right_eq box17503_8_gram1481_checked box17503_8_gram1484_checked

def box17503_8_gram1472 : Tree 11 := .split 4 0x51a484a0a0818031 1 10 (185463671228634) box17503_8_gram1473 box17503_8_gram1480
private theorem box17503_8_gram1472_checked : box17503_8_gram1472.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1466_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1472_run box17503_8_gram1472_left_eq box17503_8_gram1472_right_eq box17503_8_gram1473_checked box17503_8_gram1480_checked

def box17503_8_gram1466 : Tree 11 := .split 0 0x0 1 8 (124662301298082) box17503_8_gram1467 box17503_8_gram1472
private theorem box17503_8_gram1466_checked : box17503_8_gram1466.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1465_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1466_run box17503_8_gram1466_left_eq box17503_8_gram1466_right_eq box17503_8_gram1467_checked box17503_8_gram1472_checked

private def box17503_8_gram1487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1465_right.bind (run row17503Orientation.signs 2 0x53a840a1))).map Grid.toRows)
private def box17503_8_gram1487_run0 : Option (Grid 11) := box17503_8_gram1487_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1487_run0_eq : (box17503_8_gram1465_right.bind (run row17503Orientation.signs 2 0x53a840a1)) = box17503_8_gram1487_run0 := by decide +kernel

private theorem box17503_8_gram1487_run : box17503_8_gram1465_right.bind (run row17503Orientation.signs 2 0x53a840a1) = box17503_8_gram1487_run0 :=
  box17503_8_gram1487_run0_eq

private def box17503_8_gram1487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1487_run0 0 0 1 8 (124662301298082) false).map Grid.toRows)
private def box17503_8_gram1487_left : Option (Grid 11) := box17503_8_gram1487_leftRows.map Grid.ofRows
private theorem box17503_8_gram1487_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1487_run0 0 0 1 8 (124662301298082) false = box17503_8_gram1487_left := by decide +kernel

private def box17503_8_gram1487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1487_run0 0 0 1 8 (124662301298082) true).map Grid.toRows)
private def box17503_8_gram1487_right : Option (Grid 11) := box17503_8_gram1487_rightRows.map Grid.ofRows
private theorem box17503_8_gram1487_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1487_run0 0 0 1 8 (124662301298082) true = box17503_8_gram1487_right := by decide +kernel

private def box17503_8_gram1488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1487_left.bind (run row17503Orientation.signs 8 0x93a8a9434381a341403184a0431093a840314310a9434381a341403184a0431040314310938143819081a941403184a091844381408184a050a8a0818031))).map Grid.toRows)
private def box17503_8_gram1488_run0 : Option (Grid 11) := box17503_8_gram1488_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1488_run0_eq : (box17503_8_gram1487_left.bind (run row17503Orientation.signs 8 0x93a8a9434381a341403184a0431093a840314310a9434381a341403184a0431040314310938143819081a941403184a091844381408184a050a8a0818031)) = box17503_8_gram1488_run0 := by decide +kernel

private def box17503_8_gram1488_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1488_run0.bind (run row17503Orientation.signs 8 0x93a8a9434381a341403184a0431093a840314310a9434381a341403184a0431040314310938143819081a9414031))).map Grid.toRows)
private def box17503_8_gram1488_run8 : Option (Grid 11) := box17503_8_gram1488_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1488_run8_eq : (box17503_8_gram1488_run0.bind (run row17503Orientation.signs 8 0x93a8a9434381a341403184a0431093a840314310a9434381a341403184a0431040314310938143819081a9414031)) = box17503_8_gram1488_run8 := by decide +kernel

private def box17503_8_gram1488_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1488_run8.bind (run row17503Orientation.signs 8 0x93a8a9434381a341403184a0431093a840314310a9434381a341403184a0))).map Grid.toRows)
private def box17503_8_gram1488_run16 : Option (Grid 11) := box17503_8_gram1488_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1488_run16_eq : (box17503_8_gram1488_run8.bind (run row17503Orientation.signs 8 0x93a8a9434381a341403184a0431093a840314310a9434381a341403184a0)) = box17503_8_gram1488_run16 := by decide +kernel

private def box17503_8_gram1488_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1488_run16.bind (run row17503Orientation.signs 7 0x93a8a9434381a341403184a04310))).map Grid.toRows)
private def box17503_8_gram1488_run24 : Option (Grid 11) := box17503_8_gram1488_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1488_run24_eq : (box17503_8_gram1488_run16.bind (run row17503Orientation.signs 7 0x93a8a9434381a341403184a04310)) = box17503_8_gram1488_run24 := by decide +kernel

private theorem box17503_8_gram1488_run : box17503_8_gram1487_left.bind (run row17503Orientation.signs 31 0x93a8a9434381a341403184a0431093a840314310a9434381a341403184a0431040314310938143819081a941403184a091844381408184a050a8a0818031) = box17503_8_gram1488_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x93a8a9434381a341403184a0431093a840314310a9434381a341403184a0431040314310938143819081a941403184a091844381408184a050a8a0818031 box17503_8_gram1488_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x93a8a9434381a341403184a0431093a840314310a9434381a341403184a0431040314310938143819081a9414031 box17503_8_gram1488_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x93a8a9434381a341403184a0431093a840314310a9434381a341403184a0 box17503_8_gram1488_run16_eq (box17503_8_gram1488_run24_eq)))

private def box17503_8_gram1488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1488_run24 0 0 1 10 (185463671228634) false).map Grid.toRows)
private def box17503_8_gram1488_left : Option (Grid 11) := box17503_8_gram1488_leftRows.map Grid.ofRows
private theorem box17503_8_gram1488_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1488_run24 0 0 1 10 (185463671228634) false = box17503_8_gram1488_left := by decide +kernel

private def box17503_8_gram1488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1488_run24 0 0 1 10 (185463671228634) true).map Grid.toRows)
private def box17503_8_gram1488_right : Option (Grid 11) := box17503_8_gram1488_rightRows.map Grid.ofRows
private theorem box17503_8_gram1488_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1488_run24 0 0 1 10 (185463671228634) true = box17503_8_gram1488_right := by decide +kernel

private def box17503_8_gram1489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1488_left.bind (run row17503Orientation.signs 8 0x605465926092509290529231403154a032a095802130321090a850a49184a293a943438184a054a021a0a310431095a850a850a4a293a943a981a081a3418431403154a04310))).map Grid.toRows)
private def box17503_8_gram1489_run0 : Option (Grid 11) := box17503_8_gram1489_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1489_run0_eq : (box17503_8_gram1488_left.bind (run row17503Orientation.signs 8 0x605465926092509290529231403154a032a095802130321090a850a49184a293a943438184a054a021a0a310431095a850a850a4a293a943a981a081a3418431403154a04310)) = box17503_8_gram1489_run0 := by decide +kernel

private def box17503_8_gram1489_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1489_run0.bind (run row17503Orientation.signs 8 0x605465926092509290529231403154a032a095802130321090a850a49184a293a943438184a054a021a0a310431095a850a850a4a293))).map Grid.toRows)
private def box17503_8_gram1489_run8 : Option (Grid 11) := box17503_8_gram1489_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1489_run8_eq : (box17503_8_gram1489_run0.bind (run row17503Orientation.signs 8 0x605465926092509290529231403154a032a095802130321090a850a49184a293a943438184a054a021a0a310431095a850a850a4a293)) = box17503_8_gram1489_run8 := by decide +kernel

private def box17503_8_gram1489_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1489_run8.bind (run row17503Orientation.signs 8 0x605465926092509290529231403154a032a095802130321090a850a49184a293a943438184a0))).map Grid.toRows)
private def box17503_8_gram1489_run16 : Option (Grid 11) := box17503_8_gram1489_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1489_run16_eq : (box17503_8_gram1489_run8.bind (run row17503Orientation.signs 8 0x605465926092509290529231403154a032a095802130321090a850a49184a293a943438184a0)) = box17503_8_gram1489_run16 := by decide +kernel

private def box17503_8_gram1489_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1489_run16.bind (run row17503Orientation.signs 8 0x605465926092509290529231403154a032a095802130))).map Grid.toRows)
private def box17503_8_gram1489_run24 : Option (Grid 11) := box17503_8_gram1489_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1489_run24_eq : (box17503_8_gram1489_run16.bind (run row17503Orientation.signs 8 0x605465926092509290529231403154a032a095802130)) = box17503_8_gram1489_run24 := by decide +kernel

private def box17503_8_gram1489_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1489_run24.bind (run row17503Orientation.signs 3 0x605465926092))).map Grid.toRows)
private def box17503_8_gram1489_run32 : Option (Grid 11) := box17503_8_gram1489_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1489_run32_eq : (box17503_8_gram1489_run24.bind (run row17503Orientation.signs 3 0x605465926092)) = box17503_8_gram1489_run32 := by decide +kernel

private theorem box17503_8_gram1489_run : box17503_8_gram1488_left.bind (run row17503Orientation.signs 35 0x605465926092509290529231403154a032a095802130321090a850a49184a293a943438184a054a021a0a310431095a850a850a4a293a943a981a081a3418431403154a04310) = box17503_8_gram1489_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x605465926092509290529231403154a032a095802130321090a850a49184a293a943438184a054a021a0a310431095a850a850a4a293a943a981a081a3418431403154a04310 box17503_8_gram1489_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x605465926092509290529231403154a032a095802130321090a850a49184a293a943438184a054a021a0a310431095a850a850a4a293 box17503_8_gram1489_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x605465926092509290529231403154a032a095802130321090a850a49184a293a943438184a0 box17503_8_gram1489_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x605465926092509290529231403154a032a095802130 box17503_8_gram1489_run24_eq (box17503_8_gram1489_run32_eq))))

def box17503_8_gram1489 : Tree 11 := .close 35 0x605465926092509290529231403154a032a095802130321090a850a49184a293a943438184a054a021a0a310431095a850a850a4a293a943a981a081a3418431403154a04310
private theorem box17503_8_gram1489_checked : box17503_8_gram1489.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1488_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1489_run (by decide +kernel)

private def box17503_8_gram1490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1488_right.bind (run row17503Orientation.signs 8 0x9052923132a09580a25091a890a850a4a943a341a04154a04310))).map Grid.toRows)
private def box17503_8_gram1490_run0 : Option (Grid 11) := box17503_8_gram1490_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1490_run0_eq : (box17503_8_gram1488_right.bind (run row17503Orientation.signs 8 0x9052923132a09580a25091a890a850a4a943a341a04154a04310)) = box17503_8_gram1490_run0 := by decide +kernel

private def box17503_8_gram1490_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1490_run0.bind (run row17503Orientation.signs 5 0x9052923132a09580a250))).map Grid.toRows)
private def box17503_8_gram1490_run8 : Option (Grid 11) := box17503_8_gram1490_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1490_run8_eq : (box17503_8_gram1490_run0.bind (run row17503Orientation.signs 5 0x9052923132a09580a250)) = box17503_8_gram1490_run8 := by decide +kernel

private theorem box17503_8_gram1490_run : box17503_8_gram1488_right.bind (run row17503Orientation.signs 13 0x9052923132a09580a25091a890a850a4a943a341a04154a04310) = box17503_8_gram1490_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x9052923132a09580a25091a890a850a4a943a341a04154a04310 box17503_8_gram1490_run0_eq (box17503_8_gram1490_run8_eq)

def box17503_8_gram1490 : Tree 11 := .close 13 0x9052923132a09580a25091a890a850a4a943a341a04154a04310
private theorem box17503_8_gram1490_checked : box17503_8_gram1490.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1488_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1490_run (by decide +kernel)

def box17503_8_gram1488 : Tree 11 := .split 31 0x93a8a9434381a341403184a0431093a840314310a9434381a341403184a0431040314310938143819081a941403184a091844381408184a050a8a0818031 1 10 (185463671228634) box17503_8_gram1489 box17503_8_gram1490
private theorem box17503_8_gram1488_checked : box17503_8_gram1488.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1487_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1488_run box17503_8_gram1488_left_eq box17503_8_gram1488_right_eq box17503_8_gram1489_checked box17503_8_gram1490_checked

private def box17503_8_gram1491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1487_right.bind (run row17503Orientation.signs 4 0x90415183a0818031))).map Grid.toRows)
private def box17503_8_gram1491_run0 : Option (Grid 11) := box17503_8_gram1491_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1491_run0_eq : (box17503_8_gram1487_right.bind (run row17503Orientation.signs 4 0x90415183a0818031)) = box17503_8_gram1491_run0 := by decide +kernel

private theorem box17503_8_gram1491_run : box17503_8_gram1487_right.bind (run row17503Orientation.signs 4 0x90415183a0818031) = box17503_8_gram1491_run0 :=
  box17503_8_gram1491_run0_eq

private def box17503_8_gram1491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1491_run0 0 0 1 10 (185463671228634) false).map Grid.toRows)
private def box17503_8_gram1491_left : Option (Grid 11) := box17503_8_gram1491_leftRows.map Grid.ofRows
private theorem box17503_8_gram1491_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1491_run0 0 0 1 10 (185463671228634) false = box17503_8_gram1491_left := by decide +kernel

private def box17503_8_gram1491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1491_run0 0 0 1 10 (185463671228634) true).map Grid.toRows)
private def box17503_8_gram1491_right : Option (Grid 11) := box17503_8_gram1491_rightRows.map Grid.ofRows
private theorem box17503_8_gram1491_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1491_run0 0 0 1 10 (185463671228634) true = box17503_8_gram1491_right := by decide +kernel

private def box17503_8_gram1492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1491_left.bind (run row17503Orientation.signs 8 0x51a454a182a051a454a151a4918484a1a081))).map Grid.toRows)
private def box17503_8_gram1492_run0 : Option (Grid 11) := box17503_8_gram1492_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1492_run0_eq : (box17503_8_gram1491_left.bind (run row17503Orientation.signs 8 0x51a454a182a051a454a151a4918484a1a081)) = box17503_8_gram1492_run0 := by decide +kernel

private def box17503_8_gram1492_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1492_run0.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_8_gram1492_run8 : Option (Grid 11) := box17503_8_gram1492_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1492_run8_eq : (box17503_8_gram1492_run0.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_8_gram1492_run8 := by decide +kernel

private theorem box17503_8_gram1492_run : box17503_8_gram1491_left.bind (run row17503Orientation.signs 9 0x51a454a182a051a454a151a4918484a1a081) = box17503_8_gram1492_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x51a454a182a051a454a151a4918484a1a081 box17503_8_gram1492_run0_eq (box17503_8_gram1492_run8_eq)

private def box17503_8_gram1492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1492_run8 0 0 8 10 (-8743795089182) false).map Grid.toRows)
private def box17503_8_gram1492_left : Option (Grid 11) := box17503_8_gram1492_leftRows.map Grid.ofRows
private theorem box17503_8_gram1492_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1492_run8 0 0 8 10 (-8743795089182) false = box17503_8_gram1492_left := by decide +kernel

private def box17503_8_gram1492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1492_run8 0 0 8 10 (-8743795089182) true).map Grid.toRows)
private def box17503_8_gram1492_right : Option (Grid 11) := box17503_8_gram1492_rightRows.map Grid.ofRows
private theorem box17503_8_gram1492_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1492_run8 0 0 8 10 (-8743795089182) true = box17503_8_gram1492_right := by decide +kernel

private def box17503_8_gram1493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1492_left.bind (run row17503Orientation.signs 8 0xa28582a032a8a28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_8_gram1493_run0 : Option (Grid 11) := box17503_8_gram1493_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1493_run0_eq : (box17503_8_gram1492_left.bind (run row17503Orientation.signs 8 0xa28582a032a8a28582a0a28582a0a28582a0a285)) = box17503_8_gram1493_run0 := by decide +kernel

private def box17503_8_gram1493_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1493_run0.bind (run row17503Orientation.signs 2 0xa28582a0))).map Grid.toRows)
private def box17503_8_gram1493_run8 : Option (Grid 11) := box17503_8_gram1493_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1493_run8_eq : (box17503_8_gram1493_run0.bind (run row17503Orientation.signs 2 0xa28582a0)) = box17503_8_gram1493_run8 := by decide +kernel

private theorem box17503_8_gram1493_run : box17503_8_gram1492_left.bind (run row17503Orientation.signs 10 0xa28582a032a8a28582a0a28582a0a28582a0a285) = box17503_8_gram1493_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa28582a032a8a28582a0a28582a0a28582a0a285 box17503_8_gram1493_run0_eq (box17503_8_gram1493_run8_eq)

private def box17503_8_gram1493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1493_run8 0 0 1 8 (136899671002453) false).map Grid.toRows)
private def box17503_8_gram1493_left : Option (Grid 11) := box17503_8_gram1493_leftRows.map Grid.ofRows
private theorem box17503_8_gram1493_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1493_run8 0 0 1 8 (136899671002453) false = box17503_8_gram1493_left := by decide +kernel

private def box17503_8_gram1493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1493_run8 0 0 1 8 (136899671002453) true).map Grid.toRows)
private def box17503_8_gram1493_right : Option (Grid 11) := box17503_8_gram1493_rightRows.map Grid.ofRows
private theorem box17503_8_gram1493_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1493_run8 0 0 1 8 (136899671002453) true = box17503_8_gram1493_right := by decide +kernel

private def box17503_8_gram1494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1493_left.bind (run row17503Orientation.signs 8 0x9052958092a890a850a850a492a3a943a981a38193814381a08140818031))).map Grid.toRows)
private def box17503_8_gram1494_run0 : Option (Grid 11) := box17503_8_gram1494_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1494_run0_eq : (box17503_8_gram1493_left.bind (run row17503Orientation.signs 8 0x9052958092a890a850a850a492a3a943a981a38193814381a08140818031)) = box17503_8_gram1494_run0 := by decide +kernel

private def box17503_8_gram1494_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1494_run0.bind (run row17503Orientation.signs 7 0x9052958092a890a850a850a492a3))).map Grid.toRows)
private def box17503_8_gram1494_run8 : Option (Grid 11) := box17503_8_gram1494_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1494_run8_eq : (box17503_8_gram1494_run0.bind (run row17503Orientation.signs 7 0x9052958092a890a850a850a492a3)) = box17503_8_gram1494_run8 := by decide +kernel

private theorem box17503_8_gram1494_run : box17503_8_gram1493_left.bind (run row17503Orientation.signs 15 0x9052958092a890a850a850a492a3a943a981a38193814381a08140818031) = box17503_8_gram1494_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x9052958092a890a850a850a492a3a943a981a38193814381a08140818031 box17503_8_gram1494_run0_eq (box17503_8_gram1494_run8_eq)

def box17503_8_gram1494 : Tree 11 := .close 15 0x9052958092a890a850a850a492a3a943a981a38193814381a08140818031
private theorem box17503_8_gram1494_checked : box17503_8_gram1494.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1493_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1494_run (by decide +kernel)

private def box17503_8_gram1495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1493_right.bind (run row17503Orientation.signs 8 0x93213280213082a932a993a892a8918492a3a94384a1a981a38193814381))).map Grid.toRows)
private def box17503_8_gram1495_run0 : Option (Grid 11) := box17503_8_gram1495_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1495_run0_eq : (box17503_8_gram1493_right.bind (run row17503Orientation.signs 8 0x93213280213082a932a993a892a8918492a3a94384a1a981a38193814381)) = box17503_8_gram1495_run0 := by decide +kernel

private def box17503_8_gram1495_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1495_run0.bind (run row17503Orientation.signs 7 0x93213280213082a932a993a892a8))).map Grid.toRows)
private def box17503_8_gram1495_run8 : Option (Grid 11) := box17503_8_gram1495_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1495_run8_eq : (box17503_8_gram1495_run0.bind (run row17503Orientation.signs 7 0x93213280213082a932a993a892a8)) = box17503_8_gram1495_run8 := by decide +kernel

private theorem box17503_8_gram1495_run : box17503_8_gram1493_right.bind (run row17503Orientation.signs 15 0x93213280213082a932a993a892a8918492a3a94384a1a981a38193814381) = box17503_8_gram1495_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x93213280213082a932a993a892a8918492a3a94384a1a981a38193814381 box17503_8_gram1495_run0_eq (box17503_8_gram1495_run8_eq)

def box17503_8_gram1495 : Tree 11 := .close 15 0x93213280213082a932a993a892a8918492a3a94384a1a981a38193814381
private theorem box17503_8_gram1495_checked : box17503_8_gram1495.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1493_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1495_run (by decide +kernel)

def box17503_8_gram1493 : Tree 11 := .split 10 0xa28582a032a8a28582a0a28582a0a28582a0a285 1 8 (136899671002453) box17503_8_gram1494 box17503_8_gram1495
private theorem box17503_8_gram1493_checked : box17503_8_gram1493.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1492_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1493_run box17503_8_gram1493_left_eq box17503_8_gram1493_right_eq box17503_8_gram1494_checked box17503_8_gram1495_checked

private def box17503_8_gram1496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1492_right.bind (run row17503Orientation.signs 8 0x809490626032923121303210219332a093a8a943a251213093a832a03285a251a94182a053a851a4918454a193814381a25184a0a380431051a8a28540a1a081))).map Grid.toRows)
private def box17503_8_gram1496_run0 : Option (Grid 11) := box17503_8_gram1496_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1496_run0_eq : (box17503_8_gram1492_right.bind (run row17503Orientation.signs 8 0x809490626032923121303210219332a093a8a943a251213093a832a03285a251a94182a053a851a4918454a193814381a25184a0a380431051a8a28540a1a081)) = box17503_8_gram1496_run0 := by decide +kernel

private def box17503_8_gram1496_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1496_run0.bind (run row17503Orientation.signs 8 0x809490626032923121303210219332a093a8a943a251213093a832a03285a251a94182a053a851a4918454a193814381))).map Grid.toRows)
private def box17503_8_gram1496_run8 : Option (Grid 11) := box17503_8_gram1496_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1496_run8_eq : (box17503_8_gram1496_run0.bind (run row17503Orientation.signs 8 0x809490626032923121303210219332a093a8a943a251213093a832a03285a251a94182a053a851a4918454a193814381)) = box17503_8_gram1496_run8 := by decide +kernel

private def box17503_8_gram1496_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1496_run8.bind (run row17503Orientation.signs 8 0x809490626032923121303210219332a093a8a943a251213093a832a03285a251))).map Grid.toRows)
private def box17503_8_gram1496_run16 : Option (Grid 11) := box17503_8_gram1496_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1496_run16_eq : (box17503_8_gram1496_run8.bind (run row17503Orientation.signs 8 0x809490626032923121303210219332a093a8a943a251213093a832a03285a251)) = box17503_8_gram1496_run16 := by decide +kernel

private def box17503_8_gram1496_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1496_run16.bind (run row17503Orientation.signs 8 0x809490626032923121303210219332a0))).map Grid.toRows)
private def box17503_8_gram1496_run24 : Option (Grid 11) := box17503_8_gram1496_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1496_run24_eq : (box17503_8_gram1496_run16.bind (run row17503Orientation.signs 8 0x809490626032923121303210219332a0)) = box17503_8_gram1496_run24 := by decide +kernel

private theorem box17503_8_gram1496_run : box17503_8_gram1492_right.bind (run row17503Orientation.signs 32 0x809490626032923121303210219332a093a8a943a251213093a832a03285a251a94182a053a851a4918454a193814381a25184a0a380431051a8a28540a1a081) = box17503_8_gram1496_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x809490626032923121303210219332a093a8a943a251213093a832a03285a251a94182a053a851a4918454a193814381a25184a0a380431051a8a28540a1a081 box17503_8_gram1496_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x809490626032923121303210219332a093a8a943a251213093a832a03285a251a94182a053a851a4918454a193814381 box17503_8_gram1496_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x809490626032923121303210219332a093a8a943a251213093a832a03285a251 box17503_8_gram1496_run16_eq (box17503_8_gram1496_run24_eq)))

def box17503_8_gram1496 : Tree 11 := .close 32 0x809490626032923121303210219332a093a8a943a251213093a832a03285a251a94182a053a851a4918454a193814381a25184a0a380431051a8a28540a1a081
private theorem box17503_8_gram1496_checked : box17503_8_gram1496.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1492_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1496_run (by decide +kernel)

def box17503_8_gram1492 : Tree 11 := .split 9 0x51a454a182a051a454a151a4918484a1a081 8 10 (-8743795089182) box17503_8_gram1493 box17503_8_gram1496
private theorem box17503_8_gram1492_checked : box17503_8_gram1492.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1491_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1492_run box17503_8_gram1492_left_eq box17503_8_gram1492_right_eq box17503_8_gram1493_checked box17503_8_gram1496_checked

private def box17503_8_gram1497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1491_right.bind (run row17503Orientation.signs 7 0x51a454a151a4918484a154a1a041))).map Grid.toRows)
private def box17503_8_gram1497_run0 : Option (Grid 11) := box17503_8_gram1497_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1497_run0_eq : (box17503_8_gram1491_right.bind (run row17503Orientation.signs 7 0x51a454a151a4918484a154a1a041)) = box17503_8_gram1497_run0 := by decide +kernel

private theorem box17503_8_gram1497_run : box17503_8_gram1491_right.bind (run row17503Orientation.signs 7 0x51a454a151a4918484a154a1a041) = box17503_8_gram1497_run0 :=
  box17503_8_gram1497_run0_eq

private def box17503_8_gram1497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1497_run0 0 0 8 10 (-8743795089182) false).map Grid.toRows)
private def box17503_8_gram1497_left : Option (Grid 11) := box17503_8_gram1497_leftRows.map Grid.ofRows
private theorem box17503_8_gram1497_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1497_run0 0 0 8 10 (-8743795089182) false = box17503_8_gram1497_left := by decide +kernel

private def box17503_8_gram1497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1497_run0 0 0 8 10 (-8743795089182) true).map Grid.toRows)
private def box17503_8_gram1497_right : Option (Grid 11) := box17503_8_gram1497_rightRows.map Grid.ofRows
private theorem box17503_8_gram1497_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1497_run0 0 0 8 10 (-8743795089182) true = box17503_8_gram1497_right := by decide +kernel

private def box17503_8_gram1498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1497_left.bind (run row17503Orientation.signs 8 0x51a454a182a0a28582a0a28551a454a182a051a8a28582a0))).map Grid.toRows)
private def box17503_8_gram1498_run0 : Option (Grid 11) := box17503_8_gram1498_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1498_run0_eq : (box17503_8_gram1497_left.bind (run row17503Orientation.signs 8 0x51a454a182a0a28582a0a28551a454a182a051a8a28582a0)) = box17503_8_gram1498_run0 := by decide +kernel

private def box17503_8_gram1498_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1498_run0.bind (run row17503Orientation.signs 4 0x51a454a182a0a285))).map Grid.toRows)
private def box17503_8_gram1498_run8 : Option (Grid 11) := box17503_8_gram1498_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1498_run8_eq : (box17503_8_gram1498_run0.bind (run row17503Orientation.signs 4 0x51a454a182a0a285)) = box17503_8_gram1498_run8 := by decide +kernel

private theorem box17503_8_gram1498_run : box17503_8_gram1497_left.bind (run row17503Orientation.signs 12 0x51a454a182a0a28582a0a28551a454a182a051a8a28582a0) = box17503_8_gram1498_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x51a454a182a0a28582a0a28551a454a182a051a8a28582a0 box17503_8_gram1498_run0_eq (box17503_8_gram1498_run8_eq)

private def box17503_8_gram1498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1498_run8 0 0 1 8 (136899671002453) false).map Grid.toRows)
private def box17503_8_gram1498_left : Option (Grid 11) := box17503_8_gram1498_leftRows.map Grid.ofRows
private theorem box17503_8_gram1498_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1498_run8 0 0 1 8 (136899671002453) false = box17503_8_gram1498_left := by decide +kernel

private def box17503_8_gram1498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1498_run8 0 0 1 8 (136899671002453) true).map Grid.toRows)
private def box17503_8_gram1498_right : Option (Grid 11) := box17503_8_gram1498_rightRows.map Grid.ofRows
private theorem box17503_8_gram1498_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1498_run8 0 0 1 8 (136899671002453) true = box17503_8_gram1498_right := by decide +kernel

private def box17503_8_gram1499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1498_left.bind (run row17503Orientation.signs 8 0x9052958092a890a850a850a492a3a943a981a38193814381a08140818031))).map Grid.toRows)
private def box17503_8_gram1499_run0 : Option (Grid 11) := box17503_8_gram1499_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1499_run0_eq : (box17503_8_gram1498_left.bind (run row17503Orientation.signs 8 0x9052958092a890a850a850a492a3a943a981a38193814381a08140818031)) = box17503_8_gram1499_run0 := by decide +kernel

private def box17503_8_gram1499_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1499_run0.bind (run row17503Orientation.signs 7 0x9052958092a890a850a850a492a3))).map Grid.toRows)
private def box17503_8_gram1499_run8 : Option (Grid 11) := box17503_8_gram1499_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1499_run8_eq : (box17503_8_gram1499_run0.bind (run row17503Orientation.signs 7 0x9052958092a890a850a850a492a3)) = box17503_8_gram1499_run8 := by decide +kernel

private theorem box17503_8_gram1499_run : box17503_8_gram1498_left.bind (run row17503Orientation.signs 15 0x9052958092a890a850a850a492a3a943a981a38193814381a08140818031) = box17503_8_gram1499_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x9052958092a890a850a850a492a3a943a981a38193814381a08140818031 box17503_8_gram1499_run0_eq (box17503_8_gram1499_run8_eq)

def box17503_8_gram1499 : Tree 11 := .close 15 0x9052958092a890a850a850a492a3a943a981a38193814381a08140818031
private theorem box17503_8_gram1499_checked : box17503_8_gram1499.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1498_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1499_run (by decide +kernel)

private def box17503_8_gram1500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1498_right.bind (run row17503Orientation.signs 8 0x9052958092a890a850a892a3a943a981a38193814381a08150818031))).map Grid.toRows)
private def box17503_8_gram1500_run0 : Option (Grid 11) := box17503_8_gram1500_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1500_run0_eq : (box17503_8_gram1498_right.bind (run row17503Orientation.signs 8 0x9052958092a890a850a892a3a943a981a38193814381a08150818031)) = box17503_8_gram1500_run0 := by decide +kernel

private def box17503_8_gram1500_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1500_run0.bind (run row17503Orientation.signs 6 0x9052958092a890a850a892a3))).map Grid.toRows)
private def box17503_8_gram1500_run8 : Option (Grid 11) := box17503_8_gram1500_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1500_run8_eq : (box17503_8_gram1500_run0.bind (run row17503Orientation.signs 6 0x9052958092a890a850a892a3)) = box17503_8_gram1500_run8 := by decide +kernel

private theorem box17503_8_gram1500_run : box17503_8_gram1498_right.bind (run row17503Orientation.signs 14 0x9052958092a890a850a892a3a943a981a38193814381a08150818031) = box17503_8_gram1500_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x9052958092a890a850a892a3a943a981a38193814381a08150818031 box17503_8_gram1500_run0_eq (box17503_8_gram1500_run8_eq)

def box17503_8_gram1500 : Tree 11 := .close 14 0x9052958092a890a850a892a3a943a981a38193814381a08150818031
private theorem box17503_8_gram1500_checked : box17503_8_gram1500.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1498_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1500_run (by decide +kernel)

def box17503_8_gram1498 : Tree 11 := .split 12 0x51a454a182a0a28582a0a28551a454a182a051a8a28582a0 1 8 (136899671002453) box17503_8_gram1499 box17503_8_gram1500
private theorem box17503_8_gram1498_checked : box17503_8_gram1498.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1497_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1498_run box17503_8_gram1498_left_eq box17503_8_gram1498_right_eq box17503_8_gram1499_checked box17503_8_gram1500_checked

private def box17503_8_gram1501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1497_right.bind (run row17503Orientation.signs 8 0x3120215442939243321042a592a3a293219342513240213042a5a29332a0a293a251425132a02130a293a25132a0213093a8328551a4a94354a1a25182a0213093a8328551a4a94354a1a25182a093a853a851a454a193814381a251a941a380431051a8a285918484a140a1a081))).map Grid.toRows)
private def box17503_8_gram1501_run0 : Option (Grid 11) := box17503_8_gram1501_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1501_run0_eq : (box17503_8_gram1497_right.bind (run row17503Orientation.signs 8 0x3120215442939243321042a592a3a293219342513240213042a5a29332a0a293a251425132a02130a293a25132a0213093a8328551a4a94354a1a25182a0213093a8328551a4a94354a1a25182a093a853a851a454a193814381a251a941a380431051a8a285918484a140a1a081)) = box17503_8_gram1501_run0 := by decide +kernel

private def box17503_8_gram1501_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1501_run0.bind (run row17503Orientation.signs 8 0x3120215442939243321042a592a3a293219342513240213042a5a29332a0a293a251425132a02130a293a25132a0213093a8328551a4a94354a1a25182a0213093a8328551a4a94354a1a25182a093a853a851a454a193814381a251a941))).map Grid.toRows)
private def box17503_8_gram1501_run8 : Option (Grid 11) := box17503_8_gram1501_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1501_run8_eq : (box17503_8_gram1501_run0.bind (run row17503Orientation.signs 8 0x3120215442939243321042a592a3a293219342513240213042a5a29332a0a293a251425132a02130a293a25132a0213093a8328551a4a94354a1a25182a0213093a8328551a4a94354a1a25182a093a853a851a454a193814381a251a941)) = box17503_8_gram1501_run8 := by decide +kernel

private def box17503_8_gram1501_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1501_run8.bind (run row17503Orientation.signs 8 0x3120215442939243321042a592a3a293219342513240213042a5a29332a0a293a251425132a02130a293a25132a0213093a8328551a4a94354a1a25182a0213093a8328551a4a94354a1a25182a0))).map Grid.toRows)
private def box17503_8_gram1501_run16 : Option (Grid 11) := box17503_8_gram1501_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1501_run16_eq : (box17503_8_gram1501_run8.bind (run row17503Orientation.signs 8 0x3120215442939243321042a592a3a293219342513240213042a5a29332a0a293a251425132a02130a293a25132a0213093a8328551a4a94354a1a25182a0213093a8328551a4a94354a1a25182a0)) = box17503_8_gram1501_run16 := by decide +kernel

private def box17503_8_gram1501_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1501_run16.bind (run row17503Orientation.signs 8 0x3120215442939243321042a592a3a293219342513240213042a5a29332a0a293a251425132a02130a293a25132a0213093a8328551a4a94354a1a25182a0))).map Grid.toRows)
private def box17503_8_gram1501_run24 : Option (Grid 11) := box17503_8_gram1501_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1501_run24_eq : (box17503_8_gram1501_run16.bind (run row17503Orientation.signs 8 0x3120215442939243321042a592a3a293219342513240213042a5a29332a0a293a251425132a02130a293a25132a0213093a8328551a4a94354a1a25182a0)) = box17503_8_gram1501_run24 := by decide +kernel

private def box17503_8_gram1501_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1501_run24.bind (run row17503Orientation.signs 8 0x3120215442939243321042a592a3a293219342513240213042a5a29332a0a293a251425132a02130a293a25132a0))).map Grid.toRows)
private def box17503_8_gram1501_run32 : Option (Grid 11) := box17503_8_gram1501_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1501_run32_eq : (box17503_8_gram1501_run24.bind (run row17503Orientation.signs 8 0x3120215442939243321042a592a3a293219342513240213042a5a29332a0a293a251425132a02130a293a25132a0)) = box17503_8_gram1501_run32 := by decide +kernel

private def box17503_8_gram1501_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1501_run32.bind (run row17503Orientation.signs 8 0x3120215442939243321042a592a3a293219342513240213042a5a29332a0))).map Grid.toRows)
private def box17503_8_gram1501_run40 : Option (Grid 11) := box17503_8_gram1501_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1501_run40_eq : (box17503_8_gram1501_run32.bind (run row17503Orientation.signs 8 0x3120215442939243321042a592a3a293219342513240213042a5a29332a0)) = box17503_8_gram1501_run40 := by decide +kernel

private def box17503_8_gram1501_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1501_run40.bind (run row17503Orientation.signs 7 0x3120215442939243321042a592a3))).map Grid.toRows)
private def box17503_8_gram1501_run48 : Option (Grid 11) := box17503_8_gram1501_run48Rows.map Grid.ofRows
private theorem box17503_8_gram1501_run48_eq : (box17503_8_gram1501_run40.bind (run row17503Orientation.signs 7 0x3120215442939243321042a592a3)) = box17503_8_gram1501_run48 := by decide +kernel

private theorem box17503_8_gram1501_run : box17503_8_gram1497_right.bind (run row17503Orientation.signs 55 0x3120215442939243321042a592a3a293219342513240213042a5a29332a0a293a251425132a02130a293a25132a0213093a8328551a4a94354a1a25182a0213093a8328551a4a94354a1a25182a093a853a851a454a193814381a251a941a380431051a8a285918484a140a1a081) = box17503_8_gram1501_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x3120215442939243321042a592a3a293219342513240213042a5a29332a0a293a251425132a02130a293a25132a0213093a8328551a4a94354a1a25182a0213093a8328551a4a94354a1a25182a093a853a851a454a193814381a251a941a380431051a8a285918484a140a1a081 box17503_8_gram1501_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x3120215442939243321042a592a3a293219342513240213042a5a29332a0a293a251425132a02130a293a25132a0213093a8328551a4a94354a1a25182a0213093a8328551a4a94354a1a25182a093a853a851a454a193814381a251a941 box17503_8_gram1501_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x3120215442939243321042a592a3a293219342513240213042a5a29332a0a293a251425132a02130a293a25132a0213093a8328551a4a94354a1a25182a0213093a8328551a4a94354a1a25182a0 box17503_8_gram1501_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x3120215442939243321042a592a3a293219342513240213042a5a29332a0a293a251425132a02130a293a25132a0213093a8328551a4a94354a1a25182a0 box17503_8_gram1501_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x3120215442939243321042a592a3a293219342513240213042a5a29332a0a293a251425132a02130a293a25132a0 box17503_8_gram1501_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x3120215442939243321042a592a3a293219342513240213042a5a29332a0 box17503_8_gram1501_run40_eq (box17503_8_gram1501_run48_eq))))))

def box17503_8_gram1501 : Tree 11 := .close 55 0x3120215442939243321042a592a3a293219342513240213042a5a29332a0a293a251425132a02130a293a25132a0213093a8328551a4a94354a1a25182a0213093a8328551a4a94354a1a25182a093a853a851a454a193814381a251a941a380431051a8a285918484a140a1a081
private theorem box17503_8_gram1501_checked : box17503_8_gram1501.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1497_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1501_run (by decide +kernel)

def box17503_8_gram1497 : Tree 11 := .split 7 0x51a454a151a4918484a154a1a041 8 10 (-8743795089182) box17503_8_gram1498 box17503_8_gram1501
private theorem box17503_8_gram1497_checked : box17503_8_gram1497.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1491_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1497_run box17503_8_gram1497_left_eq box17503_8_gram1497_right_eq box17503_8_gram1498_checked box17503_8_gram1501_checked

def box17503_8_gram1491 : Tree 11 := .split 4 0x90415183a0818031 1 10 (185463671228634) box17503_8_gram1492 box17503_8_gram1497
private theorem box17503_8_gram1491_checked : box17503_8_gram1491.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1487_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1491_run box17503_8_gram1491_left_eq box17503_8_gram1491_right_eq box17503_8_gram1492_checked box17503_8_gram1497_checked

def box17503_8_gram1487 : Tree 11 := .split 2 0x53a840a1 1 8 (124662301298082) box17503_8_gram1488 box17503_8_gram1491
private theorem box17503_8_gram1487_checked : box17503_8_gram1487.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1465_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1487_run box17503_8_gram1487_left_eq box17503_8_gram1487_right_eq box17503_8_gram1488_checked box17503_8_gram1491_checked

def box17503_8_gram1465 : Tree 11 := .split 1 0xa041 8 10 (-21366643384857) box17503_8_gram1466 box17503_8_gram1487
theorem box17503_8_gram1465_checked : box17503_8_gram1465.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1441_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1465_run box17503_8_gram1465_left_eq box17503_8_gram1465_right_eq box17503_8_gram1466_checked box17503_8_gram1487_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
