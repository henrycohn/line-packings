module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

/-! # Gram checks for row 17503 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_9_gram1465_run : box17503_9_gram1437_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram1437_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram1437_right

private def box17503_9_gram1465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1437_right 0 0 1 8 (125347651575098) false).map Grid.toRows)
private def box17503_9_gram1465_left : Option (Grid 11) := box17503_9_gram1465_leftRows.map Grid.ofRows
private theorem box17503_9_gram1465_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1437_right 0 0 1 8 (125347651575098) false = box17503_9_gram1465_left := by decide +kernel

private def box17503_9_gram1465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1437_right 0 0 1 8 (125347651575098) true).map Grid.toRows)
private def box17503_9_gram1465_right : Option (Grid 11) := box17503_9_gram1465_rightRows.map Grid.ofRows
private theorem box17503_9_gram1465_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1437_right 0 0 1 8 (125347651575098) true = box17503_9_gram1465_right := by decide +kernel

private def box17503_9_gram1466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1465_left.bind (run row17503Orientation.signs 8 0x904184a051a49184408184a0408184a0a08140818031))).map Grid.toRows)
private def box17503_9_gram1466_run0 : Option (Grid 11) := box17503_9_gram1466_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1466_run0_eq : (box17503_9_gram1465_left.bind (run row17503Orientation.signs 8 0x904184a051a49184408184a0408184a0a08140818031)) = box17503_9_gram1466_run0 := by decide +kernel

private def box17503_9_gram1466_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1466_run0.bind (run row17503Orientation.signs 3 0x904184a051a4))).map Grid.toRows)
private def box17503_9_gram1466_run8 : Option (Grid 11) := box17503_9_gram1466_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1466_run8_eq : (box17503_9_gram1466_run0.bind (run row17503Orientation.signs 3 0x904184a051a4)) = box17503_9_gram1466_run8 := by decide +kernel

private theorem box17503_9_gram1466_run : box17503_9_gram1465_left.bind (run row17503Orientation.signs 11 0x904184a051a49184408184a0408184a0a08140818031) = box17503_9_gram1466_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x904184a051a49184408184a0408184a0a08140818031 box17503_9_gram1466_run0_eq (box17503_9_gram1466_run8_eq)

private def box17503_9_gram1466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1466_run8 0 0 1 10 (160793880264098) false).map Grid.toRows)
private def box17503_9_gram1466_left : Option (Grid 11) := box17503_9_gram1466_leftRows.map Grid.ofRows
private theorem box17503_9_gram1466_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1466_run8 0 0 1 10 (160793880264098) false = box17503_9_gram1466_left := by decide +kernel

private def box17503_9_gram1466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1466_run8 0 0 1 10 (160793880264098) true).map Grid.toRows)
private def box17503_9_gram1466_right : Option (Grid 11) := box17503_9_gram1466_rightRows.map Grid.ofRows
private theorem box17503_9_gram1466_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1466_run8 0 0 1 10 (160793880264098) true = box17503_9_gram1466_right := by decide +kernel

private def box17503_9_gram1467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1466_left.bind (run row17503Orientation.signs 8 0xa94292a1a291a94142a021a09180a9204298a285905292a182a021a0a28582a0a285a981908182a0958091849084a25184a051a850a840a1a081))).map Grid.toRows)
private def box17503_9_gram1467_run0 : Option (Grid 11) := box17503_9_gram1467_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1467_run0_eq : (box17503_9_gram1466_left.bind (run row17503Orientation.signs 8 0xa94292a1a291a94142a021a09180a9204298a285905292a182a021a0a28582a0a285a981908182a0958091849084a25184a051a850a840a1a081)) = box17503_9_gram1467_run0 := by decide +kernel

private def box17503_9_gram1467_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1467_run0.bind (run row17503Orientation.signs 8 0xa94292a1a291a94142a021a09180a9204298a285905292a182a021a0a28582a0a285a981908182a09580))).map Grid.toRows)
private def box17503_9_gram1467_run8 : Option (Grid 11) := box17503_9_gram1467_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1467_run8_eq : (box17503_9_gram1467_run0.bind (run row17503Orientation.signs 8 0xa94292a1a291a94142a021a09180a9204298a285905292a182a021a0a28582a0a285a981908182a09580)) = box17503_9_gram1467_run8 := by decide +kernel

private def box17503_9_gram1467_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1467_run8.bind (run row17503Orientation.signs 8 0xa94292a1a291a94142a021a09180a9204298a285905292a182a0))).map Grid.toRows)
private def box17503_9_gram1467_run16 : Option (Grid 11) := box17503_9_gram1467_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1467_run16_eq : (box17503_9_gram1467_run8.bind (run row17503Orientation.signs 8 0xa94292a1a291a94142a021a09180a9204298a285905292a182a0)) = box17503_9_gram1467_run16 := by decide +kernel

private def box17503_9_gram1467_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1467_run16.bind (run row17503Orientation.signs 5 0xa94292a1a291a94142a0))).map Grid.toRows)
private def box17503_9_gram1467_run24 : Option (Grid 11) := box17503_9_gram1467_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1467_run24_eq : (box17503_9_gram1467_run16.bind (run row17503Orientation.signs 5 0xa94292a1a291a94142a0)) = box17503_9_gram1467_run24 := by decide +kernel

private theorem box17503_9_gram1467_run : box17503_9_gram1466_left.bind (run row17503Orientation.signs 29 0xa94292a1a291a94142a021a09180a9204298a285905292a182a021a0a28582a0a285a981908182a0958091849084a25184a051a850a840a1a081) = box17503_9_gram1467_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa94292a1a291a94142a021a09180a9204298a285905292a182a021a0a28582a0a285a981908182a0958091849084a25184a051a850a840a1a081 box17503_9_gram1467_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa94292a1a291a94142a021a09180a9204298a285905292a182a021a0a28582a0a285a981908182a09580 box17503_9_gram1467_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa94292a1a291a94142a021a09180a9204298a285905292a182a0 box17503_9_gram1467_run16_eq (box17503_9_gram1467_run24_eq)))

def box17503_9_gram1467 : Tree 11 := .close 29 0xa94292a1a291a94142a021a09180a9204298a285905292a182a021a0a28582a0a285a981908182a0958091849084a25184a051a850a840a1a081
private theorem box17503_9_gram1467_checked : box17503_9_gram1467.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1466_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1467_run (by decide +kernel)

private def box17503_9_gram1468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1466_right.bind (run row17503Orientation.signs 8 0x928582a042a0a28582a09580a28582a04381a251431051a850a851a4908454a140a1a041))).map Grid.toRows)
private def box17503_9_gram1468_run0 : Option (Grid 11) := box17503_9_gram1468_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1468_run0_eq : (box17503_9_gram1466_right.bind (run row17503Orientation.signs 8 0x928582a042a0a28582a09580a28582a04381a251431051a850a851a4908454a140a1a041)) = box17503_9_gram1468_run0 := by decide +kernel

private def box17503_9_gram1468_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1468_run0.bind (run row17503Orientation.signs 8 0x928582a042a0a28582a09580a28582a04381a251))).map Grid.toRows)
private def box17503_9_gram1468_run8 : Option (Grid 11) := box17503_9_gram1468_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1468_run8_eq : (box17503_9_gram1468_run0.bind (run row17503Orientation.signs 8 0x928582a042a0a28582a09580a28582a04381a251)) = box17503_9_gram1468_run8 := by decide +kernel

private def box17503_9_gram1468_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1468_run8.bind (run row17503Orientation.signs 2 0x928582a0))).map Grid.toRows)
private def box17503_9_gram1468_run16 : Option (Grid 11) := box17503_9_gram1468_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1468_run16_eq : (box17503_9_gram1468_run8.bind (run row17503Orientation.signs 2 0x928582a0)) = box17503_9_gram1468_run16 := by decide +kernel

private theorem box17503_9_gram1468_run : box17503_9_gram1466_right.bind (run row17503Orientation.signs 18 0x928582a042a0a28582a09580a28582a04381a251431051a850a851a4908454a140a1a041) = box17503_9_gram1468_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x928582a042a0a28582a09580a28582a04381a251431051a850a851a4908454a140a1a041 box17503_9_gram1468_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x928582a042a0a28582a09580a28582a04381a251 box17503_9_gram1468_run8_eq (box17503_9_gram1468_run16_eq))

private def box17503_9_gram1468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1468_run16 0 0 8 10 (-60200535394216) false).map Grid.toRows)
private def box17503_9_gram1468_left : Option (Grid 11) := box17503_9_gram1468_leftRows.map Grid.ofRows
private theorem box17503_9_gram1468_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1468_run16 0 0 8 10 (-60200535394216) false = box17503_9_gram1468_left := by decide +kernel

private def box17503_9_gram1468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1468_run16 0 0 8 10 (-60200535394216) true).map Grid.toRows)
private def box17503_9_gram1468_right : Option (Grid 11) := box17503_9_gram1468_rightRows.map Grid.ofRows
private theorem box17503_9_gram1468_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1468_run16 0 0 8 10 (-60200535394216) true = box17503_9_gram1468_right := by decide +kernel

private def box17503_9_gram1469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1468_left.bind (run row17503Orientation.signs 8 0xa940a920a28590a482949052a92092859543905254a192a142a1a9819381908121a053a851a850a84298a2859184a38184a0))).map Grid.toRows)
private def box17503_9_gram1469_run0 : Option (Grid 11) := box17503_9_gram1469_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1469_run0_eq : (box17503_9_gram1468_left.bind (run row17503Orientation.signs 8 0xa940a920a28590a482949052a92092859543905254a192a142a1a9819381908121a053a851a850a84298a2859184a38184a0)) = box17503_9_gram1469_run0 := by decide +kernel

private def box17503_9_gram1469_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1469_run0.bind (run row17503Orientation.signs 8 0xa940a920a28590a482949052a92092859543905254a192a142a1a9819381908121a0))).map Grid.toRows)
private def box17503_9_gram1469_run8 : Option (Grid 11) := box17503_9_gram1469_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1469_run8_eq : (box17503_9_gram1469_run0.bind (run row17503Orientation.signs 8 0xa940a920a28590a482949052a92092859543905254a192a142a1a9819381908121a0)) = box17503_9_gram1469_run8 := by decide +kernel

private def box17503_9_gram1469_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1469_run8.bind (run row17503Orientation.signs 8 0xa940a920a28590a482949052a92092859543))).map Grid.toRows)
private def box17503_9_gram1469_run16 : Option (Grid 11) := box17503_9_gram1469_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1469_run16_eq : (box17503_9_gram1469_run8.bind (run row17503Orientation.signs 8 0xa940a920a28590a482949052a92092859543)) = box17503_9_gram1469_run16 := by decide +kernel

private def box17503_9_gram1469_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1469_run16.bind (run row17503Orientation.signs 1 0xa940))).map Grid.toRows)
private def box17503_9_gram1469_run24 : Option (Grid 11) := box17503_9_gram1469_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1469_run24_eq : (box17503_9_gram1469_run16.bind (run row17503Orientation.signs 1 0xa940)) = box17503_9_gram1469_run24 := by decide +kernel

private theorem box17503_9_gram1469_run : box17503_9_gram1468_left.bind (run row17503Orientation.signs 25 0xa940a920a28590a482949052a92092859543905254a192a142a1a9819381908121a053a851a850a84298a2859184a38184a0) = box17503_9_gram1469_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa940a920a28590a482949052a92092859543905254a192a142a1a9819381908121a053a851a850a84298a2859184a38184a0 box17503_9_gram1469_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa940a920a28590a482949052a92092859543905254a192a142a1a9819381908121a0 box17503_9_gram1469_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa940a920a28590a482949052a92092859543 box17503_9_gram1469_run16_eq (box17503_9_gram1469_run24_eq)))

def box17503_9_gram1469 : Tree 11 := .close 25 0xa940a920a28590a482949052a92092859543905254a192a142a1a9819381908121a053a851a850a84298a2859184a38184a0
private theorem box17503_9_gram1469_checked : box17503_9_gram1469.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1468_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1469_run (by decide +kernel)

private def box17503_9_gram1470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1468_right.bind (run row17503Orientation.signs 8 0xa14221a04298a285829492439381438184a042a03240431032a84298a285918440a1a08184a082a0))).map Grid.toRows)
private def box17503_9_gram1470_run0 : Option (Grid 11) := box17503_9_gram1470_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1470_run0_eq : (box17503_9_gram1468_right.bind (run row17503Orientation.signs 8 0xa14221a04298a285829492439381438184a042a03240431032a84298a285918440a1a08184a082a0)) = box17503_9_gram1470_run0 := by decide +kernel

private def box17503_9_gram1470_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1470_run0.bind (run row17503Orientation.signs 8 0xa14221a04298a285829492439381438184a042a032404310))).map Grid.toRows)
private def box17503_9_gram1470_run8 : Option (Grid 11) := box17503_9_gram1470_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1470_run8_eq : (box17503_9_gram1470_run0.bind (run row17503Orientation.signs 8 0xa14221a04298a285829492439381438184a042a032404310)) = box17503_9_gram1470_run8 := by decide +kernel

private def box17503_9_gram1470_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1470_run8.bind (run row17503Orientation.signs 4 0xa14221a04298a285))).map Grid.toRows)
private def box17503_9_gram1470_run16 : Option (Grid 11) := box17503_9_gram1470_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1470_run16_eq : (box17503_9_gram1470_run8.bind (run row17503Orientation.signs 4 0xa14221a04298a285)) = box17503_9_gram1470_run16 := by decide +kernel

private theorem box17503_9_gram1470_run : box17503_9_gram1468_right.bind (run row17503Orientation.signs 20 0xa14221a04298a285829492439381438184a042a03240431032a84298a285918440a1a08184a082a0) = box17503_9_gram1470_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa14221a04298a285829492439381438184a042a03240431032a84298a285918440a1a08184a082a0 box17503_9_gram1470_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa14221a04298a285829492439381438184a042a032404310 box17503_9_gram1470_run8_eq (box17503_9_gram1470_run16_eq))

def box17503_9_gram1470 : Tree 11 := .close 20 0xa14221a04298a285829492439381438184a042a03240431032a84298a285918440a1a08184a082a0
private theorem box17503_9_gram1470_checked : box17503_9_gram1470.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1468_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1470_run (by decide +kernel)

def box17503_9_gram1468 : Tree 11 := .split 18 0x928582a042a0a28582a09580a28582a04381a251431051a850a851a4908454a140a1a041 8 10 (-60200535394216) box17503_9_gram1469 box17503_9_gram1470
private theorem box17503_9_gram1468_checked : box17503_9_gram1468.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1466_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1468_run box17503_9_gram1468_left_eq box17503_9_gram1468_right_eq box17503_9_gram1469_checked box17503_9_gram1470_checked

def box17503_9_gram1466 : Tree 11 := .split 11 0x904184a051a49184408184a0408184a0a08140818031 1 10 (160793880264098) box17503_9_gram1467 box17503_9_gram1468
private theorem box17503_9_gram1466_checked : box17503_9_gram1466.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1465_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1466_run box17503_9_gram1466_left_eq box17503_9_gram1466_right_eq box17503_9_gram1467_checked box17503_9_gram1468_checked

private def box17503_9_gram1471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1465_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_9_gram1471_run0 : Option (Grid 11) := box17503_9_gram1471_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1471_run0_eq : (box17503_9_gram1465_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_9_gram1471_run0 := by decide +kernel

private theorem box17503_9_gram1471_run : box17503_9_gram1465_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_9_gram1471_run0 :=
  box17503_9_gram1471_run0_eq

private def box17503_9_gram1471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1471_run0 0 0 1 10 (160793880264098) false).map Grid.toRows)
private def box17503_9_gram1471_left : Option (Grid 11) := box17503_9_gram1471_leftRows.map Grid.ofRows
private theorem box17503_9_gram1471_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1471_run0 0 0 1 10 (160793880264098) false = box17503_9_gram1471_left := by decide +kernel

private def box17503_9_gram1471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1471_run0 0 0 1 10 (160793880264098) true).map Grid.toRows)
private def box17503_9_gram1471_right : Option (Grid 11) := box17503_9_gram1471_rightRows.map Grid.ofRows
private theorem box17503_9_gram1471_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1471_run0 0 0 1 10 (160793880264098) true = box17503_9_gram1471_right := by decide +kernel

private def box17503_9_gram1472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1471_left.bind (run row17503Orientation.signs 2 0x51a4a081))).map Grid.toRows)
private def box17503_9_gram1472_run0 : Option (Grid 11) := box17503_9_gram1472_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1472_run0_eq : (box17503_9_gram1471_left.bind (run row17503Orientation.signs 2 0x51a4a081)) = box17503_9_gram1472_run0 := by decide +kernel

private theorem box17503_9_gram1472_run : box17503_9_gram1471_left.bind (run row17503Orientation.signs 2 0x51a4a081) = box17503_9_gram1472_run0 :=
  box17503_9_gram1472_run0_eq

private def box17503_9_gram1472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1472_run0 0 0 8 10 (-60200535394216) false).map Grid.toRows)
private def box17503_9_gram1472_left : Option (Grid 11) := box17503_9_gram1472_leftRows.map Grid.ofRows
private theorem box17503_9_gram1472_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1472_run0 0 0 8 10 (-60200535394216) false = box17503_9_gram1472_left := by decide +kernel

private def box17503_9_gram1472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1472_run0 0 0 8 10 (-60200535394216) true).map Grid.toRows)
private def box17503_9_gram1472_right : Option (Grid 11) := box17503_9_gram1472_rightRows.map Grid.ofRows
private theorem box17503_9_gram1472_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1472_run0 0 0 8 10 (-60200535394216) true = box17503_9_gram1472_right := by decide +kernel

private def box17503_9_gram1473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1472_left.bind (run row17503Orientation.signs 7 0xa28582a0a28582a091a4a25151a8))).map Grid.toRows)
private def box17503_9_gram1473_run0 : Option (Grid 11) := box17503_9_gram1473_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1473_run0_eq : (box17503_9_gram1472_left.bind (run row17503Orientation.signs 7 0xa28582a0a28582a091a4a25151a8)) = box17503_9_gram1473_run0 := by decide +kernel

private theorem box17503_9_gram1473_run : box17503_9_gram1472_left.bind (run row17503Orientation.signs 7 0xa28582a0a28582a091a4a25151a8) = box17503_9_gram1473_run0 :=
  box17503_9_gram1473_run0_eq

private def box17503_9_gram1473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1473_run0 0 0 1 8 (137542440410966) false).map Grid.toRows)
private def box17503_9_gram1473_left : Option (Grid 11) := box17503_9_gram1473_leftRows.map Grid.ofRows
private theorem box17503_9_gram1473_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1473_run0 0 0 1 8 (137542440410966) false = box17503_9_gram1473_left := by decide +kernel

private def box17503_9_gram1473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1473_run0 0 0 1 8 (137542440410966) true).map Grid.toRows)
private def box17503_9_gram1473_right : Option (Grid 11) := box17503_9_gram1473_rightRows.map Grid.ofRows
private theorem box17503_9_gram1473_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1473_run0 0 0 1 8 (137542440410966) true = box17503_9_gram1473_right := by decide +kernel

private def box17503_9_gram1474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1473_left.bind (run row17503Orientation.signs 8 0x9052504242989285954354a193814381908182a053a851a850a891849084908384a140a1a3819381a0818031))).map Grid.toRows)
private def box17503_9_gram1474_run0 : Option (Grid 11) := box17503_9_gram1474_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1474_run0_eq : (box17503_9_gram1473_left.bind (run row17503Orientation.signs 8 0x9052504242989285954354a193814381908182a053a851a850a891849084908384a140a1a3819381a0818031)) = box17503_9_gram1474_run0 := by decide +kernel

private def box17503_9_gram1474_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1474_run0.bind (run row17503Orientation.signs 8 0x9052504242989285954354a193814381908182a053a851a850a89184))).map Grid.toRows)
private def box17503_9_gram1474_run8 : Option (Grid 11) := box17503_9_gram1474_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1474_run8_eq : (box17503_9_gram1474_run0.bind (run row17503Orientation.signs 8 0x9052504242989285954354a193814381908182a053a851a850a89184)) = box17503_9_gram1474_run8 := by decide +kernel

private def box17503_9_gram1474_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1474_run8.bind (run row17503Orientation.signs 6 0x9052504242989285954354a1))).map Grid.toRows)
private def box17503_9_gram1474_run16 : Option (Grid 11) := box17503_9_gram1474_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1474_run16_eq : (box17503_9_gram1474_run8.bind (run row17503Orientation.signs 6 0x9052504242989285954354a1)) = box17503_9_gram1474_run16 := by decide +kernel

private theorem box17503_9_gram1474_run : box17503_9_gram1473_left.bind (run row17503Orientation.signs 22 0x9052504242989285954354a193814381908182a053a851a850a891849084908384a140a1a3819381a0818031) = box17503_9_gram1474_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x9052504242989285954354a193814381908182a053a851a850a891849084908384a140a1a3819381a0818031 box17503_9_gram1474_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x9052504242989285954354a193814381908182a053a851a850a89184 box17503_9_gram1474_run8_eq (box17503_9_gram1474_run16_eq))

def box17503_9_gram1474 : Tree 11 := .close 22 0x9052504242989285954354a193814381908182a053a851a850a891849084908384a140a1a3819381a0818031
private theorem box17503_9_gram1474_checked : box17503_9_gram1474.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1473_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1474_run (by decide +kernel)

private def box17503_9_gram1475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1473_right.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a943954354a1a98193814381408182a053a891a851a850a884a1a381a0818031))).map Grid.toRows)
private def box17503_9_gram1475_run0 : Option (Grid 11) := box17503_9_gram1475_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1475_run0_eq : (box17503_9_gram1473_right.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a943954354a1a98193814381408182a053a891a851a850a884a1a381a0818031)) = box17503_9_gram1475_run0 := by decide +kernel

private def box17503_9_gram1475_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1475_run0.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a943954354a1a98193814381408182a0))).map Grid.toRows)
private def box17503_9_gram1475_run8 : Option (Grid 11) := box17503_9_gram1475_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1475_run8_eq : (box17503_9_gram1475_run0.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a943954354a1a98193814381408182a0)) = box17503_9_gram1475_run8 := by decide +kernel

private def box17503_9_gram1475_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1475_run8.bind (run row17503Orientation.signs 5 0x809490a29052a2859285))).map Grid.toRows)
private def box17503_9_gram1475_run16 : Option (Grid 11) := box17503_9_gram1475_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1475_run16_eq : (box17503_9_gram1475_run8.bind (run row17503Orientation.signs 5 0x809490a29052a2859285)) = box17503_9_gram1475_run16 := by decide +kernel

private theorem box17503_9_gram1475_run : box17503_9_gram1473_right.bind (run row17503Orientation.signs 21 0x809490a29052a2859285a943954354a1a98193814381408182a053a891a851a850a884a1a381a0818031) = box17503_9_gram1475_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x809490a29052a2859285a943954354a1a98193814381408182a053a891a851a850a884a1a381a0818031 box17503_9_gram1475_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x809490a29052a2859285a943954354a1a98193814381408182a0 box17503_9_gram1475_run8_eq (box17503_9_gram1475_run16_eq))

def box17503_9_gram1475 : Tree 11 := .close 21 0x809490a29052a2859285a943954354a1a98193814381408182a053a891a851a850a884a1a381a0818031
private theorem box17503_9_gram1475_checked : box17503_9_gram1475.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1473_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1475_run (by decide +kernel)

def box17503_9_gram1473 : Tree 11 := .split 7 0xa28582a0a28582a091a4a25151a8 1 8 (137542440410966) box17503_9_gram1474 box17503_9_gram1475
private theorem box17503_9_gram1473_checked : box17503_9_gram1473.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1472_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1473_run box17503_9_gram1473_left_eq box17503_9_gram1473_right_eq box17503_9_gram1474_checked box17503_9_gram1475_checked

private def box17503_9_gram1476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1472_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a054a1a251904153a851a8918484a1a381a081))).map Grid.toRows)
private def box17503_9_gram1476_run0 : Option (Grid 11) := box17503_9_gram1476_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1476_run0_eq : (box17503_9_gram1472_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a054a1a251904153a851a8918484a1a381a081)) = box17503_9_gram1476_run0 := by decide +kernel

private def box17503_9_gram1476_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1476_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a054a1))).map Grid.toRows)
private def box17503_9_gram1476_run8 : Option (Grid 11) := box17503_9_gram1476_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1476_run8_eq : (box17503_9_gram1476_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a054a1)) = box17503_9_gram1476_run8 := by decide +kernel

private theorem box17503_9_gram1476_run : box17503_9_gram1472_right.bind (run row17503Orientation.signs 15 0xa28582a0a28582a0a28582a054a1a251904153a851a8918484a1a381a081) = box17503_9_gram1476_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa28582a0a28582a0a28582a054a1a251904153a851a8918484a1a381a081 box17503_9_gram1476_run0_eq (box17503_9_gram1476_run8_eq)

private def box17503_9_gram1476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1476_run8 0 0 1 8 (137542440410966) false).map Grid.toRows)
private def box17503_9_gram1476_left : Option (Grid 11) := box17503_9_gram1476_leftRows.map Grid.ofRows
private theorem box17503_9_gram1476_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1476_run8 0 0 1 8 (137542440410966) false = box17503_9_gram1476_left := by decide +kernel

private def box17503_9_gram1476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1476_run8 0 0 1 8 (137542440410966) true).map Grid.toRows)
private def box17503_9_gram1476_right : Option (Grid 11) := box17503_9_gram1476_rightRows.map Grid.ofRows
private theorem box17503_9_gram1476_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1476_run8 0 0 1 8 (137542440410966) true = box17503_9_gram1476_right := by decide +kernel

private def box17503_9_gram1477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1476_left.bind (run row17503Orientation.signs 8 0x84104098905292a1a98121a050a89184954384a140a193814381a0818031))).map Grid.toRows)
private def box17503_9_gram1477_run0 : Option (Grid 11) := box17503_9_gram1477_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1477_run0_eq : (box17503_9_gram1476_left.bind (run row17503Orientation.signs 8 0x84104098905292a1a98121a050a89184954384a140a193814381a0818031)) = box17503_9_gram1477_run0 := by decide +kernel

private def box17503_9_gram1477_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1477_run0.bind (run row17503Orientation.signs 7 0x84104098905292a1a98121a050a8))).map Grid.toRows)
private def box17503_9_gram1477_run8 : Option (Grid 11) := box17503_9_gram1477_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1477_run8_eq : (box17503_9_gram1477_run0.bind (run row17503Orientation.signs 7 0x84104098905292a1a98121a050a8)) = box17503_9_gram1477_run8 := by decide +kernel

private theorem box17503_9_gram1477_run : box17503_9_gram1476_left.bind (run row17503Orientation.signs 15 0x84104098905292a1a98121a050a89184954384a140a193814381a0818031) = box17503_9_gram1477_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x84104098905292a1a98121a050a89184954384a140a193814381a0818031 box17503_9_gram1477_run0_eq (box17503_9_gram1477_run8_eq)

def box17503_9_gram1477 : Tree 11 := .close 15 0x84104098905292a1a98121a050a89184954384a140a193814381a0818031
private theorem box17503_9_gram1477_checked : box17503_9_gram1477.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1476_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1477_run (by decide +kernel)

private def box17503_9_gram1478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1476_right.bind (run row17503Orientation.signs 8 0x80949052928595434381408182a053a850a884a1a3819381a0818031))).map Grid.toRows)
private def box17503_9_gram1478_run0 : Option (Grid 11) := box17503_9_gram1478_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1478_run0_eq : (box17503_9_gram1476_right.bind (run row17503Orientation.signs 8 0x80949052928595434381408182a053a850a884a1a3819381a0818031)) = box17503_9_gram1478_run0 := by decide +kernel

private def box17503_9_gram1478_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1478_run0.bind (run row17503Orientation.signs 6 0x809490529285954343814081))).map Grid.toRows)
private def box17503_9_gram1478_run8 : Option (Grid 11) := box17503_9_gram1478_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1478_run8_eq : (box17503_9_gram1478_run0.bind (run row17503Orientation.signs 6 0x809490529285954343814081)) = box17503_9_gram1478_run8 := by decide +kernel

private theorem box17503_9_gram1478_run : box17503_9_gram1476_right.bind (run row17503Orientation.signs 14 0x80949052928595434381408182a053a850a884a1a3819381a0818031) = box17503_9_gram1478_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x80949052928595434381408182a053a850a884a1a3819381a0818031 box17503_9_gram1478_run0_eq (box17503_9_gram1478_run8_eq)

def box17503_9_gram1478 : Tree 11 := .close 14 0x80949052928595434381408182a053a850a884a1a3819381a0818031
private theorem box17503_9_gram1478_checked : box17503_9_gram1478.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1476_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1478_run (by decide +kernel)

def box17503_9_gram1476 : Tree 11 := .split 15 0xa28582a0a28582a0a28582a054a1a251904153a851a8918484a1a381a081 1 8 (137542440410966) box17503_9_gram1477 box17503_9_gram1478
private theorem box17503_9_gram1476_checked : box17503_9_gram1476.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1472_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1476_run box17503_9_gram1476_left_eq box17503_9_gram1476_right_eq box17503_9_gram1477_checked box17503_9_gram1478_checked

def box17503_9_gram1472 : Tree 11 := .split 2 0x51a4a081 8 10 (-60200535394216) box17503_9_gram1473 box17503_9_gram1476
private theorem box17503_9_gram1472_checked : box17503_9_gram1472.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1471_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1472_run box17503_9_gram1472_left_eq box17503_9_gram1472_right_eq box17503_9_gram1473_checked box17503_9_gram1476_checked

private def box17503_9_gram1479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1471_right.bind (run row17503Orientation.signs 3 0x91a451a4a041))).map Grid.toRows)
private def box17503_9_gram1479_run0 : Option (Grid 11) := box17503_9_gram1479_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1479_run0_eq : (box17503_9_gram1471_right.bind (run row17503Orientation.signs 3 0x91a451a4a041)) = box17503_9_gram1479_run0 := by decide +kernel

private theorem box17503_9_gram1479_run : box17503_9_gram1471_right.bind (run row17503Orientation.signs 3 0x91a451a4a041) = box17503_9_gram1479_run0 :=
  box17503_9_gram1479_run0_eq

private def box17503_9_gram1479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1479_run0 0 0 8 10 (-60200535394216) false).map Grid.toRows)
private def box17503_9_gram1479_left : Option (Grid 11) := box17503_9_gram1479_leftRows.map Grid.ofRows
private theorem box17503_9_gram1479_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1479_run0 0 0 8 10 (-60200535394216) false = box17503_9_gram1479_left := by decide +kernel

private def box17503_9_gram1479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1479_run0 0 0 8 10 (-60200535394216) true).map Grid.toRows)
private def box17503_9_gram1479_right : Option (Grid 11) := box17503_9_gram1479_rightRows.map Grid.ofRows
private theorem box17503_9_gram1479_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1479_run0 0 0 8 10 (-60200535394216) true = box17503_9_gram1479_right := by decide +kernel

private def box17503_9_gram1480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1479_left.bind (run row17503Orientation.signs 8 0x91a4a981a25191a851a891a484a1a981))).map Grid.toRows)
private def box17503_9_gram1480_run0 : Option (Grid 11) := box17503_9_gram1480_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1480_run0_eq : (box17503_9_gram1479_left.bind (run row17503Orientation.signs 8 0x91a4a981a25191a851a891a484a1a981)) = box17503_9_gram1480_run0 := by decide +kernel

private theorem box17503_9_gram1480_run : box17503_9_gram1479_left.bind (run row17503Orientation.signs 8 0x91a4a981a25191a851a891a484a1a981) = box17503_9_gram1480_run0 :=
  box17503_9_gram1480_run0_eq

private def box17503_9_gram1480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1480_run0 0 0 1 8 (137542440410966) false).map Grid.toRows)
private def box17503_9_gram1480_left : Option (Grid 11) := box17503_9_gram1480_leftRows.map Grid.ofRows
private theorem box17503_9_gram1480_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1480_run0 0 0 1 8 (137542440410966) false = box17503_9_gram1480_left := by decide +kernel

private def box17503_9_gram1480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1480_run0 0 0 1 8 (137542440410966) true).map Grid.toRows)
private def box17503_9_gram1480_right : Option (Grid 11) := box17503_9_gram1480_rightRows.map Grid.ofRows
private theorem box17503_9_gram1480_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1480_run0 0 0 1 8 (137542440410966) true = box17503_9_gram1480_right := by decide +kernel

private def box17503_9_gram1481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1480_left.bind (run row17503Orientation.signs 8 0x4392934242a132402130432032a993a84298a2859285a94382a042a095a893a8a285a943954354a14381408182a093a853a8a94384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_9_gram1481_run0 : Option (Grid 11) := box17503_9_gram1481_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1481_run0_eq : (box17503_9_gram1480_left.bind (run row17503Orientation.signs 8 0x4392934242a132402130432032a993a84298a2859285a94382a042a095a893a8a285a943954354a14381408182a093a853a8a94384a1a981a38193814381a0818031)) = box17503_9_gram1481_run0 := by decide +kernel

private def box17503_9_gram1481_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1481_run0.bind (run row17503Orientation.signs 8 0x4392934242a132402130432032a993a84298a2859285a94382a042a095a893a8a285a943954354a14381408182a093a853a8))).map Grid.toRows)
private def box17503_9_gram1481_run8 : Option (Grid 11) := box17503_9_gram1481_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1481_run8_eq : (box17503_9_gram1481_run0.bind (run row17503Orientation.signs 8 0x4392934242a132402130432032a993a84298a2859285a94382a042a095a893a8a285a943954354a14381408182a093a853a8)) = box17503_9_gram1481_run8 := by decide +kernel

private def box17503_9_gram1481_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1481_run8.bind (run row17503Orientation.signs 8 0x4392934242a132402130432032a993a84298a2859285a94382a042a095a893a8a285))).map Grid.toRows)
private def box17503_9_gram1481_run16 : Option (Grid 11) := box17503_9_gram1481_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1481_run16_eq : (box17503_9_gram1481_run8.bind (run row17503Orientation.signs 8 0x4392934242a132402130432032a993a84298a2859285a94382a042a095a893a8a285)) = box17503_9_gram1481_run16 := by decide +kernel

private def box17503_9_gram1481_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1481_run16.bind (run row17503Orientation.signs 8 0x4392934242a132402130432032a993a84298))).map Grid.toRows)
private def box17503_9_gram1481_run24 : Option (Grid 11) := box17503_9_gram1481_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1481_run24_eq : (box17503_9_gram1481_run16.bind (run row17503Orientation.signs 8 0x4392934242a132402130432032a993a84298)) = box17503_9_gram1481_run24 := by decide +kernel

private def box17503_9_gram1481_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1481_run24.bind (run row17503Orientation.signs 1 0x4392))).map Grid.toRows)
private def box17503_9_gram1481_run32 : Option (Grid 11) := box17503_9_gram1481_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1481_run32_eq : (box17503_9_gram1481_run24.bind (run row17503Orientation.signs 1 0x4392)) = box17503_9_gram1481_run32 := by decide +kernel

private theorem box17503_9_gram1481_run : box17503_9_gram1480_left.bind (run row17503Orientation.signs 33 0x4392934242a132402130432032a993a84298a2859285a94382a042a095a893a8a285a943954354a14381408182a093a853a8a94384a1a981a38193814381a0818031) = box17503_9_gram1481_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x4392934242a132402130432032a993a84298a2859285a94382a042a095a893a8a285a943954354a14381408182a093a853a8a94384a1a981a38193814381a0818031 box17503_9_gram1481_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x4392934242a132402130432032a993a84298a2859285a94382a042a095a893a8a285a943954354a14381408182a093a853a8 box17503_9_gram1481_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x4392934242a132402130432032a993a84298a2859285a94382a042a095a893a8a285 box17503_9_gram1481_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x4392934242a132402130432032a993a84298 box17503_9_gram1481_run24_eq (box17503_9_gram1481_run32_eq))))

def box17503_9_gram1481 : Tree 11 := .close 33 0x4392934242a132402130432032a993a84298a2859285a94382a042a095a893a8a285a943954354a14381408182a093a853a8a94384a1a981a38193814381a0818031
private theorem box17503_9_gram1481_checked : box17503_9_gram1481.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1480_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1481_run (by decide +kernel)

private def box17503_9_gram1482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1480_right.bind (run row17503Orientation.signs 8 0xa932a921a321a28021803240213082a932a8a29842988295a285928591a4a94382a095a893a8a285a943954354a14381408182a093a853a891a8a94384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_9_gram1482_run0 : Option (Grid 11) := box17503_9_gram1482_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1482_run0_eq : (box17503_9_gram1480_right.bind (run row17503Orientation.signs 8 0xa932a921a321a28021803240213082a932a8a29842988295a285928591a4a94382a095a893a8a285a943954354a14381408182a093a853a891a8a94384a1a38193814381a0818031)) = box17503_9_gram1482_run0 := by decide +kernel

private def box17503_9_gram1482_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1482_run0.bind (run row17503Orientation.signs 8 0xa932a921a321a28021803240213082a932a8a29842988295a285928591a4a94382a095a893a8a285a943954354a14381408182a093a853a8))).map Grid.toRows)
private def box17503_9_gram1482_run8 : Option (Grid 11) := box17503_9_gram1482_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1482_run8_eq : (box17503_9_gram1482_run0.bind (run row17503Orientation.signs 8 0xa932a921a321a28021803240213082a932a8a29842988295a285928591a4a94382a095a893a8a285a943954354a14381408182a093a853a8)) = box17503_9_gram1482_run8 := by decide +kernel

private def box17503_9_gram1482_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1482_run8.bind (run row17503Orientation.signs 8 0xa932a921a321a28021803240213082a932a8a29842988295a285928591a4a94382a095a893a8a285))).map Grid.toRows)
private def box17503_9_gram1482_run16 : Option (Grid 11) := box17503_9_gram1482_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1482_run16_eq : (box17503_9_gram1482_run8.bind (run row17503Orientation.signs 8 0xa932a921a321a28021803240213082a932a8a29842988295a285928591a4a94382a095a893a8a285)) = box17503_9_gram1482_run16 := by decide +kernel

private def box17503_9_gram1482_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1482_run16.bind (run row17503Orientation.signs 8 0xa932a921a321a28021803240213082a932a8a29842988295))).map Grid.toRows)
private def box17503_9_gram1482_run24 : Option (Grid 11) := box17503_9_gram1482_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1482_run24_eq : (box17503_9_gram1482_run16.bind (run row17503Orientation.signs 8 0xa932a921a321a28021803240213082a932a8a29842988295)) = box17503_9_gram1482_run24 := by decide +kernel

private def box17503_9_gram1482_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1482_run24.bind (run row17503Orientation.signs 4 0xa932a921a321a280))).map Grid.toRows)
private def box17503_9_gram1482_run32 : Option (Grid 11) := box17503_9_gram1482_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1482_run32_eq : (box17503_9_gram1482_run24.bind (run row17503Orientation.signs 4 0xa932a921a321a280)) = box17503_9_gram1482_run32 := by decide +kernel

private theorem box17503_9_gram1482_run : box17503_9_gram1480_right.bind (run row17503Orientation.signs 36 0xa932a921a321a28021803240213082a932a8a29842988295a285928591a4a94382a095a893a8a285a943954354a14381408182a093a853a891a8a94384a1a38193814381a0818031) = box17503_9_gram1482_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0xa932a921a321a28021803240213082a932a8a29842988295a285928591a4a94382a095a893a8a285a943954354a14381408182a093a853a891a8a94384a1a38193814381a0818031 box17503_9_gram1482_run0_eq (run_from_eq row17503Orientation.signs 8 20 0xa932a921a321a28021803240213082a932a8a29842988295a285928591a4a94382a095a893a8a285a943954354a14381408182a093a853a8 box17503_9_gram1482_run8_eq (run_from_eq row17503Orientation.signs 8 12 0xa932a921a321a28021803240213082a932a8a29842988295a285928591a4a94382a095a893a8a285 box17503_9_gram1482_run16_eq (run_from_eq row17503Orientation.signs 8 4 0xa932a921a321a28021803240213082a932a8a29842988295 box17503_9_gram1482_run24_eq (box17503_9_gram1482_run32_eq))))

def box17503_9_gram1482 : Tree 11 := .close 36 0xa932a921a321a28021803240213082a932a8a29842988295a285928591a4a94382a095a893a8a285a943954354a14381408182a093a853a891a8a94384a1a38193814381a0818031
private theorem box17503_9_gram1482_checked : box17503_9_gram1482.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1480_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1482_run (by decide +kernel)

def box17503_9_gram1480 : Tree 11 := .split 8 0x91a4a981a25191a851a891a484a1a981 1 8 (137542440410966) box17503_9_gram1481 box17503_9_gram1482
private theorem box17503_9_gram1480_checked : box17503_9_gram1480.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1479_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1480_run box17503_9_gram1480_left_eq box17503_9_gram1480_right_eq box17503_9_gram1481_checked box17503_9_gram1482_checked

private def box17503_9_gram1483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1479_right.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a25151a8a081))).map Grid.toRows)
private def box17503_9_gram1483_run0 : Option (Grid 11) := box17503_9_gram1483_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1483_run0_eq : (box17503_9_gram1479_right.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a25151a8a081)) = box17503_9_gram1483_run0 := by decide +kernel

private theorem box17503_9_gram1483_run : box17503_9_gram1479_right.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a25151a8a081) = box17503_9_gram1483_run0 :=
  box17503_9_gram1483_run0_eq

private def box17503_9_gram1483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1483_run0 0 0 1 8 (137542440410966) false).map Grid.toRows)
private def box17503_9_gram1483_left : Option (Grid 11) := box17503_9_gram1483_leftRows.map Grid.ofRows
private theorem box17503_9_gram1483_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1483_run0 0 0 1 8 (137542440410966) false = box17503_9_gram1483_left := by decide +kernel

private def box17503_9_gram1483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1483_run0 0 0 1 8 (137542440410966) true).map Grid.toRows)
private def box17503_9_gram1483_right : Option (Grid 11) := box17503_9_gram1483_rightRows.map Grid.ofRows
private theorem box17503_9_gram1483_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1483_run0 0 0 1 8 (137542440410966) true = box17503_9_gram1483_right := by decide +kernel

private def box17503_9_gram1484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1483_left.bind (run row17503Orientation.signs 8 0x9052504292a84298a2859285a943954354a1a981938143819081408182a053a851a850a891849084908384a140a1a3819381a0818031))).map Grid.toRows)
private def box17503_9_gram1484_run0 : Option (Grid 11) := box17503_9_gram1484_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1484_run0_eq : (box17503_9_gram1483_left.bind (run row17503Orientation.signs 8 0x9052504292a84298a2859285a943954354a1a981938143819081408182a053a851a850a891849084908384a140a1a3819381a0818031)) = box17503_9_gram1484_run0 := by decide +kernel

private def box17503_9_gram1484_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1484_run0.bind (run row17503Orientation.signs 8 0x9052504292a84298a2859285a943954354a1a981938143819081408182a053a851a850a89184))).map Grid.toRows)
private def box17503_9_gram1484_run8 : Option (Grid 11) := box17503_9_gram1484_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1484_run8_eq : (box17503_9_gram1484_run0.bind (run row17503Orientation.signs 8 0x9052504292a84298a2859285a943954354a1a981938143819081408182a053a851a850a89184)) = box17503_9_gram1484_run8 := by decide +kernel

private def box17503_9_gram1484_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1484_run8.bind (run row17503Orientation.signs 8 0x9052504292a84298a2859285a943954354a1a9819381))).map Grid.toRows)
private def box17503_9_gram1484_run16 : Option (Grid 11) := box17503_9_gram1484_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1484_run16_eq : (box17503_9_gram1484_run8.bind (run row17503Orientation.signs 8 0x9052504292a84298a2859285a943954354a1a9819381)) = box17503_9_gram1484_run16 := by decide +kernel

private def box17503_9_gram1484_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1484_run16.bind (run row17503Orientation.signs 3 0x9052504292a8))).map Grid.toRows)
private def box17503_9_gram1484_run24 : Option (Grid 11) := box17503_9_gram1484_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1484_run24_eq : (box17503_9_gram1484_run16.bind (run row17503Orientation.signs 3 0x9052504292a8)) = box17503_9_gram1484_run24 := by decide +kernel

private theorem box17503_9_gram1484_run : box17503_9_gram1483_left.bind (run row17503Orientation.signs 27 0x9052504292a84298a2859285a943954354a1a981938143819081408182a053a851a850a891849084908384a140a1a3819381a0818031) = box17503_9_gram1484_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x9052504292a84298a2859285a943954354a1a981938143819081408182a053a851a850a891849084908384a140a1a3819381a0818031 box17503_9_gram1484_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x9052504292a84298a2859285a943954354a1a981938143819081408182a053a851a850a89184 box17503_9_gram1484_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x9052504292a84298a2859285a943954354a1a9819381 box17503_9_gram1484_run16_eq (box17503_9_gram1484_run24_eq)))

def box17503_9_gram1484 : Tree 11 := .close 27 0x9052504292a84298a2859285a943954354a1a981938143819081408182a053a851a850a891849084908384a140a1a3819381a0818031
private theorem box17503_9_gram1484_checked : box17503_9_gram1484.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1483_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1484_run (by decide +kernel)

private def box17503_9_gram1485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1483_right.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_9_gram1485_run0 : Option (Grid 11) := box17503_9_gram1485_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1485_run0_eq : (box17503_9_gram1483_right.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031)) = box17503_9_gram1485_run0 := by decide +kernel

private def box17503_9_gram1485_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1485_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a981938143814081))).map Grid.toRows)
private def box17503_9_gram1485_run8 : Option (Grid 11) := box17503_9_gram1485_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1485_run8_eq : (box17503_9_gram1485_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a981938143814081)) = box17503_9_gram1485_run8 := by decide +kernel

private def box17503_9_gram1485_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1485_run8.bind (run row17503Orientation.signs 4 0x8094905292a8a285))).map Grid.toRows)
private def box17503_9_gram1485_run16 : Option (Grid 11) := box17503_9_gram1485_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1485_run16_eq : (box17503_9_gram1485_run8.bind (run row17503Orientation.signs 4 0x8094905292a8a285)) = box17503_9_gram1485_run16 := by decide +kernel

private theorem box17503_9_gram1485_run : box17503_9_gram1483_right.bind (run row17503Orientation.signs 20 0x8094905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031) = box17503_9_gram1485_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x8094905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031 box17503_9_gram1485_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x8094905292a8a2859285a943954354a1a981938143814081 box17503_9_gram1485_run8_eq (box17503_9_gram1485_run16_eq))

def box17503_9_gram1485 : Tree 11 := .close 20 0x8094905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031
private theorem box17503_9_gram1485_checked : box17503_9_gram1485.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1483_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1485_run (by decide +kernel)

def box17503_9_gram1483 : Tree 11 := .split 7 0xa28582a0a28582a0a25151a8a081 1 8 (137542440410966) box17503_9_gram1484 box17503_9_gram1485
private theorem box17503_9_gram1483_checked : box17503_9_gram1483.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1479_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1483_run box17503_9_gram1483_left_eq box17503_9_gram1483_right_eq box17503_9_gram1484_checked box17503_9_gram1485_checked

def box17503_9_gram1479 : Tree 11 := .split 3 0x91a451a4a041 8 10 (-60200535394216) box17503_9_gram1480 box17503_9_gram1483
private theorem box17503_9_gram1479_checked : box17503_9_gram1479.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1471_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1479_run box17503_9_gram1479_left_eq box17503_9_gram1479_right_eq box17503_9_gram1480_checked box17503_9_gram1483_checked

def box17503_9_gram1471 : Tree 11 := .split 1 0x8031 1 10 (160793880264098) box17503_9_gram1472 box17503_9_gram1479
private theorem box17503_9_gram1471_checked : box17503_9_gram1471.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1465_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1471_run box17503_9_gram1471_left_eq box17503_9_gram1471_right_eq box17503_9_gram1472_checked box17503_9_gram1479_checked

def box17503_9_gram1465 : Tree 11 := .split 0 0x0 1 8 (125347651575098) box17503_9_gram1466 box17503_9_gram1471
theorem box17503_9_gram1465_checked : box17503_9_gram1465.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1437_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1465_run box17503_9_gram1465_left_eq box17503_9_gram1465_right_eq box17503_9_gram1466_checked box17503_9_gram1471_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
