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
private theorem box17503_9_gram966_run : box17503_9_gram965_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram965_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram965_left

private def box17503_9_gram966_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram965_left 0 0 8 10 (-47626367285480) false).map Grid.toRows)
private def box17503_9_gram966_left : Option (Grid 11) := box17503_9_gram966_leftRows.map Grid.ofRows
private theorem box17503_9_gram966_left_eq : splitChild? row17503Orientation.signs box17503_9_gram965_left 0 0 8 10 (-47626367285480) false = box17503_9_gram966_left := by decide +kernel

private def box17503_9_gram966_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram965_left 0 0 8 10 (-47626367285480) true).map Grid.toRows)
private def box17503_9_gram966_right : Option (Grid 11) := box17503_9_gram966_rightRows.map Grid.ofRows
private theorem box17503_9_gram966_right_eq : splitChild? row17503Orientation.signs box17503_9_gram965_left 0 0 8 10 (-47626367285480) true = box17503_9_gram966_right := by decide +kernel

private theorem box17503_9_gram967_run : box17503_9_gram966_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram966_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram966_left

private def box17503_9_gram967_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram966_left 0 0 1 8 (52178918559892) false).map Grid.toRows)
private def box17503_9_gram967_left : Option (Grid 11) := box17503_9_gram967_leftRows.map Grid.ofRows
private theorem box17503_9_gram967_left_eq : splitChild? row17503Orientation.signs box17503_9_gram966_left 0 0 1 8 (52178918559892) false = box17503_9_gram967_left := by decide +kernel

private def box17503_9_gram967_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram966_left 0 0 1 8 (52178918559892) true).map Grid.toRows)
private def box17503_9_gram967_right : Option (Grid 11) := box17503_9_gram967_rightRows.map Grid.ofRows
private theorem box17503_9_gram967_right_eq : splitChild? row17503Orientation.signs box17503_9_gram966_left 0 0 1 8 (52178918559892) true = box17503_9_gram967_right := by decide +kernel

private def box17503_9_gram968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram967_left.bind (run row17503Orientation.signs 8 0x8041403184a043104381a041403184a0a18043104381a081a071403184a143817081))).map Grid.toRows)
private def box17503_9_gram968_run0 : Option (Grid 11) := box17503_9_gram968_run0Rows.map Grid.ofRows
private theorem box17503_9_gram968_run0_eq : (box17503_9_gram967_left.bind (run row17503Orientation.signs 8 0x8041403184a043104381a041403184a0a18043104381a081a071403184a143817081)) = box17503_9_gram968_run0 := by decide +kernel

private def box17503_9_gram968_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram968_run0.bind (run row17503Orientation.signs 8 0x8041403184a043104381a041403184a0a180))).map Grid.toRows)
private def box17503_9_gram968_run8 : Option (Grid 11) := box17503_9_gram968_run8Rows.map Grid.ofRows
private theorem box17503_9_gram968_run8_eq : (box17503_9_gram968_run0.bind (run row17503Orientation.signs 8 0x8041403184a043104381a041403184a0a180)) = box17503_9_gram968_run8 := by decide +kernel

private def box17503_9_gram968_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram968_run8.bind (run row17503Orientation.signs 1 0x8041))).map Grid.toRows)
private def box17503_9_gram968_run16 : Option (Grid 11) := box17503_9_gram968_run16Rows.map Grid.ofRows
private theorem box17503_9_gram968_run16_eq : (box17503_9_gram968_run8.bind (run row17503Orientation.signs 1 0x8041)) = box17503_9_gram968_run16 := by decide +kernel

private theorem box17503_9_gram968_run : box17503_9_gram967_left.bind (run row17503Orientation.signs 17 0x8041403184a043104381a041403184a0a18043104381a081a071403184a143817081) = box17503_9_gram968_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x8041403184a043104381a041403184a0a18043104381a081a071403184a143817081 box17503_9_gram968_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x8041403184a043104381a041403184a0a180 box17503_9_gram968_run8_eq (box17503_9_gram968_run16_eq))

def box17503_9_gram968 : Tree 11 := .close 17 0x8041403184a043104381a041403184a0a18043104381a081a071403184a143817081
private theorem box17503_9_gram968_checked : box17503_9_gram968.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram967_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram968_run (by decide +kernel)

private def box17503_9_gram969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram967_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_9_gram969_run0 : Option (Grid 11) := box17503_9_gram969_run0Rows.map Grid.ofRows
private theorem box17503_9_gram969_run0_eq : (box17503_9_gram967_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_9_gram969_run0 := by decide +kernel

private theorem box17503_9_gram969_run : box17503_9_gram967_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_9_gram969_run0 :=
  box17503_9_gram969_run0_eq

private def box17503_9_gram969_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram969_run0 0 0 1 10 (123071375937892) false).map Grid.toRows)
private def box17503_9_gram969_left : Option (Grid 11) := box17503_9_gram969_leftRows.map Grid.ofRows
private theorem box17503_9_gram969_left_eq : splitChild? row17503Orientation.signs box17503_9_gram969_run0 0 0 1 10 (123071375937892) false = box17503_9_gram969_left := by decide +kernel

private def box17503_9_gram969_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram969_run0 0 0 1 10 (123071375937892) true).map Grid.toRows)
private def box17503_9_gram969_right : Option (Grid 11) := box17503_9_gram969_rightRows.map Grid.ofRows
private theorem box17503_9_gram969_right_eq : splitChild? row17503Orientation.signs box17503_9_gram969_run0 0 0 1 10 (123071375937892) true = box17503_9_gram969_right := by decide +kernel

private def box17503_9_gram970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram969_left.bind (run row17503Orientation.signs 8 0x82a1a28582a12130321021a0a21040a1a081a04140814031438184a1))).map Grid.toRows)
private def box17503_9_gram970_run0 : Option (Grid 11) := box17503_9_gram970_run0Rows.map Grid.ofRows
private theorem box17503_9_gram970_run0_eq : (box17503_9_gram969_left.bind (run row17503Orientation.signs 8 0x82a1a28582a12130321021a0a21040a1a081a04140814031438184a1)) = box17503_9_gram970_run0 := by decide +kernel

private def box17503_9_gram970_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram970_run0.bind (run row17503Orientation.signs 6 0x82a1a28582a12130321021a0))).map Grid.toRows)
private def box17503_9_gram970_run8 : Option (Grid 11) := box17503_9_gram970_run8Rows.map Grid.ofRows
private theorem box17503_9_gram970_run8_eq : (box17503_9_gram970_run0.bind (run row17503Orientation.signs 6 0x82a1a28582a12130321021a0)) = box17503_9_gram970_run8 := by decide +kernel

private theorem box17503_9_gram970_run : box17503_9_gram969_left.bind (run row17503Orientation.signs 14 0x82a1a28582a12130321021a0a21040a1a081a04140814031438184a1) = box17503_9_gram970_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x82a1a28582a12130321021a0a21040a1a081a04140814031438184a1 box17503_9_gram970_run0_eq (box17503_9_gram970_run8_eq)

private def box17503_9_gram970_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram970_run8 0 0 8 10 (-72774703502951) false).map Grid.toRows)
private def box17503_9_gram970_left : Option (Grid 11) := box17503_9_gram970_leftRows.map Grid.ofRows
private theorem box17503_9_gram970_left_eq : splitChild? row17503Orientation.signs box17503_9_gram970_run8 0 0 8 10 (-72774703502951) false = box17503_9_gram970_left := by decide +kernel

private def box17503_9_gram970_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram970_run8 0 0 8 10 (-72774703502951) true).map Grid.toRows)
private def box17503_9_gram970_right : Option (Grid 11) := box17503_9_gram970_rightRows.map Grid.ofRows
private theorem box17503_9_gram970_right_eq : splitChild? row17503Orientation.signs box17503_9_gram970_run8 0 0 8 10 (-72774703502951) true = box17503_9_gram970_right := by decide +kernel

private def box17503_9_gram971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram970_left.bind (run row17503Orientation.signs 8 0x9276a28572a182a0a28582a021303210a28582a021303210a2859184904184a082a021a8a2859184408184a0))).map Grid.toRows)
private def box17503_9_gram971_run0 : Option (Grid 11) := box17503_9_gram971_run0Rows.map Grid.ofRows
private theorem box17503_9_gram971_run0_eq : (box17503_9_gram970_left.bind (run row17503Orientation.signs 8 0x9276a28572a182a0a28582a021303210a28582a021303210a2859184904184a082a021a8a2859184408184a0)) = box17503_9_gram971_run0 := by decide +kernel

private def box17503_9_gram971_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram971_run0.bind (run row17503Orientation.signs 8 0x9276a28572a182a0a28582a021303210a28582a021303210a2859184))).map Grid.toRows)
private def box17503_9_gram971_run8 : Option (Grid 11) := box17503_9_gram971_run8Rows.map Grid.ofRows
private theorem box17503_9_gram971_run8_eq : (box17503_9_gram971_run0.bind (run row17503Orientation.signs 8 0x9276a28572a182a0a28582a021303210a28582a021303210a2859184)) = box17503_9_gram971_run8 := by decide +kernel

private def box17503_9_gram971_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram971_run8.bind (run row17503Orientation.signs 6 0x9276a28572a182a0a28582a0))).map Grid.toRows)
private def box17503_9_gram971_run16 : Option (Grid 11) := box17503_9_gram971_run16Rows.map Grid.ofRows
private theorem box17503_9_gram971_run16_eq : (box17503_9_gram971_run8.bind (run row17503Orientation.signs 6 0x9276a28572a182a0a28582a0)) = box17503_9_gram971_run16 := by decide +kernel

private theorem box17503_9_gram971_run : box17503_9_gram970_left.bind (run row17503Orientation.signs 22 0x9276a28572a182a0a28582a021303210a28582a021303210a2859184904184a082a021a8a2859184408184a0) = box17503_9_gram971_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x9276a28572a182a0a28582a021303210a28582a021303210a2859184904184a082a021a8a2859184408184a0 box17503_9_gram971_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x9276a28572a182a0a28582a021303210a28582a021303210a2859184 box17503_9_gram971_run8_eq (box17503_9_gram971_run16_eq))

private def box17503_9_gram971_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram971_run16 0 0 1 8 (76568496231627) false).map Grid.toRows)
private def box17503_9_gram971_left : Option (Grid 11) := box17503_9_gram971_leftRows.map Grid.ofRows
private theorem box17503_9_gram971_left_eq : splitChild? row17503Orientation.signs box17503_9_gram971_run16 0 0 1 8 (76568496231627) false = box17503_9_gram971_left := by decide +kernel

private def box17503_9_gram971_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram971_run16 0 0 1 8 (76568496231627) true).map Grid.toRows)
private def box17503_9_gram971_right : Option (Grid 11) := box17503_9_gram971_rightRows.map Grid.ofRows
private theorem box17503_9_gram971_right_eq : splitChild? row17503Orientation.signs box17503_9_gram971_run16 0 0 1 8 (76568496231627) true = box17503_9_gram971_right := by decide +kernel

private def box17503_9_gram972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram971_left.bind (run row17503Orientation.signs 4 0xa87287a1a8718731))).map Grid.toRows)
private def box17503_9_gram972_run0 : Option (Grid 11) := box17503_9_gram972_run0Rows.map Grid.ofRows
private theorem box17503_9_gram972_run0_eq : (box17503_9_gram971_left.bind (run row17503Orientation.signs 4 0xa87287a1a8718731)) = box17503_9_gram972_run0 := by decide +kernel

private theorem box17503_9_gram972_run : box17503_9_gram971_left.bind (run row17503Orientation.signs 4 0xa87287a1a8718731) = box17503_9_gram972_run0 :=
  box17503_9_gram972_run0_eq

def box17503_9_gram972 : Tree 11 := .close 4 0xa87287a1a8718731
private theorem box17503_9_gram972_checked : box17503_9_gram972.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram971_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram972_run (by decide +kernel)

private def box17503_9_gram973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram971_right.bind (run row17503Orientation.signs 8 0x80949062603292a1a981408184a032402130a92043103210429821989276a2859184905292a172a1a9814381408184a082a042a0958071a850a891a487a3958292a1a981a381a081908140818031))).map Grid.toRows)
private def box17503_9_gram973_run0 : Option (Grid 11) := box17503_9_gram973_run0Rows.map Grid.ofRows
private theorem box17503_9_gram973_run0_eq : (box17503_9_gram971_right.bind (run row17503Orientation.signs 8 0x80949062603292a1a981408184a032402130a92043103210429821989276a2859184905292a172a1a9814381408184a082a042a0958071a850a891a487a3958292a1a981a381a081908140818031)) = box17503_9_gram973_run0 := by decide +kernel

private def box17503_9_gram973_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram973_run0.bind (run row17503Orientation.signs 8 0x80949062603292a1a981408184a032402130a92043103210429821989276a2859184905292a172a1a9814381408184a082a042a0958071a850a891a487a3))).map Grid.toRows)
private def box17503_9_gram973_run8 : Option (Grid 11) := box17503_9_gram973_run8Rows.map Grid.ofRows
private theorem box17503_9_gram973_run8_eq : (box17503_9_gram973_run0.bind (run row17503Orientation.signs 8 0x80949062603292a1a981408184a032402130a92043103210429821989276a2859184905292a172a1a9814381408184a082a042a0958071a850a891a487a3)) = box17503_9_gram973_run8 := by decide +kernel

private def box17503_9_gram973_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram973_run8.bind (run row17503Orientation.signs 8 0x80949062603292a1a981408184a032402130a92043103210429821989276a2859184905292a172a1a98143814081))).map Grid.toRows)
private def box17503_9_gram973_run16 : Option (Grid 11) := box17503_9_gram973_run16Rows.map Grid.ofRows
private theorem box17503_9_gram973_run16_eq : (box17503_9_gram973_run8.bind (run row17503Orientation.signs 8 0x80949062603292a1a981408184a032402130a92043103210429821989276a2859184905292a172a1a98143814081)) = box17503_9_gram973_run16 := by decide +kernel

private def box17503_9_gram973_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram973_run16.bind (run row17503Orientation.signs 8 0x80949062603292a1a981408184a032402130a92043103210429821989276))).map Grid.toRows)
private def box17503_9_gram973_run24 : Option (Grid 11) := box17503_9_gram973_run24Rows.map Grid.ofRows
private theorem box17503_9_gram973_run24_eq : (box17503_9_gram973_run16.bind (run row17503Orientation.signs 8 0x80949062603292a1a981408184a032402130a92043103210429821989276)) = box17503_9_gram973_run24 := by decide +kernel

private def box17503_9_gram973_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram973_run24.bind (run row17503Orientation.signs 7 0x80949062603292a1a981408184a0))).map Grid.toRows)
private def box17503_9_gram973_run32 : Option (Grid 11) := box17503_9_gram973_run32Rows.map Grid.ofRows
private theorem box17503_9_gram973_run32_eq : (box17503_9_gram973_run24.bind (run row17503Orientation.signs 7 0x80949062603292a1a981408184a0)) = box17503_9_gram973_run32 := by decide +kernel

private theorem box17503_9_gram973_run : box17503_9_gram971_right.bind (run row17503Orientation.signs 39 0x80949062603292a1a981408184a032402130a92043103210429821989276a2859184905292a172a1a9814381408184a082a042a0958071a850a891a487a3958292a1a981a381a081908140818031) = box17503_9_gram973_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x80949062603292a1a981408184a032402130a92043103210429821989276a2859184905292a172a1a9814381408184a082a042a0958071a850a891a487a3958292a1a981a381a081908140818031 box17503_9_gram973_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x80949062603292a1a981408184a032402130a92043103210429821989276a2859184905292a172a1a9814381408184a082a042a0958071a850a891a487a3 box17503_9_gram973_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x80949062603292a1a981408184a032402130a92043103210429821989276a2859184905292a172a1a98143814081 box17503_9_gram973_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x80949062603292a1a981408184a032402130a92043103210429821989276 box17503_9_gram973_run24_eq (box17503_9_gram973_run32_eq))))

def box17503_9_gram973 : Tree 11 := .close 39 0x80949062603292a1a981408184a032402130a92043103210429821989276a2859184905292a172a1a9814381408184a082a042a0958071a850a891a487a3958292a1a981a381a081908140818031
private theorem box17503_9_gram973_checked : box17503_9_gram973.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram971_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram973_run (by decide +kernel)

def box17503_9_gram971 : Tree 11 := .split 22 0x9276a28572a182a0a28582a021303210a28582a021303210a2859184904184a082a021a8a2859184408184a0 1 8 (76568496231627) box17503_9_gram972 box17503_9_gram973
private theorem box17503_9_gram971_checked : box17503_9_gram971.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram970_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram971_run box17503_9_gram971_left_eq box17503_9_gram971_right_eq box17503_9_gram972_checked box17503_9_gram973_checked

private def box17503_9_gram974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram970_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_9_gram974_run0 : Option (Grid 11) := box17503_9_gram974_run0Rows.map Grid.ofRows
private theorem box17503_9_gram974_run0_eq : (box17503_9_gram970_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_9_gram974_run0 := by decide +kernel

private theorem box17503_9_gram974_run : box17503_9_gram970_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_9_gram974_run0 :=
  box17503_9_gram974_run0_eq

def box17503_9_gram974 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_9_gram974_checked : box17503_9_gram974.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram970_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram974_run (by decide +kernel)

def box17503_9_gram970 : Tree 11 := .split 14 0x82a1a28582a12130321021a0a21040a1a081a04140814031438184a1 8 10 (-72774703502951) box17503_9_gram971 box17503_9_gram974
private theorem box17503_9_gram970_checked : box17503_9_gram970.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram969_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram970_run box17503_9_gram970_left_eq box17503_9_gram970_right_eq box17503_9_gram971_checked box17503_9_gram974_checked

private def box17503_9_gram975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram969_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_9_gram975_run0 : Option (Grid 11) := box17503_9_gram975_run0Rows.map Grid.ofRows
private theorem box17503_9_gram975_run0_eq : (box17503_9_gram969_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_9_gram975_run0 := by decide +kernel

private theorem box17503_9_gram975_run : box17503_9_gram969_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_9_gram975_run0 :=
  box17503_9_gram975_run0_eq

private def box17503_9_gram975_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram975_run0 0 0 8 10 (-72774703502951) false).map Grid.toRows)
private def box17503_9_gram975_left : Option (Grid 11) := box17503_9_gram975_leftRows.map Grid.ofRows
private theorem box17503_9_gram975_left_eq : splitChild? row17503Orientation.signs box17503_9_gram975_run0 0 0 8 10 (-72774703502951) false = box17503_9_gram975_left := by decide +kernel

private def box17503_9_gram975_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram975_run0 0 0 8 10 (-72774703502951) true).map Grid.toRows)
private def box17503_9_gram975_right : Option (Grid 11) := box17503_9_gram975_rightRows.map Grid.ofRows
private theorem box17503_9_gram975_right_eq : splitChild? row17503Orientation.signs box17503_9_gram975_run0 0 0 8 10 (-72774703502951) true = box17503_9_gram975_right := by decide +kernel

private theorem box17503_9_gram976_run : box17503_9_gram975_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram975_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram975_left

private def box17503_9_gram976_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram975_left 0 0 1 8 (76568496231627) false).map Grid.toRows)
private def box17503_9_gram976_left : Option (Grid 11) := box17503_9_gram976_leftRows.map Grid.ofRows
private theorem box17503_9_gram976_left_eq : splitChild? row17503Orientation.signs box17503_9_gram975_left 0 0 1 8 (76568496231627) false = box17503_9_gram976_left := by decide +kernel

private def box17503_9_gram976_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram975_left 0 0 1 8 (76568496231627) true).map Grid.toRows)
private def box17503_9_gram976_right : Option (Grid 11) := box17503_9_gram976_rightRows.map Grid.ofRows
private theorem box17503_9_gram976_right_eq : splitChild? row17503Orientation.signs box17503_9_gram975_left 0 0 1 8 (76568496231627) true = box17503_9_gram976_right := by decide +kernel

private def box17503_9_gram977_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram976_left.bind (run row17503Orientation.signs 8 0x9052928190818041923121a09580a2859384918490844081a041904184a082a032a0a180a250a310431050a850a240a1a0818031))).map Grid.toRows)
private def box17503_9_gram977_run0 : Option (Grid 11) := box17503_9_gram977_run0Rows.map Grid.ofRows
private theorem box17503_9_gram977_run0_eq : (box17503_9_gram976_left.bind (run row17503Orientation.signs 8 0x9052928190818041923121a09580a2859384918490844081a041904184a082a032a0a180a250a310431050a850a240a1a0818031)) = box17503_9_gram977_run0 := by decide +kernel

private def box17503_9_gram977_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram977_run0.bind (run row17503Orientation.signs 8 0x9052928190818041923121a09580a2859384918490844081a041904184a082a032a0a180))).map Grid.toRows)
private def box17503_9_gram977_run8 : Option (Grid 11) := box17503_9_gram977_run8Rows.map Grid.ofRows
private theorem box17503_9_gram977_run8_eq : (box17503_9_gram977_run0.bind (run row17503Orientation.signs 8 0x9052928190818041923121a09580a2859384918490844081a041904184a082a032a0a180)) = box17503_9_gram977_run8 := by decide +kernel

private def box17503_9_gram977_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram977_run8.bind (run row17503Orientation.signs 8 0x9052928190818041923121a09580a28593849184))).map Grid.toRows)
private def box17503_9_gram977_run16 : Option (Grid 11) := box17503_9_gram977_run16Rows.map Grid.ofRows
private theorem box17503_9_gram977_run16_eq : (box17503_9_gram977_run8.bind (run row17503Orientation.signs 8 0x9052928190818041923121a09580a28593849184)) = box17503_9_gram977_run16 := by decide +kernel

private def box17503_9_gram977_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram977_run16.bind (run row17503Orientation.signs 2 0x90529281))).map Grid.toRows)
private def box17503_9_gram977_run24 : Option (Grid 11) := box17503_9_gram977_run24Rows.map Grid.ofRows
private theorem box17503_9_gram977_run24_eq : (box17503_9_gram977_run16.bind (run row17503Orientation.signs 2 0x90529281)) = box17503_9_gram977_run24 := by decide +kernel

private theorem box17503_9_gram977_run : box17503_9_gram976_left.bind (run row17503Orientation.signs 26 0x9052928190818041923121a09580a2859384918490844081a041904184a082a032a0a180a250a310431050a850a240a1a0818031) = box17503_9_gram977_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x9052928190818041923121a09580a2859384918490844081a041904184a082a032a0a180a250a310431050a850a240a1a0818031 box17503_9_gram977_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x9052928190818041923121a09580a2859384918490844081a041904184a082a032a0a180 box17503_9_gram977_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x9052928190818041923121a09580a28593849184 box17503_9_gram977_run16_eq (box17503_9_gram977_run24_eq)))

def box17503_9_gram977 : Tree 11 := .close 26 0x9052928190818041923121a09580a2859384918490844081a041904184a082a032a0a180a250a310431050a850a240a1a0818031
private theorem box17503_9_gram977_checked : box17503_9_gram977.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram976_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram977_run (by decide +kernel)

private def box17503_9_gram978_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram976_right.bind (run row17503Orientation.signs 8 0x93814381408184a043109184408184a04081904184a0a08140818031))).map Grid.toRows)
private def box17503_9_gram978_run0 : Option (Grid 11) := box17503_9_gram978_run0Rows.map Grid.ofRows
private theorem box17503_9_gram978_run0_eq : (box17503_9_gram976_right.bind (run row17503Orientation.signs 8 0x93814381408184a043109184408184a04081904184a0a08140818031)) = box17503_9_gram978_run0 := by decide +kernel

private def box17503_9_gram978_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram978_run0.bind (run row17503Orientation.signs 6 0x93814381408184a043109184))).map Grid.toRows)
private def box17503_9_gram978_run8 : Option (Grid 11) := box17503_9_gram978_run8Rows.map Grid.ofRows
private theorem box17503_9_gram978_run8_eq : (box17503_9_gram978_run0.bind (run row17503Orientation.signs 6 0x93814381408184a043109184)) = box17503_9_gram978_run8 := by decide +kernel

private theorem box17503_9_gram978_run : box17503_9_gram976_right.bind (run row17503Orientation.signs 14 0x93814381408184a043109184408184a04081904184a0a08140818031) = box17503_9_gram978_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x93814381408184a043109184408184a04081904184a0a08140818031 box17503_9_gram978_run0_eq (box17503_9_gram978_run8_eq)

private def box17503_9_gram978_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram978_run8 0 0 1 10 (135645544046627) false).map Grid.toRows)
private def box17503_9_gram978_left : Option (Grid 11) := box17503_9_gram978_leftRows.map Grid.ofRows
private theorem box17503_9_gram978_left_eq : splitChild? row17503Orientation.signs box17503_9_gram978_run8 0 0 1 10 (135645544046627) false = box17503_9_gram978_left := by decide +kernel

private def box17503_9_gram978_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram978_run8 0 0 1 10 (135645544046627) true).map Grid.toRows)
private def box17503_9_gram978_right : Option (Grid 11) := box17503_9_gram978_rightRows.map Grid.ofRows
private theorem box17503_9_gram978_right_eq : splitChild? row17503Orientation.signs box17503_9_gram978_run8 0 0 1 10 (135645544046627) true = box17503_9_gram978_right := by decide +kernel

private def box17503_9_gram979_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram978_left.bind (run row17503Orientation.signs 8 0x9052923132a021a09580a285908484a082a0a25050a850a2a381a081))).map Grid.toRows)
private def box17503_9_gram979_run0 : Option (Grid 11) := box17503_9_gram979_run0Rows.map Grid.ofRows
private theorem box17503_9_gram979_run0_eq : (box17503_9_gram978_left.bind (run row17503Orientation.signs 8 0x9052923132a021a09580a285908484a082a0a25050a850a2a381a081)) = box17503_9_gram979_run0 := by decide +kernel

private def box17503_9_gram979_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram979_run0.bind (run row17503Orientation.signs 6 0x9052923132a021a09580a285))).map Grid.toRows)
private def box17503_9_gram979_run8 : Option (Grid 11) := box17503_9_gram979_run8Rows.map Grid.ofRows
private theorem box17503_9_gram979_run8_eq : (box17503_9_gram979_run0.bind (run row17503Orientation.signs 6 0x9052923132a021a09580a285)) = box17503_9_gram979_run8 := by decide +kernel

private theorem box17503_9_gram979_run : box17503_9_gram978_left.bind (run row17503Orientation.signs 14 0x9052923132a021a09580a285908484a082a0a25050a850a2a381a081) = box17503_9_gram979_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x9052923132a021a09580a285908484a082a0a25050a850a2a381a081 box17503_9_gram979_run0_eq (box17503_9_gram979_run8_eq)

def box17503_9_gram979 : Tree 11 := .close 14 0x9052923132a021a09580a285908484a082a0a25050a850a2a381a081
private theorem box17503_9_gram979_checked : box17503_9_gram979.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram978_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram979_run (by decide +kernel)

private def box17503_9_gram980_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram978_right.bind (run row17503Orientation.signs 8 0x5092958290529081923182a032a021a09580a28591849084408184a082a0a25050a8a341a041))).map Grid.toRows)
private def box17503_9_gram980_run0 : Option (Grid 11) := box17503_9_gram980_run0Rows.map Grid.ofRows
private theorem box17503_9_gram980_run0_eq : (box17503_9_gram978_right.bind (run row17503Orientation.signs 8 0x5092958290529081923182a032a021a09580a28591849084408184a082a0a25050a8a341a041)) = box17503_9_gram980_run0 := by decide +kernel

private def box17503_9_gram980_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram980_run0.bind (run row17503Orientation.signs 8 0x5092958290529081923182a032a021a09580a2859184))).map Grid.toRows)
private def box17503_9_gram980_run8 : Option (Grid 11) := box17503_9_gram980_run8Rows.map Grid.ofRows
private theorem box17503_9_gram980_run8_eq : (box17503_9_gram980_run0.bind (run row17503Orientation.signs 8 0x5092958290529081923182a032a021a09580a2859184)) = box17503_9_gram980_run8 := by decide +kernel

private def box17503_9_gram980_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram980_run8.bind (run row17503Orientation.signs 3 0x509295829052))).map Grid.toRows)
private def box17503_9_gram980_run16 : Option (Grid 11) := box17503_9_gram980_run16Rows.map Grid.ofRows
private theorem box17503_9_gram980_run16_eq : (box17503_9_gram980_run8.bind (run row17503Orientation.signs 3 0x509295829052)) = box17503_9_gram980_run16 := by decide +kernel

private theorem box17503_9_gram980_run : box17503_9_gram978_right.bind (run row17503Orientation.signs 19 0x5092958290529081923182a032a021a09580a28591849084408184a082a0a25050a8a341a041) = box17503_9_gram980_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x5092958290529081923182a032a021a09580a28591849084408184a082a0a25050a8a341a041 box17503_9_gram980_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x5092958290529081923182a032a021a09580a2859184 box17503_9_gram980_run8_eq (box17503_9_gram980_run16_eq))

def box17503_9_gram980 : Tree 11 := .close 19 0x5092958290529081923182a032a021a09580a28591849084408184a082a0a25050a8a341a041
private theorem box17503_9_gram980_checked : box17503_9_gram980.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram978_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram980_run (by decide +kernel)

def box17503_9_gram978 : Tree 11 := .split 14 0x93814381408184a043109184408184a04081904184a0a08140818031 1 10 (135645544046627) box17503_9_gram979 box17503_9_gram980
private theorem box17503_9_gram978_checked : box17503_9_gram978.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram976_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram978_run box17503_9_gram978_left_eq box17503_9_gram978_right_eq box17503_9_gram979_checked box17503_9_gram980_checked

def box17503_9_gram976 : Tree 11 := .split 0 0x0 1 8 (76568496231627) box17503_9_gram977 box17503_9_gram978
private theorem box17503_9_gram976_checked : box17503_9_gram976.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram975_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram976_run box17503_9_gram976_left_eq box17503_9_gram976_right_eq box17503_9_gram977_checked box17503_9_gram978_checked

private def box17503_9_gram981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram975_right.bind (run row17503Orientation.signs 8 0x8094905280419231403184a0958021304310321021a850a8a28593849184908443818041403184a082a04310a28582a1904180314031a25021304310321050a8438184a081a021a040a1a081))).map Grid.toRows)
private def box17503_9_gram981_run0 : Option (Grid 11) := box17503_9_gram981_run0Rows.map Grid.ofRows
private theorem box17503_9_gram981_run0_eq : (box17503_9_gram975_right.bind (run row17503Orientation.signs 8 0x8094905280419231403184a0958021304310321021a850a8a28593849184908443818041403184a082a04310a28582a1904180314031a25021304310321050a8438184a081a021a040a1a081)) = box17503_9_gram981_run0 := by decide +kernel

private def box17503_9_gram981_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram981_run0.bind (run row17503Orientation.signs 8 0x8094905280419231403184a0958021304310321021a850a8a28593849184908443818041403184a082a04310a28582a1904180314031a25021304310))).map Grid.toRows)
private def box17503_9_gram981_run8 : Option (Grid 11) := box17503_9_gram981_run8Rows.map Grid.ofRows
private theorem box17503_9_gram981_run8_eq : (box17503_9_gram981_run0.bind (run row17503Orientation.signs 8 0x8094905280419231403184a0958021304310321021a850a8a28593849184908443818041403184a082a04310a28582a1904180314031a25021304310)) = box17503_9_gram981_run8 := by decide +kernel

private def box17503_9_gram981_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram981_run8.bind (run row17503Orientation.signs 8 0x8094905280419231403184a0958021304310321021a850a8a28593849184908443818041403184a082a04310))).map Grid.toRows)
private def box17503_9_gram981_run16 : Option (Grid 11) := box17503_9_gram981_run16Rows.map Grid.ofRows
private theorem box17503_9_gram981_run16_eq : (box17503_9_gram981_run8.bind (run row17503Orientation.signs 8 0x8094905280419231403184a0958021304310321021a850a8a28593849184908443818041403184a082a04310)) = box17503_9_gram981_run16 := by decide +kernel

private def box17503_9_gram981_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram981_run16.bind (run row17503Orientation.signs 8 0x8094905280419231403184a0958021304310321021a850a8a2859384))).map Grid.toRows)
private def box17503_9_gram981_run24 : Option (Grid 11) := box17503_9_gram981_run24Rows.map Grid.ofRows
private theorem box17503_9_gram981_run24_eq : (box17503_9_gram981_run16.bind (run row17503Orientation.signs 8 0x8094905280419231403184a0958021304310321021a850a8a2859384)) = box17503_9_gram981_run24 := by decide +kernel

private def box17503_9_gram981_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram981_run24.bind (run row17503Orientation.signs 6 0x8094905280419231403184a0))).map Grid.toRows)
private def box17503_9_gram981_run32 : Option (Grid 11) := box17503_9_gram981_run32Rows.map Grid.ofRows
private theorem box17503_9_gram981_run32_eq : (box17503_9_gram981_run24.bind (run row17503Orientation.signs 6 0x8094905280419231403184a0)) = box17503_9_gram981_run32 := by decide +kernel

private theorem box17503_9_gram981_run : box17503_9_gram975_right.bind (run row17503Orientation.signs 38 0x8094905280419231403184a0958021304310321021a850a8a28593849184908443818041403184a082a04310a28582a1904180314031a25021304310321050a8438184a081a021a040a1a081) = box17503_9_gram981_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x8094905280419231403184a0958021304310321021a850a8a28593849184908443818041403184a082a04310a28582a1904180314031a25021304310321050a8438184a081a021a040a1a081 box17503_9_gram981_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x8094905280419231403184a0958021304310321021a850a8a28593849184908443818041403184a082a04310a28582a1904180314031a25021304310 box17503_9_gram981_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x8094905280419231403184a0958021304310321021a850a8a28593849184908443818041403184a082a04310 box17503_9_gram981_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x8094905280419231403184a0958021304310321021a850a8a2859384 box17503_9_gram981_run24_eq (box17503_9_gram981_run32_eq))))

def box17503_9_gram981 : Tree 11 := .close 38 0x8094905280419231403184a0958021304310321021a850a8a28593849184908443818041403184a082a04310a28582a1904180314031a25021304310321050a8438184a081a021a040a1a081
private theorem box17503_9_gram981_checked : box17503_9_gram981.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram975_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram981_run (by decide +kernel)

def box17503_9_gram975 : Tree 11 := .split 1 0xa041 8 10 (-72774703502951) box17503_9_gram976 box17503_9_gram981
private theorem box17503_9_gram975_checked : box17503_9_gram975.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram969_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram975_run box17503_9_gram975_left_eq box17503_9_gram975_right_eq box17503_9_gram976_checked box17503_9_gram981_checked

def box17503_9_gram969 : Tree 11 := .split 1 0x8031 1 10 (123071375937892) box17503_9_gram970 box17503_9_gram975
private theorem box17503_9_gram969_checked : box17503_9_gram969.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram967_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram969_run box17503_9_gram969_left_eq box17503_9_gram969_right_eq box17503_9_gram970_checked box17503_9_gram975_checked

def box17503_9_gram967 : Tree 11 := .split 0 0x0 1 8 (52178918559892) box17503_9_gram968 box17503_9_gram969
private theorem box17503_9_gram967_checked : box17503_9_gram967.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram966_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram967_run box17503_9_gram967_left_eq box17503_9_gram967_right_eq box17503_9_gram968_checked box17503_9_gram969_checked

private def box17503_9_gram982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram966_right.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_9_gram982_run0 : Option (Grid 11) := box17503_9_gram982_run0Rows.map Grid.ofRows
private theorem box17503_9_gram982_run0_eq : (box17503_9_gram966_right.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_9_gram982_run0 := by decide +kernel

private theorem box17503_9_gram982_run : box17503_9_gram966_right.bind (run row17503Orientation.signs 1 0x84a1) = box17503_9_gram982_run0 :=
  box17503_9_gram982_run0_eq

private def box17503_9_gram982_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram982_run0 0 0 1 8 (52178918559892) false).map Grid.toRows)
private def box17503_9_gram982_left : Option (Grid 11) := box17503_9_gram982_leftRows.map Grid.ofRows
private theorem box17503_9_gram982_left_eq : splitChild? row17503Orientation.signs box17503_9_gram982_run0 0 0 1 8 (52178918559892) false = box17503_9_gram982_left := by decide +kernel

private def box17503_9_gram982_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram982_run0 0 0 1 8 (52178918559892) true).map Grid.toRows)
private def box17503_9_gram982_right : Option (Grid 11) := box17503_9_gram982_rightRows.map Grid.ofRows
private theorem box17503_9_gram982_right_eq : splitChild? row17503Orientation.signs box17503_9_gram982_run0 0 0 1 8 (52178918559892) true = box17503_9_gram982_right := by decide +kernel

private def box17503_9_gram983_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram982_left.bind (run row17503Orientation.signs 7 0x8041403184a0431040a14381a081))).map Grid.toRows)
private def box17503_9_gram983_run0 : Option (Grid 11) := box17503_9_gram983_run0Rows.map Grid.ofRows
private theorem box17503_9_gram983_run0_eq : (box17503_9_gram982_left.bind (run row17503Orientation.signs 7 0x8041403184a0431040a14381a081)) = box17503_9_gram983_run0 := by decide +kernel

private theorem box17503_9_gram983_run : box17503_9_gram982_left.bind (run row17503Orientation.signs 7 0x8041403184a0431040a14381a081) = box17503_9_gram983_run0 :=
  box17503_9_gram983_run0_eq

def box17503_9_gram983 : Tree 11 := .close 7 0x8041403184a0431040a14381a081
private theorem box17503_9_gram983_checked : box17503_9_gram983.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram982_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram983_run (by decide +kernel)

private def box17503_9_gram984_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram982_right.bind (run row17503Orientation.signs 8 0x93212130321021989184814382a143818431923184a021a0a18021304310a210321091a493844381a0418431403184a021a0a180213043103210a0418041403184a021a0a1804310a9814381a041403184a0a180431091844381a041403184a0a18043104381a041403184a0a180431040a14381a081a08384a18031))).map Grid.toRows)
private def box17503_9_gram984_run0 : Option (Grid 11) := box17503_9_gram984_run0Rows.map Grid.ofRows
private theorem box17503_9_gram984_run0_eq : (box17503_9_gram982_right.bind (run row17503Orientation.signs 8 0x93212130321021989184814382a143818431923184a021a0a18021304310a210321091a493844381a0418431403184a021a0a180213043103210a0418041403184a021a0a1804310a9814381a041403184a0a180431091844381a041403184a0a18043104381a041403184a0a180431040a14381a081a08384a18031)) = box17503_9_gram984_run0 := by decide +kernel

private def box17503_9_gram984_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram984_run0.bind (run row17503Orientation.signs 8 0x93212130321021989184814382a143818431923184a021a0a18021304310a210321091a493844381a0418431403184a021a0a180213043103210a0418041403184a021a0a1804310a9814381a041403184a0a180431091844381a041403184a0a18043104381a041403184a0))).map Grid.toRows)
private def box17503_9_gram984_run8 : Option (Grid 11) := box17503_9_gram984_run8Rows.map Grid.ofRows
private theorem box17503_9_gram984_run8_eq : (box17503_9_gram984_run0.bind (run row17503Orientation.signs 8 0x93212130321021989184814382a143818431923184a021a0a18021304310a210321091a493844381a0418431403184a021a0a180213043103210a0418041403184a021a0a1804310a9814381a041403184a0a180431091844381a041403184a0a18043104381a041403184a0)) = box17503_9_gram984_run8 := by decide +kernel

private def box17503_9_gram984_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram984_run8.bind (run row17503Orientation.signs 8 0x93212130321021989184814382a143818431923184a021a0a18021304310a210321091a493844381a0418431403184a021a0a180213043103210a0418041403184a021a0a1804310a9814381a041403184a0a180431091844381a041))).map Grid.toRows)
private def box17503_9_gram984_run16 : Option (Grid 11) := box17503_9_gram984_run16Rows.map Grid.ofRows
private theorem box17503_9_gram984_run16_eq : (box17503_9_gram984_run8.bind (run row17503Orientation.signs 8 0x93212130321021989184814382a143818431923184a021a0a18021304310a210321091a493844381a0418431403184a021a0a180213043103210a0418041403184a021a0a1804310a9814381a041403184a0a180431091844381a041)) = box17503_9_gram984_run16 := by decide +kernel

private def box17503_9_gram984_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram984_run16.bind (run row17503Orientation.signs 8 0x93212130321021989184814382a143818431923184a021a0a18021304310a210321091a493844381a0418431403184a021a0a180213043103210a0418041403184a021a0a1804310a9814381))).map Grid.toRows)
private def box17503_9_gram984_run24 : Option (Grid 11) := box17503_9_gram984_run24Rows.map Grid.ofRows
private theorem box17503_9_gram984_run24_eq : (box17503_9_gram984_run16.bind (run row17503Orientation.signs 8 0x93212130321021989184814382a143818431923184a021a0a18021304310a210321091a493844381a0418431403184a021a0a180213043103210a0418041403184a021a0a1804310a9814381)) = box17503_9_gram984_run24 := by decide +kernel

private def box17503_9_gram984_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram984_run24.bind (run row17503Orientation.signs 8 0x93212130321021989184814382a143818431923184a021a0a18021304310a210321091a493844381a0418431403184a021a0a180213043103210a041))).map Grid.toRows)
private def box17503_9_gram984_run32 : Option (Grid 11) := box17503_9_gram984_run32Rows.map Grid.ofRows
private theorem box17503_9_gram984_run32_eq : (box17503_9_gram984_run24.bind (run row17503Orientation.signs 8 0x93212130321021989184814382a143818431923184a021a0a18021304310a210321091a493844381a0418431403184a021a0a180213043103210a041)) = box17503_9_gram984_run32 := by decide +kernel

private def box17503_9_gram984_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram984_run32.bind (run row17503Orientation.signs 8 0x93212130321021989184814382a143818431923184a021a0a18021304310a210321091a493844381a0418431))).map Grid.toRows)
private def box17503_9_gram984_run40 : Option (Grid 11) := box17503_9_gram984_run40Rows.map Grid.ofRows
private theorem box17503_9_gram984_run40_eq : (box17503_9_gram984_run32.bind (run row17503Orientation.signs 8 0x93212130321021989184814382a143818431923184a021a0a18021304310a210321091a493844381a0418431)) = box17503_9_gram984_run40 := by decide +kernel

private def box17503_9_gram984_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram984_run40.bind (run row17503Orientation.signs 8 0x93212130321021989184814382a143818431923184a021a0a1802130))).map Grid.toRows)
private def box17503_9_gram984_run48 : Option (Grid 11) := box17503_9_gram984_run48Rows.map Grid.ofRows
private theorem box17503_9_gram984_run48_eq : (box17503_9_gram984_run40.bind (run row17503Orientation.signs 8 0x93212130321021989184814382a143818431923184a021a0a1802130)) = box17503_9_gram984_run48 := by decide +kernel

private def box17503_9_gram984_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram984_run48.bind (run row17503Orientation.signs 6 0x932121303210219891848143))).map Grid.toRows)
private def box17503_9_gram984_run56 : Option (Grid 11) := box17503_9_gram984_run56Rows.map Grid.ofRows
private theorem box17503_9_gram984_run56_eq : (box17503_9_gram984_run48.bind (run row17503Orientation.signs 6 0x932121303210219891848143)) = box17503_9_gram984_run56 := by decide +kernel

private theorem box17503_9_gram984_run : box17503_9_gram982_right.bind (run row17503Orientation.signs 62 0x93212130321021989184814382a143818431923184a021a0a18021304310a210321091a493844381a0418431403184a021a0a180213043103210a0418041403184a021a0a1804310a9814381a041403184a0a180431091844381a041403184a0a18043104381a041403184a0a180431040a14381a081a08384a18031) = box17503_9_gram984_run56 :=
  run_from_eq row17503Orientation.signs 8 54 0x93212130321021989184814382a143818431923184a021a0a18021304310a210321091a493844381a0418431403184a021a0a180213043103210a0418041403184a021a0a1804310a9814381a041403184a0a180431091844381a041403184a0a18043104381a041403184a0a180431040a14381a081a08384a18031 box17503_9_gram984_run0_eq (run_from_eq row17503Orientation.signs 8 46 0x93212130321021989184814382a143818431923184a021a0a18021304310a210321091a493844381a0418431403184a021a0a180213043103210a0418041403184a021a0a1804310a9814381a041403184a0a180431091844381a041403184a0a18043104381a041403184a0 box17503_9_gram984_run8_eq (run_from_eq row17503Orientation.signs 8 38 0x93212130321021989184814382a143818431923184a021a0a18021304310a210321091a493844381a0418431403184a021a0a180213043103210a0418041403184a021a0a1804310a9814381a041403184a0a180431091844381a041 box17503_9_gram984_run16_eq (run_from_eq row17503Orientation.signs 8 30 0x93212130321021989184814382a143818431923184a021a0a18021304310a210321091a493844381a0418431403184a021a0a180213043103210a0418041403184a021a0a1804310a9814381 box17503_9_gram984_run24_eq (run_from_eq row17503Orientation.signs 8 22 0x93212130321021989184814382a143818431923184a021a0a18021304310a210321091a493844381a0418431403184a021a0a180213043103210a041 box17503_9_gram984_run32_eq (run_from_eq row17503Orientation.signs 8 14 0x93212130321021989184814382a143818431923184a021a0a18021304310a210321091a493844381a0418431 box17503_9_gram984_run40_eq (run_from_eq row17503Orientation.signs 8 6 0x93212130321021989184814382a143818431923184a021a0a1802130 box17503_9_gram984_run48_eq (box17503_9_gram984_run56_eq)))))))

def box17503_9_gram984 : Tree 11 := .close 62 0x93212130321021989184814382a143818431923184a021a0a18021304310a210321091a493844381a0418431403184a021a0a180213043103210a0418041403184a021a0a1804310a9814381a041403184a0a180431091844381a041403184a0a18043104381a041403184a0a180431040a14381a081a08384a18031
private theorem box17503_9_gram984_checked : box17503_9_gram984.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram982_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram984_run (by decide +kernel)

def box17503_9_gram982 : Tree 11 := .split 1 0x84a1 1 8 (52178918559892) box17503_9_gram983 box17503_9_gram984
private theorem box17503_9_gram982_checked : box17503_9_gram982.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram966_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram982_run box17503_9_gram982_left_eq box17503_9_gram982_right_eq box17503_9_gram983_checked box17503_9_gram984_checked

def box17503_9_gram966 : Tree 11 := .split 0 0x0 8 10 (-47626367285480) box17503_9_gram967 box17503_9_gram982
theorem box17503_9_gram966_checked : box17503_9_gram966.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram965_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram966_run box17503_9_gram966_left_eq box17503_9_gram966_right_eq box17503_9_gram967_checked box17503_9_gram982_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
