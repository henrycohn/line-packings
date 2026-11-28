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
private def box17503_7_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram830_left.bind (run row17503Orientation.signs 1 0x8731))).map Grid.toRows)
private def box17503_7_gram831_run0 : Option (Grid 11) := box17503_7_gram831_run0Rows.map Grid.ofRows
private theorem box17503_7_gram831_run0_eq : (box17503_7_gram830_left.bind (run row17503Orientation.signs 1 0x8731)) = box17503_7_gram831_run0 := by decide +kernel

private theorem box17503_7_gram831_run : box17503_7_gram830_left.bind (run row17503Orientation.signs 1 0x8731) = box17503_7_gram831_run0 :=
  box17503_7_gram831_run0_eq

private def box17503_7_gram831_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram831_run0 0 0 1 10 (146971197012409) false).map Grid.toRows)
private def box17503_7_gram831_left : Option (Grid 11) := box17503_7_gram831_leftRows.map Grid.ofRows
private theorem box17503_7_gram831_left_eq : splitChild? row17503Orientation.signs box17503_7_gram831_run0 0 0 1 10 (146971197012409) false = box17503_7_gram831_left := by decide +kernel

private def box17503_7_gram831_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram831_run0 0 0 1 10 (146971197012409) true).map Grid.toRows)
private def box17503_7_gram831_right : Option (Grid 11) := box17503_7_gram831_rightRows.map Grid.ofRows
private theorem box17503_7_gram831_right_eq : splitChild? row17503Orientation.signs box17503_7_gram831_run0 0 0 1 10 (146971197012409) true = box17503_7_gram831_right := by decide +kernel

private theorem box17503_7_gram832_run : box17503_7_gram831_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram831_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram831_left

private def box17503_7_gram832_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram831_left 0 0 8 10 (-45600282120600) false).map Grid.toRows)
private def box17503_7_gram832_left : Option (Grid 11) := box17503_7_gram832_leftRows.map Grid.ofRows
private theorem box17503_7_gram832_left_eq : splitChild? row17503Orientation.signs box17503_7_gram831_left 0 0 8 10 (-45600282120600) false = box17503_7_gram832_left := by decide +kernel

private def box17503_7_gram832_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram831_left 0 0 8 10 (-45600282120600) true).map Grid.toRows)
private def box17503_7_gram832_right : Option (Grid 11) := box17503_7_gram832_rightRows.map Grid.ofRows
private theorem box17503_7_gram832_right_eq : splitChild? row17503Orientation.signs box17503_7_gram831_left 0 0 8 10 (-45600282120600) true = box17503_7_gram832_right := by decide +kernel

private theorem box17503_7_gram833_run : box17503_7_gram832_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram832_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram832_left

private def box17503_7_gram833_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram832_left 0 0 1 8 (50300022876450) false).map Grid.toRows)
private def box17503_7_gram833_left : Option (Grid 11) := box17503_7_gram833_leftRows.map Grid.ofRows
private theorem box17503_7_gram833_left_eq : splitChild? row17503Orientation.signs box17503_7_gram832_left 0 0 1 8 (50300022876450) false = box17503_7_gram833_left := by decide +kernel

private def box17503_7_gram833_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram832_left 0 0 1 8 (50300022876450) true).map Grid.toRows)
private def box17503_7_gram833_right : Option (Grid 11) := box17503_7_gram833_rightRows.map Grid.ofRows
private theorem box17503_7_gram833_right_eq : splitChild? row17503Orientation.signs box17503_7_gram832_left 0 0 1 8 (50300022876450) true = box17503_7_gram833_right := by decide +kernel

private def box17503_7_gram834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram833_left.bind (run row17503Orientation.signs 8 0x8041403184a04381a041403184a0a18043104381a081a071403184a143817081))).map Grid.toRows)
private def box17503_7_gram834_run0 : Option (Grid 11) := box17503_7_gram834_run0Rows.map Grid.ofRows
private theorem box17503_7_gram834_run0_eq : (box17503_7_gram833_left.bind (run row17503Orientation.signs 8 0x8041403184a04381a041403184a0a18043104381a081a071403184a143817081)) = box17503_7_gram834_run0 := by decide +kernel

private def box17503_7_gram834_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram834_run0.bind (run row17503Orientation.signs 8 0x8041403184a04381a041403184a0a180))).map Grid.toRows)
private def box17503_7_gram834_run8 : Option (Grid 11) := box17503_7_gram834_run8Rows.map Grid.ofRows
private theorem box17503_7_gram834_run8_eq : (box17503_7_gram834_run0.bind (run row17503Orientation.signs 8 0x8041403184a04381a041403184a0a180)) = box17503_7_gram834_run8 := by decide +kernel

private theorem box17503_7_gram834_run : box17503_7_gram833_left.bind (run row17503Orientation.signs 16 0x8041403184a04381a041403184a0a18043104381a081a071403184a143817081) = box17503_7_gram834_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x8041403184a04381a041403184a0a18043104381a081a071403184a143817081 box17503_7_gram834_run0_eq (box17503_7_gram834_run8_eq)

def box17503_7_gram834 : Tree 11 := .close 16 0x8041403184a04381a041403184a0a18043104381a081a071403184a143817081
private theorem box17503_7_gram834_checked : box17503_7_gram834.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram833_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram834_run (by decide +kernel)

private def box17503_7_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram833_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_7_gram835_run0 : Option (Grid 11) := box17503_7_gram835_run0Rows.map Grid.ofRows
private theorem box17503_7_gram835_run0_eq : (box17503_7_gram833_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_7_gram835_run0 := by decide +kernel

private theorem box17503_7_gram835_run : box17503_7_gram833_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_7_gram835_run0 :=
  box17503_7_gram835_run0_eq

private def box17503_7_gram835_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram835_run0 0 0 1 10 (121628468289456) false).map Grid.toRows)
private def box17503_7_gram835_left : Option (Grid 11) := box17503_7_gram835_leftRows.map Grid.ofRows
private theorem box17503_7_gram835_left_eq : splitChild? row17503Orientation.signs box17503_7_gram835_run0 0 0 1 10 (121628468289456) false = box17503_7_gram835_left := by decide +kernel

private def box17503_7_gram835_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram835_run0 0 0 1 10 (121628468289456) true).map Grid.toRows)
private def box17503_7_gram835_right : Option (Grid 11) := box17503_7_gram835_rightRows.map Grid.ofRows
private theorem box17503_7_gram835_right_eq : splitChild? row17503Orientation.signs box17503_7_gram835_run0 0 0 1 10 (121628468289456) true = box17503_7_gram835_right := by decide +kernel

private def box17503_7_gram836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram835_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a021303210a28582a0a28582a021a8a28582a0a28582a1a28582a12130321021a0a21040a1a081a04140814031438184a1))).map Grid.toRows)
private def box17503_7_gram836_run0 : Option (Grid 11) := box17503_7_gram836_run0Rows.map Grid.ofRows
private theorem box17503_7_gram836_run0_eq : (box17503_7_gram835_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a021303210a28582a0a28582a021a8a28582a0a28582a1a28582a12130321021a0a21040a1a081a04140814031438184a1)) = box17503_7_gram836_run0 := by decide +kernel

private def box17503_7_gram836_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram836_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a021303210a28582a0a28582a021a8a28582a0a28582a1a28582a12130321021a0))).map Grid.toRows)
private def box17503_7_gram836_run8 : Option (Grid 11) := box17503_7_gram836_run8Rows.map Grid.ofRows
private theorem box17503_7_gram836_run8_eq : (box17503_7_gram836_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a021303210a28582a0a28582a021a8a28582a0a28582a1a28582a12130321021a0)) = box17503_7_gram836_run8 := by decide +kernel

private def box17503_7_gram836_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram836_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a021303210a28582a0a28582a021a8a285))).map Grid.toRows)
private def box17503_7_gram836_run16 : Option (Grid 11) := box17503_7_gram836_run16Rows.map Grid.ofRows
private theorem box17503_7_gram836_run16_eq : (box17503_7_gram836_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a021303210a28582a0a28582a021a8a285)) = box17503_7_gram836_run16 := by decide +kernel

private def box17503_7_gram836_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram836_run16.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_7_gram836_run24 : Option (Grid 11) := box17503_7_gram836_run24Rows.map Grid.ofRows
private theorem box17503_7_gram836_run24_eq : (box17503_7_gram836_run16.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_7_gram836_run24 := by decide +kernel

private theorem box17503_7_gram836_run : box17503_7_gram835_left.bind (run row17503Orientation.signs 28 0xa28582a0a28582a021303210a28582a0a28582a021a8a28582a0a28582a1a28582a12130321021a0a21040a1a081a04140814031438184a1) = box17503_7_gram836_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa28582a0a28582a021303210a28582a0a28582a021a8a28582a0a28582a1a28582a12130321021a0a21040a1a081a04140814031438184a1 box17503_7_gram836_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa28582a0a28582a021303210a28582a0a28582a021a8a28582a0a28582a1a28582a12130321021a0 box17503_7_gram836_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a021303210a28582a0a28582a021a8a285 box17503_7_gram836_run16_eq (box17503_7_gram836_run24_eq)))

private def box17503_7_gram836_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram836_run24 0 0 8 10 (-70943010843553) false).map Grid.toRows)
private def box17503_7_gram836_left : Option (Grid 11) := box17503_7_gram836_leftRows.map Grid.ofRows
private theorem box17503_7_gram836_left_eq : splitChild? row17503Orientation.signs box17503_7_gram836_run24 0 0 8 10 (-70943010843553) false = box17503_7_gram836_left := by decide +kernel

private def box17503_7_gram836_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram836_run24 0 0 8 10 (-70943010843553) true).map Grid.toRows)
private def box17503_7_gram836_right : Option (Grid 11) := box17503_7_gram836_rightRows.map Grid.ofRows
private theorem box17503_7_gram836_right_eq : splitChild? row17503Orientation.signs box17503_7_gram836_run24 0 0 8 10 (-70943010843553) true = box17503_7_gram836_right := by decide +kernel

private def box17503_7_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram836_left.bind (run row17503Orientation.signs 8 0x907697a490a474a26072603272a142a14081a9717231a9212130321070a89276a28591a421a487a2976292a172a1a98182a02130321042989276a28591a492a172a1a98184a082a042a02130321021a8a2859184408184a082a021303210))).map Grid.toRows)
private def box17503_7_gram837_run0 : Option (Grid 11) := box17503_7_gram837_run0Rows.map Grid.ofRows
private theorem box17503_7_gram837_run0_eq : (box17503_7_gram836_left.bind (run row17503Orientation.signs 8 0x907697a490a474a26072603272a142a14081a9717231a9212130321070a89276a28591a421a487a2976292a172a1a98182a02130321042989276a28591a492a172a1a98184a082a042a02130321021a8a2859184408184a082a021303210)) = box17503_7_gram837_run0 := by decide +kernel

private def box17503_7_gram837_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram837_run0.bind (run row17503Orientation.signs 8 0x907697a490a474a26072603272a142a14081a9717231a9212130321070a89276a28591a421a487a2976292a172a1a98182a02130321042989276a28591a492a172a1a98184a082a042a021303210))).map Grid.toRows)
private def box17503_7_gram837_run8 : Option (Grid 11) := box17503_7_gram837_run8Rows.map Grid.ofRows
private theorem box17503_7_gram837_run8_eq : (box17503_7_gram837_run0.bind (run row17503Orientation.signs 8 0x907697a490a474a26072603272a142a14081a9717231a9212130321070a89276a28591a421a487a2976292a172a1a98182a02130321042989276a28591a492a172a1a98184a082a042a021303210)) = box17503_7_gram837_run8 := by decide +kernel

private def box17503_7_gram837_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram837_run8.bind (run row17503Orientation.signs 8 0x907697a490a474a26072603272a142a14081a9717231a9212130321070a89276a28591a421a487a2976292a172a1a98182a02130321042989276a28591a4))).map Grid.toRows)
private def box17503_7_gram837_run16 : Option (Grid 11) := box17503_7_gram837_run16Rows.map Grid.ofRows
private theorem box17503_7_gram837_run16_eq : (box17503_7_gram837_run8.bind (run row17503Orientation.signs 8 0x907697a490a474a26072603272a142a14081a9717231a9212130321070a89276a28591a421a487a2976292a172a1a98182a02130321042989276a28591a4)) = box17503_7_gram837_run16 := by decide +kernel

private def box17503_7_gram837_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram837_run16.bind (run row17503Orientation.signs 8 0x907697a490a474a26072603272a142a14081a9717231a9212130321070a89276a28591a421a487a2976292a172a1))).map Grid.toRows)
private def box17503_7_gram837_run24 : Option (Grid 11) := box17503_7_gram837_run24Rows.map Grid.ofRows
private theorem box17503_7_gram837_run24_eq : (box17503_7_gram837_run16.bind (run row17503Orientation.signs 8 0x907697a490a474a26072603272a142a14081a9717231a9212130321070a89276a28591a421a487a2976292a172a1)) = box17503_7_gram837_run24 := by decide +kernel

private def box17503_7_gram837_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram837_run24.bind (run row17503Orientation.signs 8 0x907697a490a474a26072603272a142a14081a9717231a9212130321070a8))).map Grid.toRows)
private def box17503_7_gram837_run32 : Option (Grid 11) := box17503_7_gram837_run32Rows.map Grid.ofRows
private theorem box17503_7_gram837_run32_eq : (box17503_7_gram837_run24.bind (run row17503Orientation.signs 8 0x907697a490a474a26072603272a142a14081a9717231a9212130321070a8)) = box17503_7_gram837_run32 := by decide +kernel

private def box17503_7_gram837_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram837_run32.bind (run row17503Orientation.signs 7 0x907697a490a474a26072603272a1))).map Grid.toRows)
private def box17503_7_gram837_run40 : Option (Grid 11) := box17503_7_gram837_run40Rows.map Grid.ofRows
private theorem box17503_7_gram837_run40_eq : (box17503_7_gram837_run32.bind (run row17503Orientation.signs 7 0x907697a490a474a26072603272a1)) = box17503_7_gram837_run40 := by decide +kernel

private theorem box17503_7_gram837_run : box17503_7_gram836_left.bind (run row17503Orientation.signs 47 0x907697a490a474a26072603272a142a14081a9717231a9212130321070a89276a28591a421a487a2976292a172a1a98182a02130321042989276a28591a492a172a1a98184a082a042a02130321021a8a2859184408184a082a021303210) = box17503_7_gram837_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x907697a490a474a26072603272a142a14081a9717231a9212130321070a89276a28591a421a487a2976292a172a1a98182a02130321042989276a28591a492a172a1a98184a082a042a02130321021a8a2859184408184a082a021303210 box17503_7_gram837_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x907697a490a474a26072603272a142a14081a9717231a9212130321070a89276a28591a421a487a2976292a172a1a98182a02130321042989276a28591a492a172a1a98184a082a042a021303210 box17503_7_gram837_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x907697a490a474a26072603272a142a14081a9717231a9212130321070a89276a28591a421a487a2976292a172a1a98182a02130321042989276a28591a4 box17503_7_gram837_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x907697a490a474a26072603272a142a14081a9717231a9212130321070a89276a28591a421a487a2976292a172a1 box17503_7_gram837_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x907697a490a474a26072603272a142a14081a9717231a9212130321070a8 box17503_7_gram837_run32_eq (box17503_7_gram837_run40_eq)))))

def box17503_7_gram837 : Tree 11 := .close 47 0x907697a490a474a26072603272a142a14081a9717231a9212130321070a89276a28591a421a487a2976292a172a1a98182a02130321042989276a28591a492a172a1a98184a082a042a02130321021a8a2859184408184a082a021303210
private theorem box17503_7_gram837_checked : box17503_7_gram837.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram836_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram837_run (by decide +kernel)

private def box17503_7_gram838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram836_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_7_gram838_run0 : Option (Grid 11) := box17503_7_gram838_run0Rows.map Grid.ofRows
private theorem box17503_7_gram838_run0_eq : (box17503_7_gram836_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_7_gram838_run0 := by decide +kernel

private theorem box17503_7_gram838_run : box17503_7_gram836_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_7_gram838_run0 :=
  box17503_7_gram838_run0_eq

def box17503_7_gram838 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_7_gram838_checked : box17503_7_gram838.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram836_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram838_run (by decide +kernel)

def box17503_7_gram836 : Tree 11 := .split 28 0xa28582a0a28582a021303210a28582a0a28582a021a8a28582a0a28582a1a28582a12130321021a0a21040a1a081a04140814031438184a1 8 10 (-70943010843553) box17503_7_gram837 box17503_7_gram838
private theorem box17503_7_gram836_checked : box17503_7_gram836.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram835_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram836_run box17503_7_gram836_left_eq box17503_7_gram836_right_eq box17503_7_gram837_checked box17503_7_gram838_checked

private def box17503_7_gram839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram835_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_7_gram839_run0 : Option (Grid 11) := box17503_7_gram839_run0Rows.map Grid.ofRows
private theorem box17503_7_gram839_run0_eq : (box17503_7_gram835_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_7_gram839_run0 := by decide +kernel

private theorem box17503_7_gram839_run : box17503_7_gram835_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_7_gram839_run0 :=
  box17503_7_gram839_run0_eq

private def box17503_7_gram839_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram839_run0 0 0 8 10 (-70943010843553) false).map Grid.toRows)
private def box17503_7_gram839_left : Option (Grid 11) := box17503_7_gram839_leftRows.map Grid.ofRows
private theorem box17503_7_gram839_left_eq : splitChild? row17503Orientation.signs box17503_7_gram839_run0 0 0 8 10 (-70943010843553) false = box17503_7_gram839_left := by decide +kernel

private def box17503_7_gram839_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram839_run0 0 0 8 10 (-70943010843553) true).map Grid.toRows)
private def box17503_7_gram839_right : Option (Grid 11) := box17503_7_gram839_rightRows.map Grid.ofRows
private theorem box17503_7_gram839_right_eq : splitChild? row17503Orientation.signs box17503_7_gram839_run0 0 0 8 10 (-70943010843553) true = box17503_7_gram839_right := by decide +kernel

private theorem box17503_7_gram840_run : box17503_7_gram839_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram839_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram839_left

private def box17503_7_gram840_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram839_left 0 0 1 8 (74859461473427) false).map Grid.toRows)
private def box17503_7_gram840_left : Option (Grid 11) := box17503_7_gram840_leftRows.map Grid.ofRows
private theorem box17503_7_gram840_left_eq : splitChild? row17503Orientation.signs box17503_7_gram839_left 0 0 1 8 (74859461473427) false = box17503_7_gram840_left := by decide +kernel

private def box17503_7_gram840_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram839_left 0 0 1 8 (74859461473427) true).map Grid.toRows)
private def box17503_7_gram840_right : Option (Grid 11) := box17503_7_gram840_rightRows.map Grid.ofRows
private theorem box17503_7_gram840_right_eq : splitChild? row17503Orientation.signs box17503_7_gram839_left 0 0 1 8 (74859461473427) true = box17503_7_gram840_right := by decide +kernel

private def box17503_7_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram840_left.bind (run row17503Orientation.signs 8 0x873287a187918291729192819761923182a032a021a0a180612021a86198a285938491846052603284a082a032a0a250431050a850a240a19781a381a08187318031))).map Grid.toRows)
private def box17503_7_gram841_run0 : Option (Grid 11) := box17503_7_gram841_run0Rows.map Grid.ofRows
private theorem box17503_7_gram841_run0_eq : (box17503_7_gram840_left.bind (run row17503Orientation.signs 8 0x873287a187918291729192819761923182a032a021a0a180612021a86198a285938491846052603284a082a032a0a250431050a850a240a19781a381a08187318031)) = box17503_7_gram841_run0 := by decide +kernel

private def box17503_7_gram841_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram841_run0.bind (run row17503Orientation.signs 8 0x873287a187918291729192819761923182a032a021a0a180612021a86198a285938491846052603284a082a032a0a2504310))).map Grid.toRows)
private def box17503_7_gram841_run8 : Option (Grid 11) := box17503_7_gram841_run8Rows.map Grid.ofRows
private theorem box17503_7_gram841_run8_eq : (box17503_7_gram841_run0.bind (run row17503Orientation.signs 8 0x873287a187918291729192819761923182a032a021a0a180612021a86198a285938491846052603284a082a032a0a2504310)) = box17503_7_gram841_run8 := by decide +kernel

private def box17503_7_gram841_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram841_run8.bind (run row17503Orientation.signs 8 0x873287a187918291729192819761923182a032a021a0a180612021a86198a2859384))).map Grid.toRows)
private def box17503_7_gram841_run16 : Option (Grid 11) := box17503_7_gram841_run16Rows.map Grid.ofRows
private theorem box17503_7_gram841_run16_eq : (box17503_7_gram841_run8.bind (run row17503Orientation.signs 8 0x873287a187918291729192819761923182a032a021a0a180612021a86198a2859384)) = box17503_7_gram841_run16 := by decide +kernel

private def box17503_7_gram841_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram841_run16.bind (run row17503Orientation.signs 8 0x873287a187918291729192819761923182a0))).map Grid.toRows)
private def box17503_7_gram841_run24 : Option (Grid 11) := box17503_7_gram841_run24Rows.map Grid.ofRows
private theorem box17503_7_gram841_run24_eq : (box17503_7_gram841_run16.bind (run row17503Orientation.signs 8 0x873287a187918291729192819761923182a0)) = box17503_7_gram841_run24 := by decide +kernel

private def box17503_7_gram841_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram841_run24.bind (run row17503Orientation.signs 1 0x8732))).map Grid.toRows)
private def box17503_7_gram841_run32 : Option (Grid 11) := box17503_7_gram841_run32Rows.map Grid.ofRows
private theorem box17503_7_gram841_run32_eq : (box17503_7_gram841_run24.bind (run row17503Orientation.signs 1 0x8732)) = box17503_7_gram841_run32 := by decide +kernel

private theorem box17503_7_gram841_run : box17503_7_gram840_left.bind (run row17503Orientation.signs 33 0x873287a187918291729192819761923182a032a021a0a180612021a86198a285938491846052603284a082a032a0a250431050a850a240a19781a381a08187318031) = box17503_7_gram841_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x873287a187918291729192819761923182a032a021a0a180612021a86198a285938491846052603284a082a032a0a250431050a850a240a19781a381a08187318031 box17503_7_gram841_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x873287a187918291729192819761923182a032a021a0a180612021a86198a285938491846052603284a082a032a0a2504310 box17503_7_gram841_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x873287a187918291729192819761923182a032a021a0a180612021a86198a2859384 box17503_7_gram841_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x873287a187918291729192819761923182a0 box17503_7_gram841_run24_eq (box17503_7_gram841_run32_eq))))

def box17503_7_gram841 : Tree 11 := .close 33 0x873287a187918291729192819761923182a032a021a0a180612021a86198a285938491846052603284a082a032a0a250431050a850a240a19781a381a08187318031
private theorem box17503_7_gram841_checked : box17503_7_gram841.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram840_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram841_run (by decide +kernel)

private def box17503_7_gram842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram840_right.bind (run row17503Orientation.signs 8 0x4381403184a043104031438184a0431051a8519891844081904184a051a050a840a1a0818031))).map Grid.toRows)
private def box17503_7_gram842_run0 : Option (Grid 11) := box17503_7_gram842_run0Rows.map Grid.ofRows
private theorem box17503_7_gram842_run0_eq : (box17503_7_gram840_right.bind (run row17503Orientation.signs 8 0x4381403184a043104031438184a0431051a8519891844081904184a051a050a840a1a0818031)) = box17503_7_gram842_run0 := by decide +kernel

private def box17503_7_gram842_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram842_run0.bind (run row17503Orientation.signs 8 0x4381403184a043104031438184a0431051a851989184))).map Grid.toRows)
private def box17503_7_gram842_run8 : Option (Grid 11) := box17503_7_gram842_run8Rows.map Grid.ofRows
private theorem box17503_7_gram842_run8_eq : (box17503_7_gram842_run0.bind (run row17503Orientation.signs 8 0x4381403184a043104031438184a0431051a851989184)) = box17503_7_gram842_run8 := by decide +kernel

private def box17503_7_gram842_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram842_run8.bind (run row17503Orientation.signs 3 0x4381403184a0))).map Grid.toRows)
private def box17503_7_gram842_run16 : Option (Grid 11) := box17503_7_gram842_run16Rows.map Grid.ofRows
private theorem box17503_7_gram842_run16_eq : (box17503_7_gram842_run8.bind (run row17503Orientation.signs 3 0x4381403184a0)) = box17503_7_gram842_run16 := by decide +kernel

private theorem box17503_7_gram842_run : box17503_7_gram840_right.bind (run row17503Orientation.signs 19 0x4381403184a043104031438184a0431051a8519891844081904184a051a050a840a1a0818031) = box17503_7_gram842_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x4381403184a043104031438184a0431051a8519891844081904184a051a050a840a1a0818031 box17503_7_gram842_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x4381403184a043104031438184a0431051a851989184 box17503_7_gram842_run8_eq (box17503_7_gram842_run16_eq))

private def box17503_7_gram842_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram842_run16 0 0 1 10 (134299832650932) false).map Grid.toRows)
private def box17503_7_gram842_left : Option (Grid 11) := box17503_7_gram842_leftRows.map Grid.ofRows
private theorem box17503_7_gram842_left_eq : splitChild? row17503Orientation.signs box17503_7_gram842_run16 0 0 1 10 (134299832650932) false = box17503_7_gram842_left := by decide +kernel

private def box17503_7_gram842_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram842_run16 0 0 1 10 (134299832650932) true).map Grid.toRows)
private def box17503_7_gram842_right : Option (Grid 11) := box17503_7_gram842_rightRows.map Grid.ofRows
private theorem box17503_7_gram842_right_eq : splitChild? row17503Orientation.signs box17503_7_gram842_run16 0 0 1 10 (134299832650932) true = box17503_7_gram842_right := by decide +kernel

private def box17503_7_gram843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram842_left.bind (run row17503Orientation.signs 8 0xa28772969276a2859285728597a487a174a1a981873182a09580a250743075a871a870a850a8908487a350a2a081a251a3414310))).map Grid.toRows)
private def box17503_7_gram843_run0 : Option (Grid 11) := box17503_7_gram843_run0Rows.map Grid.ofRows
private theorem box17503_7_gram843_run0_eq : (box17503_7_gram842_left.bind (run row17503Orientation.signs 8 0xa28772969276a2859285728597a487a174a1a981873182a09580a250743075a871a870a850a8908487a350a2a081a251a3414310)) = box17503_7_gram843_run0 := by decide +kernel

private def box17503_7_gram843_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram843_run0.bind (run row17503Orientation.signs 8 0xa28772969276a2859285728597a487a174a1a981873182a09580a250743075a871a870a8))).map Grid.toRows)
private def box17503_7_gram843_run8 : Option (Grid 11) := box17503_7_gram843_run8Rows.map Grid.ofRows
private theorem box17503_7_gram843_run8_eq : (box17503_7_gram843_run0.bind (run row17503Orientation.signs 8 0xa28772969276a2859285728597a487a174a1a981873182a09580a250743075a871a870a8)) = box17503_7_gram843_run8 := by decide +kernel

private def box17503_7_gram843_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram843_run8.bind (run row17503Orientation.signs 8 0xa28772969276a2859285728597a487a174a1a981))).map Grid.toRows)
private def box17503_7_gram843_run16 : Option (Grid 11) := box17503_7_gram843_run16Rows.map Grid.ofRows
private theorem box17503_7_gram843_run16_eq : (box17503_7_gram843_run8.bind (run row17503Orientation.signs 8 0xa28772969276a2859285728597a487a174a1a981)) = box17503_7_gram843_run16 := by decide +kernel

private def box17503_7_gram843_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram843_run16.bind (run row17503Orientation.signs 2 0xa2877296))).map Grid.toRows)
private def box17503_7_gram843_run24 : Option (Grid 11) := box17503_7_gram843_run24Rows.map Grid.ofRows
private theorem box17503_7_gram843_run24_eq : (box17503_7_gram843_run16.bind (run row17503Orientation.signs 2 0xa2877296)) = box17503_7_gram843_run24 := by decide +kernel

private theorem box17503_7_gram843_run : box17503_7_gram842_left.bind (run row17503Orientation.signs 26 0xa28772969276a2859285728597a487a174a1a981873182a09580a250743075a871a870a850a8908487a350a2a081a251a3414310) = box17503_7_gram843_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa28772969276a2859285728597a487a174a1a981873182a09580a250743075a871a870a850a8908487a350a2a081a251a3414310 box17503_7_gram843_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa28772969276a2859285728597a487a174a1a981873182a09580a250743075a871a870a8 box17503_7_gram843_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa28772969276a2859285728597a487a174a1a981 box17503_7_gram843_run16_eq (box17503_7_gram843_run24_eq)))

def box17503_7_gram843 : Tree 11 := .close 26 0xa28772969276a2859285728597a487a174a1a981873182a09580a250743075a871a870a850a8908487a350a2a081a251a3414310
private theorem box17503_7_gram843_checked : box17503_7_gram843.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram842_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram843_run (by decide +kernel)

private def box17503_7_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram842_right.bind (run row17503Orientation.signs 8 0x9052923132a021a09580a285938482a0a25050a89084a341a041))).map Grid.toRows)
private def box17503_7_gram844_run0 : Option (Grid 11) := box17503_7_gram844_run0Rows.map Grid.ofRows
private theorem box17503_7_gram844_run0_eq : (box17503_7_gram842_right.bind (run row17503Orientation.signs 8 0x9052923132a021a09580a285938482a0a25050a89084a341a041)) = box17503_7_gram844_run0 := by decide +kernel

private def box17503_7_gram844_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram844_run0.bind (run row17503Orientation.signs 5 0x9052923132a021a09580))).map Grid.toRows)
private def box17503_7_gram844_run8 : Option (Grid 11) := box17503_7_gram844_run8Rows.map Grid.ofRows
private theorem box17503_7_gram844_run8_eq : (box17503_7_gram844_run0.bind (run row17503Orientation.signs 5 0x9052923132a021a09580)) = box17503_7_gram844_run8 := by decide +kernel

private theorem box17503_7_gram844_run : box17503_7_gram842_right.bind (run row17503Orientation.signs 13 0x9052923132a021a09580a285938482a0a25050a89084a341a041) = box17503_7_gram844_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x9052923132a021a09580a285938482a0a25050a89084a341a041 box17503_7_gram844_run0_eq (box17503_7_gram844_run8_eq)

def box17503_7_gram844 : Tree 11 := .close 13 0x9052923132a021a09580a285938482a0a25050a89084a341a041
private theorem box17503_7_gram844_checked : box17503_7_gram844.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram842_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram844_run (by decide +kernel)

def box17503_7_gram842 : Tree 11 := .split 19 0x4381403184a043104031438184a0431051a8519891844081904184a051a050a840a1a0818031 1 10 (134299832650932) box17503_7_gram843 box17503_7_gram844
private theorem box17503_7_gram842_checked : box17503_7_gram842.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram840_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram842_run box17503_7_gram842_left_eq box17503_7_gram842_right_eq box17503_7_gram843_checked box17503_7_gram844_checked

def box17503_7_gram840 : Tree 11 := .split 0 0x0 1 8 (74859461473427) box17503_7_gram841 box17503_7_gram842
private theorem box17503_7_gram840_checked : box17503_7_gram840.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram839_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram840_run box17503_7_gram840_left_eq box17503_7_gram840_right_eq box17503_7_gram841_checked box17503_7_gram842_checked

private def box17503_7_gram845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram839_right.bind (run row17503Orientation.signs 8 0x40988094905280419231403184a032a0958021304310321021a850a8a2859084938180419031403184a082a081a0a2502130a3104310321050a8938491844381a081803184a081a021a040a1a081))).map Grid.toRows)
private def box17503_7_gram845_run0 : Option (Grid 11) := box17503_7_gram845_run0Rows.map Grid.ofRows
private theorem box17503_7_gram845_run0_eq : (box17503_7_gram839_right.bind (run row17503Orientation.signs 8 0x40988094905280419231403184a032a0958021304310321021a850a8a2859084938180419031403184a082a081a0a2502130a3104310321050a8938491844381a081803184a081a021a040a1a081)) = box17503_7_gram845_run0 := by decide +kernel

private def box17503_7_gram845_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram845_run0.bind (run row17503Orientation.signs 8 0x40988094905280419231403184a032a0958021304310321021a850a8a2859084938180419031403184a082a081a0a2502130a3104310321050a893849184))).map Grid.toRows)
private def box17503_7_gram845_run8 : Option (Grid 11) := box17503_7_gram845_run8Rows.map Grid.ofRows
private theorem box17503_7_gram845_run8_eq : (box17503_7_gram845_run0.bind (run row17503Orientation.signs 8 0x40988094905280419231403184a032a0958021304310321021a850a8a2859084938180419031403184a082a081a0a2502130a3104310321050a893849184)) = box17503_7_gram845_run8 := by decide +kernel

private def box17503_7_gram845_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram845_run8.bind (run row17503Orientation.signs 8 0x40988094905280419231403184a032a0958021304310321021a850a8a2859084938180419031403184a082a081a0))).map Grid.toRows)
private def box17503_7_gram845_run16 : Option (Grid 11) := box17503_7_gram845_run16Rows.map Grid.ofRows
private theorem box17503_7_gram845_run16_eq : (box17503_7_gram845_run8.bind (run row17503Orientation.signs 8 0x40988094905280419231403184a032a0958021304310321021a850a8a2859084938180419031403184a082a081a0)) = box17503_7_gram845_run16 := by decide +kernel

private def box17503_7_gram845_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram845_run16.bind (run row17503Orientation.signs 8 0x40988094905280419231403184a032a0958021304310321021a850a8a285))).map Grid.toRows)
private def box17503_7_gram845_run24 : Option (Grid 11) := box17503_7_gram845_run24Rows.map Grid.ofRows
private theorem box17503_7_gram845_run24_eq : (box17503_7_gram845_run16.bind (run row17503Orientation.signs 8 0x40988094905280419231403184a032a0958021304310321021a850a8a285)) = box17503_7_gram845_run24 := by decide +kernel

private def box17503_7_gram845_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram845_run24.bind (run row17503Orientation.signs 7 0x40988094905280419231403184a0))).map Grid.toRows)
private def box17503_7_gram845_run32 : Option (Grid 11) := box17503_7_gram845_run32Rows.map Grid.ofRows
private theorem box17503_7_gram845_run32_eq : (box17503_7_gram845_run24.bind (run row17503Orientation.signs 7 0x40988094905280419231403184a0)) = box17503_7_gram845_run32 := by decide +kernel

private theorem box17503_7_gram845_run : box17503_7_gram839_right.bind (run row17503Orientation.signs 39 0x40988094905280419231403184a032a0958021304310321021a850a8a2859084938180419031403184a082a081a0a2502130a3104310321050a8938491844381a081803184a081a021a040a1a081) = box17503_7_gram845_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x40988094905280419231403184a032a0958021304310321021a850a8a2859084938180419031403184a082a081a0a2502130a3104310321050a8938491844381a081803184a081a021a040a1a081 box17503_7_gram845_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x40988094905280419231403184a032a0958021304310321021a850a8a2859084938180419031403184a082a081a0a2502130a3104310321050a893849184 box17503_7_gram845_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x40988094905280419231403184a032a0958021304310321021a850a8a2859084938180419031403184a082a081a0 box17503_7_gram845_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x40988094905280419231403184a032a0958021304310321021a850a8a285 box17503_7_gram845_run24_eq (box17503_7_gram845_run32_eq))))

def box17503_7_gram845 : Tree 11 := .close 39 0x40988094905280419231403184a032a0958021304310321021a850a8a2859084938180419031403184a082a081a0a2502130a3104310321050a8938491844381a081803184a081a021a040a1a081
private theorem box17503_7_gram845_checked : box17503_7_gram845.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram839_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram845_run (by decide +kernel)

def box17503_7_gram839 : Tree 11 := .split 1 0xa041 8 10 (-70943010843553) box17503_7_gram840 box17503_7_gram845
private theorem box17503_7_gram839_checked : box17503_7_gram839.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram835_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram839_run box17503_7_gram839_left_eq box17503_7_gram839_right_eq box17503_7_gram840_checked box17503_7_gram845_checked

def box17503_7_gram835 : Tree 11 := .split 1 0x8031 1 10 (121628468289456) box17503_7_gram836 box17503_7_gram839
private theorem box17503_7_gram835_checked : box17503_7_gram835.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram833_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram835_run box17503_7_gram835_left_eq box17503_7_gram835_right_eq box17503_7_gram836_checked box17503_7_gram839_checked

def box17503_7_gram833 : Tree 11 := .split 0 0x0 1 8 (50300022876450) box17503_7_gram834 box17503_7_gram835
private theorem box17503_7_gram833_checked : box17503_7_gram833.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram832_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram833_run box17503_7_gram833_left_eq box17503_7_gram833_right_eq box17503_7_gram834_checked box17503_7_gram835_checked

private def box17503_7_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram832_right.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_7_gram846_run0 : Option (Grid 11) := box17503_7_gram846_run0Rows.map Grid.ofRows
private theorem box17503_7_gram846_run0_eq : (box17503_7_gram832_right.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_7_gram846_run0 := by decide +kernel

private theorem box17503_7_gram846_run : box17503_7_gram832_right.bind (run row17503Orientation.signs 1 0x84a1) = box17503_7_gram846_run0 :=
  box17503_7_gram846_run0_eq

private def box17503_7_gram846_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram846_run0 0 0 1 8 (50300022876450) false).map Grid.toRows)
private def box17503_7_gram846_left : Option (Grid 11) := box17503_7_gram846_leftRows.map Grid.ofRows
private theorem box17503_7_gram846_left_eq : splitChild? row17503Orientation.signs box17503_7_gram846_run0 0 0 1 8 (50300022876450) false = box17503_7_gram846_left := by decide +kernel

private def box17503_7_gram846_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram846_run0 0 0 1 8 (50300022876450) true).map Grid.toRows)
private def box17503_7_gram846_right : Option (Grid 11) := box17503_7_gram846_rightRows.map Grid.ofRows
private theorem box17503_7_gram846_right_eq : splitChild? row17503Orientation.signs box17503_7_gram846_run0 0 0 1 8 (50300022876450) true = box17503_7_gram846_right := by decide +kernel

private def box17503_7_gram847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram846_left.bind (run row17503Orientation.signs 7 0x8041403184a0431040a14381a081))).map Grid.toRows)
private def box17503_7_gram847_run0 : Option (Grid 11) := box17503_7_gram847_run0Rows.map Grid.ofRows
private theorem box17503_7_gram847_run0_eq : (box17503_7_gram846_left.bind (run row17503Orientation.signs 7 0x8041403184a0431040a14381a081)) = box17503_7_gram847_run0 := by decide +kernel

private theorem box17503_7_gram847_run : box17503_7_gram846_left.bind (run row17503Orientation.signs 7 0x8041403184a0431040a14381a081) = box17503_7_gram847_run0 :=
  box17503_7_gram847_run0_eq

def box17503_7_gram847 : Tree 11 := .close 7 0x8041403184a0431040a14381a081
private theorem box17503_7_gram847_checked : box17503_7_gram847.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram846_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram847_run (by decide +kernel)

private def box17503_7_gram848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram846_right.bind (run row17503Orientation.signs 8 0xa87387a1a3414310a87387a14381a341403184a0a18043104381a041403184a0a1804381a041403184a0a18043104381a08140814031a08384a143818031))).map Grid.toRows)
private def box17503_7_gram848_run0 : Option (Grid 11) := box17503_7_gram848_run0Rows.map Grid.ofRows
private theorem box17503_7_gram848_run0_eq : (box17503_7_gram846_right.bind (run row17503Orientation.signs 8 0xa87387a1a3414310a87387a14381a341403184a0a18043104381a041403184a0a1804381a041403184a0a18043104381a08140814031a08384a143818031)) = box17503_7_gram848_run0 := by decide +kernel

private def box17503_7_gram848_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram848_run0.bind (run row17503Orientation.signs 8 0xa87387a1a3414310a87387a14381a341403184a0a18043104381a041403184a0a1804381a041403184a0a1804310))).map Grid.toRows)
private def box17503_7_gram848_run8 : Option (Grid 11) := box17503_7_gram848_run8Rows.map Grid.ofRows
private theorem box17503_7_gram848_run8_eq : (box17503_7_gram848_run0.bind (run row17503Orientation.signs 8 0xa87387a1a3414310a87387a14381a341403184a0a18043104381a041403184a0a1804381a041403184a0a1804310)) = box17503_7_gram848_run8 := by decide +kernel

private def box17503_7_gram848_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram848_run8.bind (run row17503Orientation.signs 8 0xa87387a1a3414310a87387a14381a341403184a0a18043104381a0414031))).map Grid.toRows)
private def box17503_7_gram848_run16 : Option (Grid 11) := box17503_7_gram848_run16Rows.map Grid.ofRows
private theorem box17503_7_gram848_run16_eq : (box17503_7_gram848_run8.bind (run row17503Orientation.signs 8 0xa87387a1a3414310a87387a14381a341403184a0a18043104381a0414031)) = box17503_7_gram848_run16 := by decide +kernel

private def box17503_7_gram848_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram848_run16.bind (run row17503Orientation.signs 7 0xa87387a1a3414310a87387a14381))).map Grid.toRows)
private def box17503_7_gram848_run24 : Option (Grid 11) := box17503_7_gram848_run24Rows.map Grid.ofRows
private theorem box17503_7_gram848_run24_eq : (box17503_7_gram848_run16.bind (run row17503Orientation.signs 7 0xa87387a1a3414310a87387a14381)) = box17503_7_gram848_run24 := by decide +kernel

private theorem box17503_7_gram848_run : box17503_7_gram846_right.bind (run row17503Orientation.signs 31 0xa87387a1a3414310a87387a14381a341403184a0a18043104381a041403184a0a1804381a041403184a0a18043104381a08140814031a08384a143818031) = box17503_7_gram848_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa87387a1a3414310a87387a14381a341403184a0a18043104381a041403184a0a1804381a041403184a0a18043104381a08140814031a08384a143818031 box17503_7_gram848_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa87387a1a3414310a87387a14381a341403184a0a18043104381a041403184a0a1804381a041403184a0a1804310 box17503_7_gram848_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa87387a1a3414310a87387a14381a341403184a0a18043104381a0414031 box17503_7_gram848_run16_eq (box17503_7_gram848_run24_eq)))

def box17503_7_gram848 : Tree 11 := .close 31 0xa87387a1a3414310a87387a14381a341403184a0a18043104381a041403184a0a1804381a041403184a0a18043104381a08140814031a08384a143818031
private theorem box17503_7_gram848_checked : box17503_7_gram848.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram846_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram848_run (by decide +kernel)

def box17503_7_gram846 : Tree 11 := .split 1 0x84a1 1 8 (50300022876450) box17503_7_gram847 box17503_7_gram848
private theorem box17503_7_gram846_checked : box17503_7_gram846.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram832_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram846_run box17503_7_gram846_left_eq box17503_7_gram846_right_eq box17503_7_gram847_checked box17503_7_gram848_checked

def box17503_7_gram832 : Tree 11 := .split 0 0x0 8 10 (-45600282120600) box17503_7_gram833 box17503_7_gram846
private theorem box17503_7_gram832_checked : box17503_7_gram832.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram831_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram832_run box17503_7_gram832_left_eq box17503_7_gram832_right_eq box17503_7_gram833_checked box17503_7_gram846_checked

private def box17503_7_gram849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram831_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_7_gram849_run0 : Option (Grid 11) := box17503_7_gram849_run0Rows.map Grid.ofRows
private theorem box17503_7_gram849_run0_eq : (box17503_7_gram831_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_7_gram849_run0 := by decide +kernel

private theorem box17503_7_gram849_run : box17503_7_gram831_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_7_gram849_run0 :=
  box17503_7_gram849_run0_eq

private def box17503_7_gram849_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram849_run0 0 0 8 10 (-45600282120600) false).map Grid.toRows)
private def box17503_7_gram849_left : Option (Grid 11) := box17503_7_gram849_leftRows.map Grid.ofRows
private theorem box17503_7_gram849_left_eq : splitChild? row17503Orientation.signs box17503_7_gram849_run0 0 0 8 10 (-45600282120600) false = box17503_7_gram849_left := by decide +kernel

private def box17503_7_gram849_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram849_run0 0 0 8 10 (-45600282120600) true).map Grid.toRows)
private def box17503_7_gram849_right : Option (Grid 11) := box17503_7_gram849_rightRows.map Grid.ofRows
private theorem box17503_7_gram849_right_eq : splitChild? row17503Orientation.signs box17503_7_gram849_run0 0 0 8 10 (-45600282120600) true = box17503_7_gram849_right := by decide +kernel

private theorem box17503_7_gram850_run : box17503_7_gram849_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram849_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram849_left

private def box17503_7_gram850_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram849_left 0 0 1 8 (50300022876450) false).map Grid.toRows)
private def box17503_7_gram850_left : Option (Grid 11) := box17503_7_gram850_leftRows.map Grid.ofRows
private theorem box17503_7_gram850_left_eq : splitChild? row17503Orientation.signs box17503_7_gram849_left 0 0 1 8 (50300022876450) false = box17503_7_gram850_left := by decide +kernel

private def box17503_7_gram850_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram849_left 0 0 1 8 (50300022876450) true).map Grid.toRows)
private def box17503_7_gram850_right : Option (Grid 11) := box17503_7_gram850_rightRows.map Grid.ofRows
private theorem box17503_7_gram850_right_eq : splitChild? row17503Orientation.signs box17503_7_gram849_left 0 0 1 8 (50300022876450) true = box17503_7_gram850_right := by decide +kernel

private def box17503_7_gram851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram850_left.bind (run row17503Orientation.signs 8 0x804184a0a081a0434031431040314310403143104381403184a1a3814381))).map Grid.toRows)
private def box17503_7_gram851_run0 : Option (Grid 11) := box17503_7_gram851_run0Rows.map Grid.ofRows
private theorem box17503_7_gram851_run0_eq : (box17503_7_gram850_left.bind (run row17503Orientation.signs 8 0x804184a0a081a0434031431040314310403143104381403184a1a3814381)) = box17503_7_gram851_run0 := by decide +kernel

private def box17503_7_gram851_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram851_run0.bind (run row17503Orientation.signs 7 0x804184a0a081a043403143104031))).map Grid.toRows)
private def box17503_7_gram851_run8 : Option (Grid 11) := box17503_7_gram851_run8Rows.map Grid.ofRows
private theorem box17503_7_gram851_run8_eq : (box17503_7_gram851_run0.bind (run row17503Orientation.signs 7 0x804184a0a081a043403143104031)) = box17503_7_gram851_run8 := by decide +kernel

private theorem box17503_7_gram851_run : box17503_7_gram850_left.bind (run row17503Orientation.signs 15 0x804184a0a081a0434031431040314310403143104381403184a1a3814381) = box17503_7_gram851_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x804184a0a081a0434031431040314310403143104381403184a1a3814381 box17503_7_gram851_run0_eq (box17503_7_gram851_run8_eq)

def box17503_7_gram851 : Tree 11 := .close 15 0x804184a0a081a0434031431040314310403143104381403184a1a3814381
private theorem box17503_7_gram851_checked : box17503_7_gram851.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram850_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram851_run (by decide +kernel)

private def box17503_7_gram852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram850_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_7_gram852_run0 : Option (Grid 11) := box17503_7_gram852_run0Rows.map Grid.ofRows
private theorem box17503_7_gram852_run0_eq : (box17503_7_gram850_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_7_gram852_run0 := by decide +kernel

private theorem box17503_7_gram852_run : box17503_7_gram850_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_7_gram852_run0 :=
  box17503_7_gram852_run0_eq

private def box17503_7_gram852_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram852_run0 0 0 1 10 (172313925735362) false).map Grid.toRows)
private def box17503_7_gram852_left : Option (Grid 11) := box17503_7_gram852_leftRows.map Grid.ofRows
private theorem box17503_7_gram852_left_eq : splitChild? row17503Orientation.signs box17503_7_gram852_run0 0 0 1 10 (172313925735362) false = box17503_7_gram852_left := by decide +kernel

private def box17503_7_gram852_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram852_run0 0 0 1 10 (172313925735362) true).map Grid.toRows)
private def box17503_7_gram852_right : Option (Grid 11) := box17503_7_gram852_rightRows.map Grid.ofRows
private theorem box17503_7_gram852_right_eq : splitChild? row17503Orientation.signs box17503_7_gram852_run0 0 0 1 10 (172313925735362) true = box17503_7_gram852_right := by decide +kernel

private theorem box17503_7_gram853_run : box17503_7_gram852_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram852_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram852_left

private def box17503_7_gram853_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram852_left 0 0 8 10 (-70943010843553) false).map Grid.toRows)
private def box17503_7_gram853_left : Option (Grid 11) := box17503_7_gram853_leftRows.map Grid.ofRows
private theorem box17503_7_gram853_left_eq : splitChild? row17503Orientation.signs box17503_7_gram852_left 0 0 8 10 (-70943010843553) false = box17503_7_gram853_left := by decide +kernel

private def box17503_7_gram853_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram852_left 0 0 8 10 (-70943010843553) true).map Grid.toRows)
private def box17503_7_gram853_right : Option (Grid 11) := box17503_7_gram853_rightRows.map Grid.ofRows
private theorem box17503_7_gram853_right_eq : splitChild? row17503Orientation.signs box17503_7_gram852_left 0 0 8 10 (-70943010843553) true = box17503_7_gram853_right := by decide +kernel

private theorem box17503_7_gram854_run : box17503_7_gram853_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram853_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram853_left

private def box17503_7_gram854_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram853_left 0 0 1 8 (74859461473427) false).map Grid.toRows)
private def box17503_7_gram854_left : Option (Grid 11) := box17503_7_gram854_leftRows.map Grid.ofRows
private theorem box17503_7_gram854_left_eq : splitChild? row17503Orientation.signs box17503_7_gram853_left 0 0 1 8 (74859461473427) false = box17503_7_gram854_left := by decide +kernel

private def box17503_7_gram854_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram853_left 0 0 1 8 (74859461473427) true).map Grid.toRows)
private def box17503_7_gram854_right : Option (Grid 11) := box17503_7_gram854_rightRows.map Grid.ofRows
private theorem box17503_7_gram854_right_eq : splitChild? row17503Orientation.signs box17503_7_gram853_left 0 0 1 8 (74859461473427) true = box17503_7_gram854_right := by decide +kernel

private def box17503_7_gram855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram854_left.bind (run row17503Orientation.signs 8 0x905292819081923121a09580a285938491849084904184a082a032a0a250a310431050a840a1a0818031))).map Grid.toRows)
private def box17503_7_gram855_run0 : Option (Grid 11) := box17503_7_gram855_run0Rows.map Grid.ofRows
private theorem box17503_7_gram855_run0_eq : (box17503_7_gram854_left.bind (run row17503Orientation.signs 8 0x905292819081923121a09580a285938491849084904184a082a032a0a250a310431050a840a1a0818031)) = box17503_7_gram855_run0 := by decide +kernel

private def box17503_7_gram855_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram855_run0.bind (run row17503Orientation.signs 8 0x905292819081923121a09580a285938491849084904184a082a0))).map Grid.toRows)
private def box17503_7_gram855_run8 : Option (Grid 11) := box17503_7_gram855_run8Rows.map Grid.ofRows
private theorem box17503_7_gram855_run8_eq : (box17503_7_gram855_run0.bind (run row17503Orientation.signs 8 0x905292819081923121a09580a285938491849084904184a082a0)) = box17503_7_gram855_run8 := by decide +kernel

private def box17503_7_gram855_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram855_run8.bind (run row17503Orientation.signs 5 0x905292819081923121a0))).map Grid.toRows)
private def box17503_7_gram855_run16 : Option (Grid 11) := box17503_7_gram855_run16Rows.map Grid.ofRows
private theorem box17503_7_gram855_run16_eq : (box17503_7_gram855_run8.bind (run row17503Orientation.signs 5 0x905292819081923121a0)) = box17503_7_gram855_run16 := by decide +kernel

private theorem box17503_7_gram855_run : box17503_7_gram854_left.bind (run row17503Orientation.signs 21 0x905292819081923121a09580a285938491849084904184a082a032a0a250a310431050a840a1a0818031) = box17503_7_gram855_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x905292819081923121a09580a285938491849084904184a082a032a0a250a310431050a840a1a0818031 box17503_7_gram855_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x905292819081923121a09580a285938491849084904184a082a0 box17503_7_gram855_run8_eq (box17503_7_gram855_run16_eq))

def box17503_7_gram855 : Tree 11 := .close 21 0x905292819081923121a09580a285938491849084904184a082a032a0a250a310431050a840a1a0818031
private theorem box17503_7_gram855_checked : box17503_7_gram855.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram854_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram855_run (by decide +kernel)

private def box17503_7_gram856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram854_right.bind (run row17503Orientation.signs 8 0x90819381918490844081904184a091a440a1a0818031))).map Grid.toRows)
private def box17503_7_gram856_run0 : Option (Grid 11) := box17503_7_gram856_run0Rows.map Grid.ofRows
private theorem box17503_7_gram856_run0_eq : (box17503_7_gram854_right.bind (run row17503Orientation.signs 8 0x90819381918490844081904184a091a440a1a0818031)) = box17503_7_gram856_run0 := by decide +kernel

private def box17503_7_gram856_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram856_run0.bind (run row17503Orientation.signs 3 0x908193819184))).map Grid.toRows)
private def box17503_7_gram856_run8 : Option (Grid 11) := box17503_7_gram856_run8Rows.map Grid.ofRows
private theorem box17503_7_gram856_run8_eq : (box17503_7_gram856_run0.bind (run row17503Orientation.signs 3 0x908193819184)) = box17503_7_gram856_run8 := by decide +kernel

private theorem box17503_7_gram856_run : box17503_7_gram854_right.bind (run row17503Orientation.signs 11 0x90819381918490844081904184a091a440a1a0818031) = box17503_7_gram856_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x90819381918490844081904184a091a440a1a0818031 box17503_7_gram856_run0_eq (box17503_7_gram856_run8_eq)

private def box17503_7_gram856_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram856_run8 0 0 1 10 (159642561373885) false).map Grid.toRows)
private def box17503_7_gram856_left : Option (Grid 11) := box17503_7_gram856_leftRows.map Grid.ofRows
private theorem box17503_7_gram856_left_eq : splitChild? row17503Orientation.signs box17503_7_gram856_run8 0 0 1 10 (159642561373885) false = box17503_7_gram856_left := by decide +kernel

private def box17503_7_gram856_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram856_run8 0 0 1 10 (159642561373885) true).map Grid.toRows)
private def box17503_7_gram856_right : Option (Grid 11) := box17503_7_gram856_rightRows.map Grid.ofRows
private theorem box17503_7_gram856_right_eq : splitChild? row17503Orientation.signs box17503_7_gram856_run8 0 0 1 10 (159642561373885) true = box17503_7_gram856_right := by decide +kernel

private def box17503_7_gram857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram856_left.bind (run row17503Orientation.signs 8 0x50a25092958290529081923182a032a021a09580a2859184908484a082a0a250a31050a8a081))).map Grid.toRows)
private def box17503_7_gram857_run0 : Option (Grid 11) := box17503_7_gram857_run0Rows.map Grid.ofRows
private theorem box17503_7_gram857_run0_eq : (box17503_7_gram856_left.bind (run row17503Orientation.signs 8 0x50a25092958290529081923182a032a021a09580a2859184908484a082a0a250a31050a8a081)) = box17503_7_gram857_run0 := by decide +kernel

private def box17503_7_gram857_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram857_run0.bind (run row17503Orientation.signs 8 0x50a25092958290529081923182a032a021a09580a285))).map Grid.toRows)
private def box17503_7_gram857_run8 : Option (Grid 11) := box17503_7_gram857_run8Rows.map Grid.ofRows
private theorem box17503_7_gram857_run8_eq : (box17503_7_gram857_run0.bind (run row17503Orientation.signs 8 0x50a25092958290529081923182a032a021a09580a285)) = box17503_7_gram857_run8 := by decide +kernel

private def box17503_7_gram857_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram857_run8.bind (run row17503Orientation.signs 3 0x50a250929582))).map Grid.toRows)
private def box17503_7_gram857_run16 : Option (Grid 11) := box17503_7_gram857_run16Rows.map Grid.ofRows
private theorem box17503_7_gram857_run16_eq : (box17503_7_gram857_run8.bind (run row17503Orientation.signs 3 0x50a250929582)) = box17503_7_gram857_run16 := by decide +kernel

private theorem box17503_7_gram857_run : box17503_7_gram856_left.bind (run row17503Orientation.signs 19 0x50a25092958290529081923182a032a021a09580a2859184908484a082a0a250a31050a8a081) = box17503_7_gram857_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x50a25092958290529081923182a032a021a09580a2859184908484a082a0a250a31050a8a081 box17503_7_gram857_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x50a25092958290529081923182a032a021a09580a285 box17503_7_gram857_run8_eq (box17503_7_gram857_run16_eq))

def box17503_7_gram857 : Tree 11 := .close 19 0x50a25092958290529081923182a032a021a09580a2859184908484a082a0a250a31050a8a081
private theorem box17503_7_gram857_checked : box17503_7_gram857.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram856_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram857_run (by decide +kernel)

private def box17503_7_gram858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram856_right.bind (run row17503Orientation.signs 8 0x8094905292a121a0a980a2859184408184a082a09580a25050a8a041))).map Grid.toRows)
private def box17503_7_gram858_run0 : Option (Grid 11) := box17503_7_gram858_run0Rows.map Grid.ofRows
private theorem box17503_7_gram858_run0_eq : (box17503_7_gram856_right.bind (run row17503Orientation.signs 8 0x8094905292a121a0a980a2859184408184a082a09580a25050a8a041)) = box17503_7_gram858_run0 := by decide +kernel

private def box17503_7_gram858_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram858_run0.bind (run row17503Orientation.signs 6 0x8094905292a121a0a980a285))).map Grid.toRows)
private def box17503_7_gram858_run8 : Option (Grid 11) := box17503_7_gram858_run8Rows.map Grid.ofRows
private theorem box17503_7_gram858_run8_eq : (box17503_7_gram858_run0.bind (run row17503Orientation.signs 6 0x8094905292a121a0a980a285)) = box17503_7_gram858_run8 := by decide +kernel

private theorem box17503_7_gram858_run : box17503_7_gram856_right.bind (run row17503Orientation.signs 14 0x8094905292a121a0a980a2859184408184a082a09580a25050a8a041) = box17503_7_gram858_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x8094905292a121a0a980a2859184408184a082a09580a25050a8a041 box17503_7_gram858_run0_eq (box17503_7_gram858_run8_eq)

def box17503_7_gram858 : Tree 11 := .close 14 0x8094905292a121a0a980a2859184408184a082a09580a25050a8a041
private theorem box17503_7_gram858_checked : box17503_7_gram858.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram856_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram858_run (by decide +kernel)

def box17503_7_gram856 : Tree 11 := .split 11 0x90819381918490844081904184a091a440a1a0818031 1 10 (159642561373885) box17503_7_gram857 box17503_7_gram858
private theorem box17503_7_gram856_checked : box17503_7_gram856.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram854_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram856_run box17503_7_gram856_left_eq box17503_7_gram856_right_eq box17503_7_gram857_checked box17503_7_gram858_checked

def box17503_7_gram854 : Tree 11 := .split 0 0x0 1 8 (74859461473427) box17503_7_gram855 box17503_7_gram856
private theorem box17503_7_gram854_checked : box17503_7_gram854.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram853_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram854_run box17503_7_gram854_left_eq box17503_7_gram854_right_eq box17503_7_gram855_checked box17503_7_gram856_checked

private def box17503_7_gram859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram853_right.bind (run row17503Orientation.signs 8 0x934242a032404298a285938484319231403182a042a032a04310a2858041403182a0a28593849184438184a082a0a250a310431050a840a1a081))).map Grid.toRows)
private def box17503_7_gram859_run0 : Option (Grid 11) := box17503_7_gram859_run0Rows.map Grid.ofRows
private theorem box17503_7_gram859_run0_eq : (box17503_7_gram853_right.bind (run row17503Orientation.signs 8 0x934242a032404298a285938484319231403182a042a032a04310a2858041403182a0a28593849184438184a082a0a250a310431050a840a1a081)) = box17503_7_gram859_run0 := by decide +kernel

private def box17503_7_gram859_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram859_run0.bind (run row17503Orientation.signs 8 0x934242a032404298a285938484319231403182a042a032a04310a2858041403182a0a285938491844381))).map Grid.toRows)
private def box17503_7_gram859_run8 : Option (Grid 11) := box17503_7_gram859_run8Rows.map Grid.ofRows
private theorem box17503_7_gram859_run8_eq : (box17503_7_gram859_run0.bind (run row17503Orientation.signs 8 0x934242a032404298a285938484319231403182a042a032a04310a2858041403182a0a285938491844381)) = box17503_7_gram859_run8 := by decide +kernel

private def box17503_7_gram859_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram859_run8.bind (run row17503Orientation.signs 8 0x934242a032404298a285938484319231403182a042a032a04310))).map Grid.toRows)
private def box17503_7_gram859_run16 : Option (Grid 11) := box17503_7_gram859_run16Rows.map Grid.ofRows
private theorem box17503_7_gram859_run16_eq : (box17503_7_gram859_run8.bind (run row17503Orientation.signs 8 0x934242a032404298a285938484319231403182a042a032a04310)) = box17503_7_gram859_run16 := by decide +kernel

private def box17503_7_gram859_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram859_run16.bind (run row17503Orientation.signs 5 0x934242a032404298a285))).map Grid.toRows)
private def box17503_7_gram859_run24 : Option (Grid 11) := box17503_7_gram859_run24Rows.map Grid.ofRows
private theorem box17503_7_gram859_run24_eq : (box17503_7_gram859_run16.bind (run row17503Orientation.signs 5 0x934242a032404298a285)) = box17503_7_gram859_run24 := by decide +kernel

private theorem box17503_7_gram859_run : box17503_7_gram853_right.bind (run row17503Orientation.signs 29 0x934242a032404298a285938484319231403182a042a032a04310a2858041403182a0a28593849184438184a082a0a250a310431050a840a1a081) = box17503_7_gram859_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x934242a032404298a285938484319231403182a042a032a04310a2858041403182a0a28593849184438184a082a0a250a310431050a840a1a081 box17503_7_gram859_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x934242a032404298a285938484319231403182a042a032a04310a2858041403182a0a285938491844381 box17503_7_gram859_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x934242a032404298a285938484319231403182a042a032a04310 box17503_7_gram859_run16_eq (box17503_7_gram859_run24_eq)))

def box17503_7_gram859 : Tree 11 := .close 29 0x934242a032404298a285938484319231403182a042a032a04310a2858041403182a0a28593849184438184a082a0a250a310431050a840a1a081
private theorem box17503_7_gram859_checked : box17503_7_gram859.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram853_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram859_run (by decide +kernel)

def box17503_7_gram853 : Tree 11 := .split 0 0x0 8 10 (-70943010843553) box17503_7_gram854 box17503_7_gram859
private theorem box17503_7_gram853_checked : box17503_7_gram853.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram852_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram853_run box17503_7_gram853_left_eq box17503_7_gram853_right_eq box17503_7_gram854_checked box17503_7_gram859_checked

private def box17503_7_gram860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram852_right.bind (run row17503Orientation.signs 2 0xa041a031))).map Grid.toRows)
private def box17503_7_gram860_run0 : Option (Grid 11) := box17503_7_gram860_run0Rows.map Grid.ofRows
private theorem box17503_7_gram860_run0_eq : (box17503_7_gram852_right.bind (run row17503Orientation.signs 2 0xa041a031)) = box17503_7_gram860_run0 := by decide +kernel

private theorem box17503_7_gram860_run : box17503_7_gram852_right.bind (run row17503Orientation.signs 2 0xa041a031) = box17503_7_gram860_run0 :=
  box17503_7_gram860_run0_eq

private def box17503_7_gram860_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram860_run0 0 0 8 10 (-70943010843553) false).map Grid.toRows)
private def box17503_7_gram860_left : Option (Grid 11) := box17503_7_gram860_leftRows.map Grid.ofRows
private theorem box17503_7_gram860_left_eq : splitChild? row17503Orientation.signs box17503_7_gram860_run0 0 0 8 10 (-70943010843553) false = box17503_7_gram860_left := by decide +kernel

private def box17503_7_gram860_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram860_run0 0 0 8 10 (-70943010843553) true).map Grid.toRows)
private def box17503_7_gram860_right : Option (Grid 11) := box17503_7_gram860_rightRows.map Grid.ofRows
private theorem box17503_7_gram860_right_eq : splitChild? row17503Orientation.signs box17503_7_gram860_run0 0 0 8 10 (-70943010843553) true = box17503_7_gram860_right := by decide +kernel

private theorem box17503_7_gram861_run : box17503_7_gram860_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram860_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram860_left

private def box17503_7_gram861_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram860_left 0 0 1 8 (74859461473427) false).map Grid.toRows)
private def box17503_7_gram861_left : Option (Grid 11) := box17503_7_gram861_leftRows.map Grid.ofRows
private theorem box17503_7_gram861_left_eq : splitChild? row17503Orientation.signs box17503_7_gram860_left 0 0 1 8 (74859461473427) false = box17503_7_gram861_left := by decide +kernel

private def box17503_7_gram861_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram860_left 0 0 1 8 (74859461473427) true).map Grid.toRows)
private def box17503_7_gram861_right : Option (Grid 11) := box17503_7_gram861_rightRows.map Grid.ofRows
private theorem box17503_7_gram861_right_eq : splitChild? row17503Orientation.signs box17503_7_gram860_left 0 0 1 8 (74859461473427) true = box17503_7_gram861_right := by decide +kernel

private def box17503_7_gram862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram861_left.bind (run row17503Orientation.signs 8 0xa940a920907692a3a943a981978193819081a34140314310a28590a4918460524381408184a082a032a0a250a31050a8a0817081408187318031))).map Grid.toRows)
private def box17503_7_gram862_run0 : Option (Grid 11) := box17503_7_gram862_run0Rows.map Grid.ofRows
private theorem box17503_7_gram862_run0_eq : (box17503_7_gram861_left.bind (run row17503Orientation.signs 8 0xa940a920907692a3a943a981978193819081a34140314310a28590a4918460524381408184a082a032a0a250a31050a8a0817081408187318031)) = box17503_7_gram862_run0 := by decide +kernel

private def box17503_7_gram862_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram862_run0.bind (run row17503Orientation.signs 8 0xa940a920907692a3a943a981978193819081a34140314310a28590a4918460524381408184a082a032a0))).map Grid.toRows)
private def box17503_7_gram862_run8 : Option (Grid 11) := box17503_7_gram862_run8Rows.map Grid.ofRows
private theorem box17503_7_gram862_run8_eq : (box17503_7_gram862_run0.bind (run row17503Orientation.signs 8 0xa940a920907692a3a943a981978193819081a34140314310a28590a4918460524381408184a082a032a0)) = box17503_7_gram862_run8 := by decide +kernel

private def box17503_7_gram862_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram862_run8.bind (run row17503Orientation.signs 8 0xa940a920907692a3a943a981978193819081a34140314310a285))).map Grid.toRows)
private def box17503_7_gram862_run16 : Option (Grid 11) := box17503_7_gram862_run16Rows.map Grid.ofRows
private theorem box17503_7_gram862_run16_eq : (box17503_7_gram862_run8.bind (run row17503Orientation.signs 8 0xa940a920907692a3a943a981978193819081a34140314310a285)) = box17503_7_gram862_run16 := by decide +kernel

private def box17503_7_gram862_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram862_run16.bind (run row17503Orientation.signs 5 0xa940a920907692a3a943))).map Grid.toRows)
private def box17503_7_gram862_run24 : Option (Grid 11) := box17503_7_gram862_run24Rows.map Grid.ofRows
private theorem box17503_7_gram862_run24_eq : (box17503_7_gram862_run16.bind (run row17503Orientation.signs 5 0xa940a920907692a3a943)) = box17503_7_gram862_run24 := by decide +kernel

private theorem box17503_7_gram862_run : box17503_7_gram861_left.bind (run row17503Orientation.signs 29 0xa940a920907692a3a943a981978193819081a34140314310a28590a4918460524381408184a082a032a0a250a31050a8a0817081408187318031) = box17503_7_gram862_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa940a920907692a3a943a981978193819081a34140314310a28590a4918460524381408184a082a032a0a250a31050a8a0817081408187318031 box17503_7_gram862_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa940a920907692a3a943a981978193819081a34140314310a28590a4918460524381408184a082a032a0 box17503_7_gram862_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa940a920907692a3a943a981978193819081a34140314310a285 box17503_7_gram862_run16_eq (box17503_7_gram862_run24_eq)))

def box17503_7_gram862 : Tree 11 := .close 29 0xa940a920907692a3a943a981978193819081a34140314310a28590a4918460524381408184a082a032a0a250a31050a8a0817081408187318031
private theorem box17503_7_gram862_checked : box17503_7_gram862.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram861_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram862_run (by decide +kernel)

private def box17503_7_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram861_right.bind (run row17503Orientation.signs 8 0x9041a28591a482a0a980a2854081904184a082a0a25050a891a4a08140818031))).map Grid.toRows)
private def box17503_7_gram863_run0 : Option (Grid 11) := box17503_7_gram863_run0Rows.map Grid.ofRows
private theorem box17503_7_gram863_run0_eq : (box17503_7_gram861_right.bind (run row17503Orientation.signs 8 0x9041a28591a482a0a980a2854081904184a082a0a25050a891a4a08140818031)) = box17503_7_gram863_run0 := by decide +kernel

private def box17503_7_gram863_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram863_run0.bind (run row17503Orientation.signs 8 0x9041a28591a482a0a980a28540819041))).map Grid.toRows)
private def box17503_7_gram863_run8 : Option (Grid 11) := box17503_7_gram863_run8Rows.map Grid.ofRows
private theorem box17503_7_gram863_run8_eq : (box17503_7_gram863_run0.bind (run row17503Orientation.signs 8 0x9041a28591a482a0a980a28540819041)) = box17503_7_gram863_run8 := by decide +kernel

private theorem box17503_7_gram863_run : box17503_7_gram861_right.bind (run row17503Orientation.signs 16 0x9041a28591a482a0a980a2854081904184a082a0a25050a891a4a08140818031) = box17503_7_gram863_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x9041a28591a482a0a980a2854081904184a082a0a25050a891a4a08140818031 box17503_7_gram863_run0_eq (box17503_7_gram863_run8_eq)

private def box17503_7_gram863_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram863_run8 0 0 1 10 (184985290096838) false).map Grid.toRows)
private def box17503_7_gram863_left : Option (Grid 11) := box17503_7_gram863_leftRows.map Grid.ofRows
private theorem box17503_7_gram863_left_eq : splitChild? row17503Orientation.signs box17503_7_gram863_run8 0 0 1 10 (184985290096838) false = box17503_7_gram863_left := by decide +kernel

private def box17503_7_gram863_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram863_run8 0 0 1 10 (184985290096838) true).map Grid.toRows)
private def box17503_7_gram863_right : Option (Grid 11) := box17503_7_gram863_rightRows.map Grid.ofRows
private theorem box17503_7_gram863_right_eq : splitChild? row17503Orientation.signs box17503_7_gram863_run8 0 0 1 10 (184985290096838) true = box17503_7_gram863_right := by decide +kernel

private def box17503_7_gram864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram863_left.bind (run row17503Orientation.signs 8 0xa91091a490a4a094905292a1a9809580a920906292a1908121a0a980a285918460529081904184a082a050a891a440a1a081a980))).map Grid.toRows)
private def box17503_7_gram864_run0 : Option (Grid 11) := box17503_7_gram864_run0Rows.map Grid.ofRows
private theorem box17503_7_gram864_run0_eq : (box17503_7_gram863_left.bind (run row17503Orientation.signs 8 0xa91091a490a4a094905292a1a9809580a920906292a1908121a0a980a285918460529081904184a082a050a891a440a1a081a980)) = box17503_7_gram864_run0 := by decide +kernel

private def box17503_7_gram864_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram864_run0.bind (run row17503Orientation.signs 8 0xa91091a490a4a094905292a1a9809580a920906292a1908121a0a980a285918460529081))).map Grid.toRows)
private def box17503_7_gram864_run8 : Option (Grid 11) := box17503_7_gram864_run8Rows.map Grid.ofRows
private theorem box17503_7_gram864_run8_eq : (box17503_7_gram864_run0.bind (run row17503Orientation.signs 8 0xa91091a490a4a094905292a1a9809580a920906292a1908121a0a980a285918460529081)) = box17503_7_gram864_run8 := by decide +kernel

private def box17503_7_gram864_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram864_run8.bind (run row17503Orientation.signs 8 0xa91091a490a4a094905292a1a9809580a9209062))).map Grid.toRows)
private def box17503_7_gram864_run16 : Option (Grid 11) := box17503_7_gram864_run16Rows.map Grid.ofRows
private theorem box17503_7_gram864_run16_eq : (box17503_7_gram864_run8.bind (run row17503Orientation.signs 8 0xa91091a490a4a094905292a1a9809580a9209062)) = box17503_7_gram864_run16 := by decide +kernel

private def box17503_7_gram864_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram864_run16.bind (run row17503Orientation.signs 2 0xa91091a4))).map Grid.toRows)
private def box17503_7_gram864_run24 : Option (Grid 11) := box17503_7_gram864_run24Rows.map Grid.ofRows
private theorem box17503_7_gram864_run24_eq : (box17503_7_gram864_run16.bind (run row17503Orientation.signs 2 0xa91091a4)) = box17503_7_gram864_run24 := by decide +kernel

private theorem box17503_7_gram864_run : box17503_7_gram863_left.bind (run row17503Orientation.signs 26 0xa91091a490a4a094905292a1a9809580a920906292a1908121a0a980a285918460529081904184a082a050a891a440a1a081a980) = box17503_7_gram864_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa91091a490a4a094905292a1a9809580a920906292a1908121a0a980a285918460529081904184a082a050a891a440a1a081a980 box17503_7_gram864_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa91091a490a4a094905292a1a9809580a920906292a1908121a0a980a285918460529081 box17503_7_gram864_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa91091a490a4a094905292a1a9809580a9209062 box17503_7_gram864_run16_eq (box17503_7_gram864_run24_eq)))

def box17503_7_gram864 : Tree 11 := .close 26 0xa91091a490a4a094905292a1a9809580a920906292a1908121a0a980a285918460529081904184a082a050a891a440a1a081a980
private theorem box17503_7_gram864_checked : box17503_7_gram864.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram863_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram864_run (by decide +kernel)

private def box17503_7_gram865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram863_right.bind (run row17503Orientation.signs 8 0x908191a49041a98091a49041a98091a490629041a98091a49041a98091a46052a981904150a891a440a1a981a381a041))).map Grid.toRows)
private def box17503_7_gram865_run0 : Option (Grid 11) := box17503_7_gram865_run0Rows.map Grid.ofRows
private theorem box17503_7_gram865_run0_eq : (box17503_7_gram863_right.bind (run row17503Orientation.signs 8 0x908191a49041a98091a49041a98091a490629041a98091a49041a98091a46052a981904150a891a440a1a981a381a041)) = box17503_7_gram865_run0 := by decide +kernel

private def box17503_7_gram865_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram865_run0.bind (run row17503Orientation.signs 8 0x908191a49041a98091a49041a98091a490629041a98091a49041a98091a46052))).map Grid.toRows)
private def box17503_7_gram865_run8 : Option (Grid 11) := box17503_7_gram865_run8Rows.map Grid.ofRows
private theorem box17503_7_gram865_run8_eq : (box17503_7_gram865_run0.bind (run row17503Orientation.signs 8 0x908191a49041a98091a49041a98091a490629041a98091a49041a98091a46052)) = box17503_7_gram865_run8 := by decide +kernel

private def box17503_7_gram865_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram865_run8.bind (run row17503Orientation.signs 8 0x908191a49041a98091a49041a98091a4))).map Grid.toRows)
private def box17503_7_gram865_run16 : Option (Grid 11) := box17503_7_gram865_run16Rows.map Grid.ofRows
private theorem box17503_7_gram865_run16_eq : (box17503_7_gram865_run8.bind (run row17503Orientation.signs 8 0x908191a49041a98091a49041a98091a4)) = box17503_7_gram865_run16 := by decide +kernel

private theorem box17503_7_gram865_run : box17503_7_gram863_right.bind (run row17503Orientation.signs 24 0x908191a49041a98091a49041a98091a490629041a98091a49041a98091a46052a981904150a891a440a1a981a381a041) = box17503_7_gram865_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x908191a49041a98091a49041a98091a490629041a98091a49041a98091a46052a981904150a891a440a1a981a381a041 box17503_7_gram865_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x908191a49041a98091a49041a98091a490629041a98091a49041a98091a46052 box17503_7_gram865_run8_eq (box17503_7_gram865_run16_eq))

private def box17503_7_gram865_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram865_run16 0 0 8 10 (-83614375205029) false).map Grid.toRows)
private def box17503_7_gram865_left : Option (Grid 11) := box17503_7_gram865_leftRows.map Grid.ofRows
private theorem box17503_7_gram865_left_eq : splitChild? row17503Orientation.signs box17503_7_gram865_run16 0 0 8 10 (-83614375205029) false = box17503_7_gram865_left := by decide +kernel

private def box17503_7_gram865_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram865_run16 0 0 8 10 (-83614375205029) true).map Grid.toRows)
private def box17503_7_gram865_right : Option (Grid 11) := box17503_7_gram865_rightRows.map Grid.ofRows
private theorem box17503_7_gram865_right_eq : splitChild? row17503Orientation.signs box17503_7_gram865_run16 0 0 8 10 (-83614375205029) true = box17503_7_gram865_right := by decide +kernel

private def box17503_7_gram866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram865_left.bind (run row17503Orientation.signs 8 0x92a39381321091a421a0a980a28584a1))).map Grid.toRows)
private def box17503_7_gram866_run0 : Option (Grid 11) := box17503_7_gram866_run0Rows.map Grid.ofRows
private theorem box17503_7_gram866_run0_eq : (box17503_7_gram865_left.bind (run row17503Orientation.signs 8 0x92a39381321091a421a0a980a28584a1)) = box17503_7_gram866_run0 := by decide +kernel

private theorem box17503_7_gram866_run : box17503_7_gram865_left.bind (run row17503Orientation.signs 8 0x92a39381321091a421a0a980a28584a1) = box17503_7_gram866_run0 :=
  box17503_7_gram866_run0_eq

private def box17503_7_gram866_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram866_run0 0 0 1 8 (87139180771916) false).map Grid.toRows)
private def box17503_7_gram866_left : Option (Grid 11) := box17503_7_gram866_leftRows.map Grid.ofRows
private theorem box17503_7_gram866_left_eq : splitChild? row17503Orientation.signs box17503_7_gram866_run0 0 0 1 8 (87139180771916) false = box17503_7_gram866_left := by decide +kernel

private def box17503_7_gram866_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram866_run0 0 0 1 8 (87139180771916) true).map Grid.toRows)
private def box17503_7_gram866_right : Option (Grid 11) := box17503_7_gram866_rightRows.map Grid.ofRows
private theorem box17503_7_gram866_right_eq : splitChild? row17503Orientation.signs box17503_7_gram866_run0 0 0 1 8 (87139180771916) true = box17503_7_gram866_right := by decide +kernel

private def box17503_7_gram867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram866_left.bind (run row17503Orientation.signs 8 0x90a290529281908182a021a09580a920918492a384a1a381a08190818031))).map Grid.toRows)
private def box17503_7_gram867_run0 : Option (Grid 11) := box17503_7_gram867_run0Rows.map Grid.ofRows
private theorem box17503_7_gram867_run0_eq : (box17503_7_gram866_left.bind (run row17503Orientation.signs 8 0x90a290529281908182a021a09580a920918492a384a1a381a08190818031)) = box17503_7_gram867_run0 := by decide +kernel

private def box17503_7_gram867_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram867_run0.bind (run row17503Orientation.signs 7 0x90a290529281908182a021a09580))).map Grid.toRows)
private def box17503_7_gram867_run8 : Option (Grid 11) := box17503_7_gram867_run8Rows.map Grid.ofRows
private theorem box17503_7_gram867_run8_eq : (box17503_7_gram867_run0.bind (run row17503Orientation.signs 7 0x90a290529281908182a021a09580)) = box17503_7_gram867_run8 := by decide +kernel

private theorem box17503_7_gram867_run : box17503_7_gram866_left.bind (run row17503Orientation.signs 15 0x90a290529281908182a021a09580a920918492a384a1a381a08190818031) = box17503_7_gram867_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x90a290529281908182a021a09580a920918492a384a1a381a08190818031 box17503_7_gram867_run0_eq (box17503_7_gram867_run8_eq)

def box17503_7_gram867 : Tree 11 := .close 15 0x90a290529281908182a021a09580a920918492a384a1a381a08190818031
private theorem box17503_7_gram867_checked : box17503_7_gram867.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram866_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram867_run (by decide +kernel)

private def box17503_7_gram868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram866_right.bind (run row17503Orientation.signs 8 0xa094a94393a290a290524381908140819180a92091a492a3a943906284a1a38193814381908180319580))).map Grid.toRows)
private def box17503_7_gram868_run0 : Option (Grid 11) := box17503_7_gram868_run0Rows.map Grid.ofRows
private theorem box17503_7_gram868_run0_eq : (box17503_7_gram866_right.bind (run row17503Orientation.signs 8 0xa094a94393a290a290524381908140819180a92091a492a3a943906284a1a38193814381908180319580)) = box17503_7_gram868_run0 := by decide +kernel

private def box17503_7_gram868_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram868_run0.bind (run row17503Orientation.signs 8 0xa094a94393a290a290524381908140819180a92091a492a3a943))).map Grid.toRows)
private def box17503_7_gram868_run8 : Option (Grid 11) := box17503_7_gram868_run8Rows.map Grid.ofRows
private theorem box17503_7_gram868_run8_eq : (box17503_7_gram868_run0.bind (run row17503Orientation.signs 8 0xa094a94393a290a290524381908140819180a92091a492a3a943)) = box17503_7_gram868_run8 := by decide +kernel

private def box17503_7_gram868_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram868_run8.bind (run row17503Orientation.signs 5 0xa094a94393a290a29052))).map Grid.toRows)
private def box17503_7_gram868_run16 : Option (Grid 11) := box17503_7_gram868_run16Rows.map Grid.ofRows
private theorem box17503_7_gram868_run16_eq : (box17503_7_gram868_run8.bind (run row17503Orientation.signs 5 0xa094a94393a290a29052)) = box17503_7_gram868_run16 := by decide +kernel

private theorem box17503_7_gram868_run : box17503_7_gram866_right.bind (run row17503Orientation.signs 21 0xa094a94393a290a290524381908140819180a92091a492a3a943906284a1a38193814381908180319580) = box17503_7_gram868_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa094a94393a290a290524381908140819180a92091a492a3a943906284a1a38193814381908180319580 box17503_7_gram868_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa094a94393a290a290524381908140819180a92091a492a3a943 box17503_7_gram868_run8_eq (box17503_7_gram868_run16_eq))

def box17503_7_gram868 : Tree 11 := .close 21 0xa094a94393a290a290524381908140819180a92091a492a3a943906284a1a38193814381908180319580
private theorem box17503_7_gram868_checked : box17503_7_gram868.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram866_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram868_run (by decide +kernel)

def box17503_7_gram866 : Tree 11 := .split 8 0x92a39381321091a421a0a980a28584a1 1 8 (87139180771916) box17503_7_gram867 box17503_7_gram868
private theorem box17503_7_gram866_checked : box17503_7_gram866.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram865_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram866_run box17503_7_gram866_left_eq box17503_7_gram866_right_eq box17503_7_gram867_checked box17503_7_gram868_checked

private def box17503_7_gram869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram865_right.bind (run row17503Orientation.signs 8 0x90a2905292a1908121a0a920a285918492a3a94393814381908184a082a032a09580a310431091a440a1a081a980))).map Grid.toRows)
private def box17503_7_gram869_run0 : Option (Grid 11) := box17503_7_gram869_run0Rows.map Grid.ofRows
private theorem box17503_7_gram869_run0_eq : (box17503_7_gram865_right.bind (run row17503Orientation.signs 8 0x90a2905292a1908121a0a920a285918492a3a94393814381908184a082a032a09580a310431091a440a1a081a980)) = box17503_7_gram869_run0 := by decide +kernel

private def box17503_7_gram869_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram869_run0.bind (run row17503Orientation.signs 8 0x90a2905292a1908121a0a920a285918492a3a94393814381908184a082a0))).map Grid.toRows)
private def box17503_7_gram869_run8 : Option (Grid 11) := box17503_7_gram869_run8Rows.map Grid.ofRows
private theorem box17503_7_gram869_run8_eq : (box17503_7_gram869_run0.bind (run row17503Orientation.signs 8 0x90a2905292a1908121a0a920a285918492a3a94393814381908184a082a0)) = box17503_7_gram869_run8 := by decide +kernel

private def box17503_7_gram869_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram869_run8.bind (run row17503Orientation.signs 7 0x90a2905292a1908121a0a920a285))).map Grid.toRows)
private def box17503_7_gram869_run16 : Option (Grid 11) := box17503_7_gram869_run16Rows.map Grid.ofRows
private theorem box17503_7_gram869_run16_eq : (box17503_7_gram869_run8.bind (run row17503Orientation.signs 7 0x90a2905292a1908121a0a920a285)) = box17503_7_gram869_run16 := by decide +kernel

private theorem box17503_7_gram869_run : box17503_7_gram865_right.bind (run row17503Orientation.signs 23 0x90a2905292a1908121a0a920a285918492a3a94393814381908184a082a032a09580a310431091a440a1a081a980) = box17503_7_gram869_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x90a2905292a1908121a0a920a285918492a3a94393814381908184a082a032a09580a310431091a440a1a081a980 box17503_7_gram869_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x90a2905292a1908121a0a920a285918492a3a94393814381908184a082a0 box17503_7_gram869_run8_eq (box17503_7_gram869_run16_eq))

def box17503_7_gram869 : Tree 11 := .close 23 0x90a2905292a1908121a0a920a285918492a3a94393814381908184a082a032a09580a310431091a440a1a081a980
private theorem box17503_7_gram869_checked : box17503_7_gram869.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram865_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram869_run (by decide +kernel)

def box17503_7_gram865 : Tree 11 := .split 24 0x908191a49041a98091a49041a98091a490629041a98091a49041a98091a46052a981904150a891a440a1a981a381a041 8 10 (-83614375205029) box17503_7_gram866 box17503_7_gram869
private theorem box17503_7_gram865_checked : box17503_7_gram865.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram863_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram865_run box17503_7_gram865_left_eq box17503_7_gram865_right_eq box17503_7_gram866_checked box17503_7_gram869_checked

def box17503_7_gram863 : Tree 11 := .split 16 0x9041a28591a482a0a980a2854081904184a082a0a25050a891a4a08140818031 1 10 (184985290096838) box17503_7_gram864 box17503_7_gram865
private theorem box17503_7_gram863_checked : box17503_7_gram863.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram861_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram863_run box17503_7_gram863_left_eq box17503_7_gram863_right_eq box17503_7_gram864_checked box17503_7_gram865_checked

def box17503_7_gram861 : Tree 11 := .split 0 0x0 1 8 (74859461473427) box17503_7_gram862 box17503_7_gram863
private theorem box17503_7_gram861_checked : box17503_7_gram861.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram860_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram861_run box17503_7_gram861_left_eq box17503_7_gram861_right_eq box17503_7_gram862_checked box17503_7_gram863_checked

private def box17503_7_gram870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram860_right.bind (run row17503Orientation.signs 8 0x918443819081843140314310a285918484a082a032a0a2859041403182a0a2859184438184a082a0a310431040a1a081))).map Grid.toRows)
private def box17503_7_gram870_run0 : Option (Grid 11) := box17503_7_gram870_run0Rows.map Grid.ofRows
private theorem box17503_7_gram870_run0_eq : (box17503_7_gram860_right.bind (run row17503Orientation.signs 8 0x918443819081843140314310a285918484a082a032a0a2859041403182a0a2859184438184a082a0a310431040a1a081)) = box17503_7_gram870_run0 := by decide +kernel

private def box17503_7_gram870_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram870_run0.bind (run row17503Orientation.signs 8 0x918443819081843140314310a285918484a082a032a0a2859041403182a0a285))).map Grid.toRows)
private def box17503_7_gram870_run8 : Option (Grid 11) := box17503_7_gram870_run8Rows.map Grid.ofRows
private theorem box17503_7_gram870_run8_eq : (box17503_7_gram870_run0.bind (run row17503Orientation.signs 8 0x918443819081843140314310a285918484a082a032a0a2859041403182a0a285)) = box17503_7_gram870_run8 := by decide +kernel

private def box17503_7_gram870_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram870_run8.bind (run row17503Orientation.signs 8 0x918443819081843140314310a2859184))).map Grid.toRows)
private def box17503_7_gram870_run16 : Option (Grid 11) := box17503_7_gram870_run16Rows.map Grid.ofRows
private theorem box17503_7_gram870_run16_eq : (box17503_7_gram870_run8.bind (run row17503Orientation.signs 8 0x918443819081843140314310a2859184)) = box17503_7_gram870_run16 := by decide +kernel

private theorem box17503_7_gram870_run : box17503_7_gram860_right.bind (run row17503Orientation.signs 24 0x918443819081843140314310a285918484a082a032a0a2859041403182a0a2859184438184a082a0a310431040a1a081) = box17503_7_gram870_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x918443819081843140314310a285918484a082a032a0a2859041403182a0a2859184438184a082a0a310431040a1a081 box17503_7_gram870_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x918443819081843140314310a285918484a082a032a0a2859041403182a0a285 box17503_7_gram870_run8_eq (box17503_7_gram870_run16_eq))

private def box17503_7_gram870_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram870_run16 0 0 1 8 (74859461473427) false).map Grid.toRows)
private def box17503_7_gram870_left : Option (Grid 11) := box17503_7_gram870_leftRows.map Grid.ofRows
private theorem box17503_7_gram870_left_eq : splitChild? row17503Orientation.signs box17503_7_gram870_run16 0 0 1 8 (74859461473427) false = box17503_7_gram870_left := by decide +kernel

private def box17503_7_gram870_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram870_run16 0 0 1 8 (74859461473427) true).map Grid.toRows)
private def box17503_7_gram870_right : Option (Grid 11) := box17503_7_gram870_rightRows.map Grid.ofRows
private theorem box17503_7_gram870_right_eq : splitChild? row17503Orientation.signs box17503_7_gram870_run16 0 0 1 8 (74859461473427) true = box17503_7_gram870_right := by decide +kernel

private def box17503_7_gram871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram870_left.bind (run row17503Orientation.signs 6 0x8041403184a04381a0818031))).map Grid.toRows)
private def box17503_7_gram871_run0 : Option (Grid 11) := box17503_7_gram871_run0Rows.map Grid.ofRows
private theorem box17503_7_gram871_run0_eq : (box17503_7_gram870_left.bind (run row17503Orientation.signs 6 0x8041403184a04381a0818031)) = box17503_7_gram871_run0 := by decide +kernel

private theorem box17503_7_gram871_run : box17503_7_gram870_left.bind (run row17503Orientation.signs 6 0x8041403184a04381a0818031) = box17503_7_gram871_run0 :=
  box17503_7_gram871_run0_eq

def box17503_7_gram871 : Tree 11 := .close 6 0x8041403184a04381a0818031
private theorem box17503_7_gram871_checked : box17503_7_gram871.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram870_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram871_run (by decide +kernel)

private def box17503_7_gram872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram870_right.bind (run row17503Orientation.signs 8 0x9321918021303210219891a4829432949243905293814381843184a042a021a0a9803240a92043104298a2859285918490626052438190818431403184a082a042a09580431050a8918492a393814381a0819081843180314031a9804310))).map Grid.toRows)
private def box17503_7_gram872_run0 : Option (Grid 11) := box17503_7_gram872_run0Rows.map Grid.ofRows
private theorem box17503_7_gram872_run0_eq : (box17503_7_gram870_right.bind (run row17503Orientation.signs 8 0x9321918021303210219891a4829432949243905293814381843184a042a021a0a9803240a92043104298a2859285918490626052438190818431403184a082a042a09580431050a8918492a393814381a0819081843180314031a9804310)) = box17503_7_gram872_run0 := by decide +kernel

private def box17503_7_gram872_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram872_run0.bind (run row17503Orientation.signs 8 0x9321918021303210219891a4829432949243905293814381843184a042a021a0a9803240a92043104298a2859285918490626052438190818431403184a082a042a09580431050a8918492a39381))).map Grid.toRows)
private def box17503_7_gram872_run8 : Option (Grid 11) := box17503_7_gram872_run8Rows.map Grid.ofRows
private theorem box17503_7_gram872_run8_eq : (box17503_7_gram872_run0.bind (run row17503Orientation.signs 8 0x9321918021303210219891a4829432949243905293814381843184a042a021a0a9803240a92043104298a2859285918490626052438190818431403184a082a042a09580431050a8918492a39381)) = box17503_7_gram872_run8 := by decide +kernel

private def box17503_7_gram872_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram872_run8.bind (run row17503Orientation.signs 8 0x9321918021303210219891a4829432949243905293814381843184a042a021a0a9803240a92043104298a2859285918490626052438190818431403184a0))).map Grid.toRows)
private def box17503_7_gram872_run16 : Option (Grid 11) := box17503_7_gram872_run16Rows.map Grid.ofRows
private theorem box17503_7_gram872_run16_eq : (box17503_7_gram872_run8.bind (run row17503Orientation.signs 8 0x9321918021303210219891a4829432949243905293814381843184a042a021a0a9803240a92043104298a2859285918490626052438190818431403184a0)) = box17503_7_gram872_run16 := by decide +kernel

private def box17503_7_gram872_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram872_run16.bind (run row17503Orientation.signs 8 0x9321918021303210219891a4829432949243905293814381843184a042a021a0a9803240a92043104298a2859285))).map Grid.toRows)
private def box17503_7_gram872_run24 : Option (Grid 11) := box17503_7_gram872_run24Rows.map Grid.ofRows
private theorem box17503_7_gram872_run24_eq : (box17503_7_gram872_run16.bind (run row17503Orientation.signs 8 0x9321918021303210219891a4829432949243905293814381843184a042a021a0a9803240a92043104298a2859285)) = box17503_7_gram872_run24 := by decide +kernel

private def box17503_7_gram872_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram872_run24.bind (run row17503Orientation.signs 8 0x9321918021303210219891a4829432949243905293814381843184a042a0))).map Grid.toRows)
private def box17503_7_gram872_run32 : Option (Grid 11) := box17503_7_gram872_run32Rows.map Grid.ofRows
private theorem box17503_7_gram872_run32_eq : (box17503_7_gram872_run24.bind (run row17503Orientation.signs 8 0x9321918021303210219891a4829432949243905293814381843184a042a0)) = box17503_7_gram872_run32 := by decide +kernel

private def box17503_7_gram872_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram872_run32.bind (run row17503Orientation.signs 7 0x9321918021303210219891a48294))).map Grid.toRows)
private def box17503_7_gram872_run40 : Option (Grid 11) := box17503_7_gram872_run40Rows.map Grid.ofRows
private theorem box17503_7_gram872_run40_eq : (box17503_7_gram872_run32.bind (run row17503Orientation.signs 7 0x9321918021303210219891a48294)) = box17503_7_gram872_run40 := by decide +kernel

private theorem box17503_7_gram872_run : box17503_7_gram870_right.bind (run row17503Orientation.signs 47 0x9321918021303210219891a4829432949243905293814381843184a042a021a0a9803240a92043104298a2859285918490626052438190818431403184a082a042a09580431050a8918492a393814381a0819081843180314031a9804310) = box17503_7_gram872_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x9321918021303210219891a4829432949243905293814381843184a042a021a0a9803240a92043104298a2859285918490626052438190818431403184a082a042a09580431050a8918492a393814381a0819081843180314031a9804310 box17503_7_gram872_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x9321918021303210219891a4829432949243905293814381843184a042a021a0a9803240a92043104298a2859285918490626052438190818431403184a082a042a09580431050a8918492a39381 box17503_7_gram872_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x9321918021303210219891a4829432949243905293814381843184a042a021a0a9803240a92043104298a2859285918490626052438190818431403184a0 box17503_7_gram872_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x9321918021303210219891a4829432949243905293814381843184a042a021a0a9803240a92043104298a2859285 box17503_7_gram872_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x9321918021303210219891a4829432949243905293814381843184a042a0 box17503_7_gram872_run32_eq (box17503_7_gram872_run40_eq)))))

def box17503_7_gram872 : Tree 11 := .close 47 0x9321918021303210219891a4829432949243905293814381843184a042a021a0a9803240a92043104298a2859285918490626052438190818431403184a082a042a09580431050a8918492a393814381a0819081843180314031a9804310
private theorem box17503_7_gram872_checked : box17503_7_gram872.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram870_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram872_run (by decide +kernel)

def box17503_7_gram870 : Tree 11 := .split 24 0x918443819081843140314310a285918484a082a032a0a2859041403182a0a2859184438184a082a0a310431040a1a081 1 8 (74859461473427) box17503_7_gram871 box17503_7_gram872
private theorem box17503_7_gram870_checked : box17503_7_gram870.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram860_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram870_run box17503_7_gram870_left_eq box17503_7_gram870_right_eq box17503_7_gram871_checked box17503_7_gram872_checked

def box17503_7_gram860 : Tree 11 := .split 2 0xa041a031 8 10 (-70943010843553) box17503_7_gram861 box17503_7_gram870
private theorem box17503_7_gram860_checked : box17503_7_gram860.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram852_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram860_run box17503_7_gram860_left_eq box17503_7_gram860_right_eq box17503_7_gram861_checked box17503_7_gram870_checked

def box17503_7_gram852 : Tree 11 := .split 1 0x8031 1 10 (172313925735362) box17503_7_gram853 box17503_7_gram860
private theorem box17503_7_gram852_checked : box17503_7_gram852.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram850_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram852_run box17503_7_gram852_left_eq box17503_7_gram852_right_eq box17503_7_gram853_checked box17503_7_gram860_checked

def box17503_7_gram850 : Tree 11 := .split 0 0x0 1 8 (50300022876450) box17503_7_gram851 box17503_7_gram852
private theorem box17503_7_gram850_checked : box17503_7_gram850.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram849_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram850_run box17503_7_gram850_left_eq box17503_7_gram850_right_eq box17503_7_gram851_checked box17503_7_gram852_checked

private theorem box17503_7_gram873_run : box17503_7_gram849_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram849_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram849_right

private def box17503_7_gram873_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram849_right 0 0 1 8 (50300022876450) false).map Grid.toRows)
private def box17503_7_gram873_left : Option (Grid 11) := box17503_7_gram873_leftRows.map Grid.ofRows
private theorem box17503_7_gram873_left_eq : splitChild? row17503Orientation.signs box17503_7_gram849_right 0 0 1 8 (50300022876450) false = box17503_7_gram873_left := by decide +kernel

private def box17503_7_gram873_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram849_right 0 0 1 8 (50300022876450) true).map Grid.toRows)
private def box17503_7_gram873_right : Option (Grid 11) := box17503_7_gram873_rightRows.map Grid.ofRows
private theorem box17503_7_gram873_right_eq : splitChild? row17503Orientation.signs box17503_7_gram849_right 0 0 1 8 (50300022876450) true = box17503_7_gram873_right := by decide +kernel

private def box17503_7_gram874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram873_left.bind (run row17503Orientation.signs 4 0xa180a14040a1a081))).map Grid.toRows)
private def box17503_7_gram874_run0 : Option (Grid 11) := box17503_7_gram874_run0Rows.map Grid.ofRows
private theorem box17503_7_gram874_run0_eq : (box17503_7_gram873_left.bind (run row17503Orientation.signs 4 0xa180a14040a1a081)) = box17503_7_gram874_run0 := by decide +kernel

private theorem box17503_7_gram874_run : box17503_7_gram873_left.bind (run row17503Orientation.signs 4 0xa180a14040a1a081) = box17503_7_gram874_run0 :=
  box17503_7_gram874_run0_eq

def box17503_7_gram874 : Tree 11 := .close 4 0xa180a14040a1a081
private theorem box17503_7_gram874_checked : box17503_7_gram874.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram873_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram874_run (by decide +kernel)

private def box17503_7_gram875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram873_right.bind (run row17503Orientation.signs 8 0x9052923132a09580a25050a893849184a084a081a34180418431403184a0a180a840a1404310a04180418431403184a0a1804310908481434381a04180418431403184a0a180431043818041403184a04310438190418041403184a043104381408184a040a1a081a0838031))).map Grid.toRows)
private def box17503_7_gram875_run0 : Option (Grid 11) := box17503_7_gram875_run0Rows.map Grid.ofRows
private theorem box17503_7_gram875_run0_eq : (box17503_7_gram873_right.bind (run row17503Orientation.signs 8 0x9052923132a09580a25050a893849184a084a081a34180418431403184a0a180a840a1404310a04180418431403184a0a1804310908481434381a04180418431403184a0a180431043818041403184a04310438190418041403184a043104381408184a040a1a081a0838031)) = box17503_7_gram875_run0 := by decide +kernel

private def box17503_7_gram875_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram875_run0.bind (run row17503Orientation.signs 8 0x9052923132a09580a25050a893849184a084a081a34180418431403184a0a180a840a1404310a04180418431403184a0a1804310908481434381a04180418431403184a0a180431043818041403184a04310438190418041403184a0))).map Grid.toRows)
private def box17503_7_gram875_run8 : Option (Grid 11) := box17503_7_gram875_run8Rows.map Grid.ofRows
private theorem box17503_7_gram875_run8_eq : (box17503_7_gram875_run0.bind (run row17503Orientation.signs 8 0x9052923132a09580a25050a893849184a084a081a34180418431403184a0a180a840a1404310a04180418431403184a0a1804310908481434381a04180418431403184a0a180431043818041403184a04310438190418041403184a0)) = box17503_7_gram875_run8 := by decide +kernel

private def box17503_7_gram875_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram875_run8.bind (run row17503Orientation.signs 8 0x9052923132a09580a25050a893849184a084a081a34180418431403184a0a180a840a1404310a04180418431403184a0a1804310908481434381a04180418431403184a0a180431043818041))).map Grid.toRows)
private def box17503_7_gram875_run16 : Option (Grid 11) := box17503_7_gram875_run16Rows.map Grid.ofRows
private theorem box17503_7_gram875_run16_eq : (box17503_7_gram875_run8.bind (run row17503Orientation.signs 8 0x9052923132a09580a25050a893849184a084a081a34180418431403184a0a180a840a1404310a04180418431403184a0a1804310908481434381a04180418431403184a0a180431043818041)) = box17503_7_gram875_run16 := by decide +kernel

private def box17503_7_gram875_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram875_run16.bind (run row17503Orientation.signs 8 0x9052923132a09580a25050a893849184a084a081a34180418431403184a0a180a840a1404310a04180418431403184a0a1804310908481434381a041))).map Grid.toRows)
private def box17503_7_gram875_run24 : Option (Grid 11) := box17503_7_gram875_run24Rows.map Grid.ofRows
private theorem box17503_7_gram875_run24_eq : (box17503_7_gram875_run16.bind (run row17503Orientation.signs 8 0x9052923132a09580a25050a893849184a084a081a34180418431403184a0a180a840a1404310a04180418431403184a0a1804310908481434381a041)) = box17503_7_gram875_run24 := by decide +kernel

private def box17503_7_gram875_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram875_run24.bind (run row17503Orientation.signs 8 0x9052923132a09580a25050a893849184a084a081a34180418431403184a0a180a840a1404310a04180418431))).map Grid.toRows)
private def box17503_7_gram875_run32 : Option (Grid 11) := box17503_7_gram875_run32Rows.map Grid.ofRows
private theorem box17503_7_gram875_run32_eq : (box17503_7_gram875_run24.bind (run row17503Orientation.signs 8 0x9052923132a09580a25050a893849184a084a081a34180418431403184a0a180a840a1404310a04180418431)) = box17503_7_gram875_run32 := by decide +kernel

private def box17503_7_gram875_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram875_run32.bind (run row17503Orientation.signs 8 0x9052923132a09580a25050a893849184a084a081a341804184314031))).map Grid.toRows)
private def box17503_7_gram875_run40 : Option (Grid 11) := box17503_7_gram875_run40Rows.map Grid.ofRows
private theorem box17503_7_gram875_run40_eq : (box17503_7_gram875_run32.bind (run row17503Orientation.signs 8 0x9052923132a09580a25050a893849184a084a081a341804184314031)) = box17503_7_gram875_run40 := by decide +kernel

private def box17503_7_gram875_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram875_run40.bind (run row17503Orientation.signs 6 0x9052923132a09580a25050a8))).map Grid.toRows)
private def box17503_7_gram875_run48 : Option (Grid 11) := box17503_7_gram875_run48Rows.map Grid.ofRows
private theorem box17503_7_gram875_run48_eq : (box17503_7_gram875_run40.bind (run row17503Orientation.signs 6 0x9052923132a09580a25050a8)) = box17503_7_gram875_run48 := by decide +kernel

private theorem box17503_7_gram875_run : box17503_7_gram873_right.bind (run row17503Orientation.signs 54 0x9052923132a09580a25050a893849184a084a081a34180418431403184a0a180a840a1404310a04180418431403184a0a1804310908481434381a04180418431403184a0a180431043818041403184a04310438190418041403184a043104381408184a040a1a081a0838031) = box17503_7_gram875_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0x9052923132a09580a25050a893849184a084a081a34180418431403184a0a180a840a1404310a04180418431403184a0a1804310908481434381a04180418431403184a0a180431043818041403184a04310438190418041403184a043104381408184a040a1a081a0838031 box17503_7_gram875_run0_eq (run_from_eq row17503Orientation.signs 8 38 0x9052923132a09580a25050a893849184a084a081a34180418431403184a0a180a840a1404310a04180418431403184a0a1804310908481434381a04180418431403184a0a180431043818041403184a04310438190418041403184a0 box17503_7_gram875_run8_eq (run_from_eq row17503Orientation.signs 8 30 0x9052923132a09580a25050a893849184a084a081a34180418431403184a0a180a840a1404310a04180418431403184a0a1804310908481434381a04180418431403184a0a180431043818041 box17503_7_gram875_run16_eq (run_from_eq row17503Orientation.signs 8 22 0x9052923132a09580a25050a893849184a084a081a34180418431403184a0a180a840a1404310a04180418431403184a0a1804310908481434381a041 box17503_7_gram875_run24_eq (run_from_eq row17503Orientation.signs 8 14 0x9052923132a09580a25050a893849184a084a081a34180418431403184a0a180a840a1404310a04180418431 box17503_7_gram875_run32_eq (run_from_eq row17503Orientation.signs 8 6 0x9052923132a09580a25050a893849184a084a081a341804184314031 box17503_7_gram875_run40_eq (box17503_7_gram875_run48_eq))))))

def box17503_7_gram875 : Tree 11 := .close 54 0x9052923132a09580a25050a893849184a084a081a34180418431403184a0a180a840a1404310a04180418431403184a0a1804310908481434381a04180418431403184a0a180431043818041403184a04310438190418041403184a043104381408184a040a1a081a0838031
private theorem box17503_7_gram875_checked : box17503_7_gram875.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram873_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram875_run (by decide +kernel)

def box17503_7_gram873 : Tree 11 := .split 0 0x0 1 8 (50300022876450) box17503_7_gram874 box17503_7_gram875
private theorem box17503_7_gram873_checked : box17503_7_gram873.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram849_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram873_run box17503_7_gram873_left_eq box17503_7_gram873_right_eq box17503_7_gram874_checked box17503_7_gram875_checked

def box17503_7_gram849 : Tree 11 := .split 1 0xa041 8 10 (-45600282120600) box17503_7_gram850 box17503_7_gram873
private theorem box17503_7_gram849_checked : box17503_7_gram849.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram831_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram849_run box17503_7_gram849_left_eq box17503_7_gram849_right_eq box17503_7_gram850_checked box17503_7_gram873_checked

def box17503_7_gram831 : Tree 11 := .split 1 0x8731 1 10 (146971197012409) box17503_7_gram832 box17503_7_gram849
theorem box17503_7_gram831_checked : box17503_7_gram831.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram830_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram831_run box17503_7_gram831_left_eq box17503_7_gram831_right_eq box17503_7_gram832_checked box17503_7_gram849_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
