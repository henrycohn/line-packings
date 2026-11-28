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
private theorem box17503_7_gram383_run : box17503_7_gram321_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram321_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram321_right

private def box17503_7_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram321_right 0 0 1 10 (45600282120599) false).map Grid.toRows)
private def box17503_7_gram383_left : Option (Grid 11) := box17503_7_gram383_leftRows.map Grid.ofRows
private theorem box17503_7_gram383_left_eq : splitChild? row17503Orientation.signs box17503_7_gram321_right 0 0 1 10 (45600282120599) false = box17503_7_gram383_left := by decide +kernel

private def box17503_7_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram321_right 0 0 1 10 (45600282120599) true).map Grid.toRows)
private def box17503_7_gram383_right : Option (Grid 11) := box17503_7_gram383_rightRows.map Grid.ofRows
private theorem box17503_7_gram383_right_eq : splitChild? row17503Orientation.signs box17503_7_gram321_right 0 0 1 10 (45600282120599) true = box17503_7_gram383_right := by decide +kernel

private def box17503_7_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram383_left.bind (run row17503Orientation.signs 6 0xa831a387a87387a1a381a371))).map Grid.toRows)
private def box17503_7_gram384_run0 : Option (Grid 11) := box17503_7_gram384_run0Rows.map Grid.ofRows
private theorem box17503_7_gram384_run0_eq : (box17503_7_gram383_left.bind (run row17503Orientation.signs 6 0xa831a387a87387a1a381a371)) = box17503_7_gram384_run0 := by decide +kernel

private theorem box17503_7_gram384_run : box17503_7_gram383_left.bind (run row17503Orientation.signs 6 0xa831a387a87387a1a381a371) = box17503_7_gram384_run0 :=
  box17503_7_gram384_run0_eq

def box17503_7_gram384 : Tree 11 := .close 6 0xa831a387a87387a1a381a371
private theorem box17503_7_gram384_checked : box17503_7_gram384.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram383_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram384_run (by decide +kernel)

private theorem box17503_7_gram385_run : box17503_7_gram383_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram383_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram383_right

private def box17503_7_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram383_right 0 0 1 8 (148537777264360) false).map Grid.toRows)
private def box17503_7_gram385_left : Option (Grid 11) := box17503_7_gram385_leftRows.map Grid.ofRows
private theorem box17503_7_gram385_left_eq : splitChild? row17503Orientation.signs box17503_7_gram383_right 0 0 1 8 (148537777264360) false = box17503_7_gram385_left := by decide +kernel

private def box17503_7_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram383_right 0 0 1 8 (148537777264360) true).map Grid.toRows)
private def box17503_7_gram385_right : Option (Grid 11) := box17503_7_gram385_rightRows.map Grid.ofRows
private theorem box17503_7_gram385_right_eq : splitChild? row17503Orientation.signs box17503_7_gram383_right 0 0 1 8 (148537777264360) true = box17503_7_gram385_right := by decide +kernel

private def box17503_7_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram385_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_7_gram386_run0 : Option (Grid 11) := box17503_7_gram386_run0Rows.map Grid.ofRows
private theorem box17503_7_gram386_run0_eq : (box17503_7_gram385_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_7_gram386_run0 := by decide +kernel

private theorem box17503_7_gram386_run : box17503_7_gram385_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_7_gram386_run0 :=
  box17503_7_gram386_run0_eq

def box17503_7_gram386 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_7_gram386_checked : box17503_7_gram386.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram385_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram386_run (by decide +kernel)

private theorem box17503_7_gram387_run : box17503_7_gram385_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram385_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram385_right

private def box17503_7_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram385_right 0 0 8 10 (-20257553397647) false).map Grid.toRows)
private def box17503_7_gram387_left : Option (Grid 11) := box17503_7_gram387_leftRows.map Grid.ofRows
private theorem box17503_7_gram387_left_eq : splitChild? row17503Orientation.signs box17503_7_gram385_right 0 0 8 10 (-20257553397647) false = box17503_7_gram387_left := by decide +kernel

private def box17503_7_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram385_right 0 0 8 10 (-20257553397647) true).map Grid.toRows)
private def box17503_7_gram387_right : Option (Grid 11) := box17503_7_gram387_rightRows.map Grid.ofRows
private theorem box17503_7_gram387_right_eq : splitChild? row17503Orientation.signs box17503_7_gram385_right 0 0 8 10 (-20257553397647) true = box17503_7_gram387_right := by decide +kernel

private theorem box17503_7_gram388_run : box17503_7_gram387_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram387_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram387_left

private def box17503_7_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram387_left 0 0 1 10 (70943010843551) false).map Grid.toRows)
private def box17503_7_gram388_left : Option (Grid 11) := box17503_7_gram388_leftRows.map Grid.ofRows
private theorem box17503_7_gram388_left_eq : splitChild? row17503Orientation.signs box17503_7_gram387_left 0 0 1 10 (70943010843551) false = box17503_7_gram388_left := by decide +kernel

private def box17503_7_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram387_left 0 0 1 10 (70943010843551) true).map Grid.toRows)
private def box17503_7_gram388_right : Option (Grid 11) := box17503_7_gram388_rightRows.map Grid.ofRows
private theorem box17503_7_gram388_right_eq : splitChild? row17503Orientation.signs box17503_7_gram387_left 0 0 1 10 (70943010843551) true = box17503_7_gram388_right := by decide +kernel

private def box17503_7_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram388_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_7_gram389_run0 : Option (Grid 11) := box17503_7_gram389_run0Rows.map Grid.ofRows
private theorem box17503_7_gram389_run0_eq : (box17503_7_gram388_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_7_gram389_run0 := by decide +kernel

private theorem box17503_7_gram389_run : box17503_7_gram388_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_7_gram389_run0 :=
  box17503_7_gram389_run0_eq

def box17503_7_gram389 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_7_gram389_checked : box17503_7_gram389.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram388_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram389_run (by decide +kernel)

private theorem box17503_7_gram390_run : box17503_7_gram388_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram388_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram388_right

private def box17503_7_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram388_right 0 0 1 8 (173097215861337) false).map Grid.toRows)
private def box17503_7_gram390_left : Option (Grid 11) := box17503_7_gram390_leftRows.map Grid.ofRows
private theorem box17503_7_gram390_left_eq : splitChild? row17503Orientation.signs box17503_7_gram388_right 0 0 1 8 (173097215861337) false = box17503_7_gram390_left := by decide +kernel

private def box17503_7_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram388_right 0 0 1 8 (173097215861337) true).map Grid.toRows)
private def box17503_7_gram390_right : Option (Grid 11) := box17503_7_gram390_rightRows.map Grid.ofRows
private theorem box17503_7_gram390_right_eq : splitChild? row17503Orientation.signs box17503_7_gram388_right 0 0 1 8 (173097215861337) true = box17503_7_gram390_right := by decide +kernel

private def box17503_7_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram390_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381))).map Grid.toRows)
private def box17503_7_gram391_run0 : Option (Grid 11) := box17503_7_gram391_run0Rows.map Grid.ofRows
private theorem box17503_7_gram391_run0_eq : (box17503_7_gram390_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381)) = box17503_7_gram391_run0 := by decide +kernel

private theorem box17503_7_gram391_run : box17503_7_gram390_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381) = box17503_7_gram391_run0 :=
  box17503_7_gram391_run0_eq

def box17503_7_gram391 : Tree 11 := .close 4 0x817387a187a3a381
private theorem box17503_7_gram391_checked : box17503_7_gram391.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram390_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram391_run (by decide +kernel)

private def box17503_7_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram390_right.bind (run row17503Orientation.signs 8 0x518353a851a8a38787a3a38184318031))).map Grid.toRows)
private def box17503_7_gram392_run0 : Option (Grid 11) := box17503_7_gram392_run0Rows.map Grid.ofRows
private theorem box17503_7_gram392_run0_eq : (box17503_7_gram390_right.bind (run row17503Orientation.signs 8 0x518353a851a8a38787a3a38184318031)) = box17503_7_gram392_run0 := by decide +kernel

private theorem box17503_7_gram392_run : box17503_7_gram390_right.bind (run row17503Orientation.signs 8 0x518353a851a8a38787a3a38184318031) = box17503_7_gram392_run0 :=
  box17503_7_gram392_run0_eq

private def box17503_7_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram392_run0 0 0 1 10 (83614375205027) false).map Grid.toRows)
private def box17503_7_gram392_left : Option (Grid 11) := box17503_7_gram392_leftRows.map Grid.ofRows
private theorem box17503_7_gram392_left_eq : splitChild? row17503Orientation.signs box17503_7_gram392_run0 0 0 1 10 (83614375205027) false = box17503_7_gram392_left := by decide +kernel

private def box17503_7_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram392_run0 0 0 1 10 (83614375205027) true).map Grid.toRows)
private def box17503_7_gram392_right : Option (Grid 11) := box17503_7_gram392_rightRows.map Grid.ofRows
private theorem box17503_7_gram392_right_eq : splitChild? row17503Orientation.signs box17503_7_gram392_run0 0 0 1 10 (83614375205027) true = box17503_7_gram392_right := by decide +kernel

private def box17503_7_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram392_left.bind (run row17503Orientation.signs 8 0x729697857285957475a174a154a192a19781a251a94182a0215075a871a851a850a881a7a1875187a0879183708387a175a19381a8717451a251873171a851a8918487a3918375a184a154a1a381))).map Grid.toRows)
private def box17503_7_gram393_run0 : Option (Grid 11) := box17503_7_gram393_run0Rows.map Grid.ofRows
private theorem box17503_7_gram393_run0_eq : (box17503_7_gram392_left.bind (run row17503Orientation.signs 8 0x729697857285957475a174a154a192a19781a251a94182a0215075a871a851a850a881a7a1875187a0879183708387a175a19381a8717451a251873171a851a8918487a3918375a184a154a1a381)) = box17503_7_gram393_run0 := by decide +kernel

private def box17503_7_gram393_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram393_run0.bind (run row17503Orientation.signs 8 0x729697857285957475a174a154a192a19781a251a94182a0215075a871a851a850a881a7a1875187a0879183708387a175a19381a8717451a251873171a8))).map Grid.toRows)
private def box17503_7_gram393_run8 : Option (Grid 11) := box17503_7_gram393_run8Rows.map Grid.ofRows
private theorem box17503_7_gram393_run8_eq : (box17503_7_gram393_run0.bind (run row17503Orientation.signs 8 0x729697857285957475a174a154a192a19781a251a94182a0215075a871a851a850a881a7a1875187a0879183708387a175a19381a8717451a251873171a8)) = box17503_7_gram393_run8 := by decide +kernel

private def box17503_7_gram393_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram393_run8.bind (run row17503Orientation.signs 8 0x729697857285957475a174a154a192a19781a251a94182a0215075a871a851a850a881a7a1875187a08791837083))).map Grid.toRows)
private def box17503_7_gram393_run16 : Option (Grid 11) := box17503_7_gram393_run16Rows.map Grid.ofRows
private theorem box17503_7_gram393_run16_eq : (box17503_7_gram393_run8.bind (run row17503Orientation.signs 8 0x729697857285957475a174a154a192a19781a251a94182a0215075a871a851a850a881a7a1875187a08791837083)) = box17503_7_gram393_run16 := by decide +kernel

private def box17503_7_gram393_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram393_run16.bind (run row17503Orientation.signs 8 0x729697857285957475a174a154a192a19781a251a94182a0215075a871a8))).map Grid.toRows)
private def box17503_7_gram393_run24 : Option (Grid 11) := box17503_7_gram393_run24Rows.map Grid.ofRows
private theorem box17503_7_gram393_run24_eq : (box17503_7_gram393_run16.bind (run row17503Orientation.signs 8 0x729697857285957475a174a154a192a19781a251a94182a0215075a871a8)) = box17503_7_gram393_run24 := by decide +kernel

private def box17503_7_gram393_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram393_run24.bind (run row17503Orientation.signs 7 0x729697857285957475a174a154a1))).map Grid.toRows)
private def box17503_7_gram393_run32 : Option (Grid 11) := box17503_7_gram393_run32Rows.map Grid.ofRows
private theorem box17503_7_gram393_run32_eq : (box17503_7_gram393_run24.bind (run row17503Orientation.signs 7 0x729697857285957475a174a154a1)) = box17503_7_gram393_run32 := by decide +kernel

private theorem box17503_7_gram393_run : box17503_7_gram392_left.bind (run row17503Orientation.signs 39 0x729697857285957475a174a154a192a19781a251a94182a0215075a871a851a850a881a7a1875187a0879183708387a175a19381a8717451a251873171a851a8918487a3918375a184a154a1a381) = box17503_7_gram393_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x729697857285957475a174a154a192a19781a251a94182a0215075a871a851a850a881a7a1875187a0879183708387a175a19381a8717451a251873171a851a8918487a3918375a184a154a1a381 box17503_7_gram393_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x729697857285957475a174a154a192a19781a251a94182a0215075a871a851a850a881a7a1875187a0879183708387a175a19381a8717451a251873171a8 box17503_7_gram393_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x729697857285957475a174a154a192a19781a251a94182a0215075a871a851a850a881a7a1875187a08791837083 box17503_7_gram393_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x729697857285957475a174a154a192a19781a251a94182a0215075a871a8 box17503_7_gram393_run24_eq (box17503_7_gram393_run32_eq))))

def box17503_7_gram393 : Tree 11 := .close 39 0x729697857285957475a174a154a192a19781a251a94182a0215075a871a851a850a881a7a1875187a0879183708387a175a19381a8717451a251873171a851a8918487a3918375a184a154a1a381
private theorem box17503_7_gram393_checked : box17503_7_gram393.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram392_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram393_run (by decide +kernel)

private def box17503_7_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram392_right.bind (run row17503Orientation.signs 8 0xa051502121305120321021a9508792767285a97475a1a25182a021a097a85187a97497a175a1a2515187a974a08375a174a197817481a37171a851a85187a0879183708387a175a1938175a8918487a3918384a1a371))).map Grid.toRows)
private def box17503_7_gram394_run0 : Option (Grid 11) := box17503_7_gram394_run0Rows.map Grid.ofRows
private theorem box17503_7_gram394_run0_eq : (box17503_7_gram392_right.bind (run row17503Orientation.signs 8 0xa051502121305120321021a9508792767285a97475a1a25182a021a097a85187a97497a175a1a2515187a974a08375a174a197817481a37171a851a85187a0879183708387a175a1938175a8918487a3918384a1a371)) = box17503_7_gram394_run0 := by decide +kernel

private def box17503_7_gram394_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram394_run0.bind (run row17503Orientation.signs 8 0xa051502121305120321021a9508792767285a97475a1a25182a021a097a85187a97497a175a1a2515187a974a08375a174a197817481a37171a851a85187a0879183708387a1))).map Grid.toRows)
private def box17503_7_gram394_run8 : Option (Grid 11) := box17503_7_gram394_run8Rows.map Grid.ofRows
private theorem box17503_7_gram394_run8_eq : (box17503_7_gram394_run0.bind (run row17503Orientation.signs 8 0xa051502121305120321021a9508792767285a97475a1a25182a021a097a85187a97497a175a1a2515187a974a08375a174a197817481a37171a851a85187a0879183708387a1)) = box17503_7_gram394_run8 := by decide +kernel

private def box17503_7_gram394_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram394_run8.bind (run row17503Orientation.signs 8 0xa051502121305120321021a9508792767285a97475a1a25182a021a097a85187a97497a175a1a2515187a974a08375a174a197817481))).map Grid.toRows)
private def box17503_7_gram394_run16 : Option (Grid 11) := box17503_7_gram394_run16Rows.map Grid.ofRows
private theorem box17503_7_gram394_run16_eq : (box17503_7_gram394_run8.bind (run row17503Orientation.signs 8 0xa051502121305120321021a9508792767285a97475a1a25182a021a097a85187a97497a175a1a2515187a974a08375a174a197817481)) = box17503_7_gram394_run16 := by decide +kernel

private def box17503_7_gram394_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram394_run16.bind (run row17503Orientation.signs 8 0xa051502121305120321021a9508792767285a97475a1a25182a021a097a85187a97497a175a1))).map Grid.toRows)
private def box17503_7_gram394_run24 : Option (Grid 11) := box17503_7_gram394_run24Rows.map Grid.ofRows
private theorem box17503_7_gram394_run24_eq : (box17503_7_gram394_run16.bind (run row17503Orientation.signs 8 0xa051502121305120321021a9508792767285a97475a1a25182a021a097a85187a97497a175a1)) = box17503_7_gram394_run24 := by decide +kernel

private def box17503_7_gram394_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram394_run24.bind (run row17503Orientation.signs 8 0xa051502121305120321021a9508792767285a97475a1))).map Grid.toRows)
private def box17503_7_gram394_run32 : Option (Grid 11) := box17503_7_gram394_run32Rows.map Grid.ofRows
private theorem box17503_7_gram394_run32_eq : (box17503_7_gram394_run24.bind (run row17503Orientation.signs 8 0xa051502121305120321021a9508792767285a97475a1)) = box17503_7_gram394_run32 := by decide +kernel

private def box17503_7_gram394_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram394_run32.bind (run row17503Orientation.signs 3 0xa05150212130))).map Grid.toRows)
private def box17503_7_gram394_run40 : Option (Grid 11) := box17503_7_gram394_run40Rows.map Grid.ofRows
private theorem box17503_7_gram394_run40_eq : (box17503_7_gram394_run32.bind (run row17503Orientation.signs 3 0xa05150212130)) = box17503_7_gram394_run40 := by decide +kernel

private theorem box17503_7_gram394_run : box17503_7_gram392_right.bind (run row17503Orientation.signs 43 0xa051502121305120321021a9508792767285a97475a1a25182a021a097a85187a97497a175a1a2515187a974a08375a174a197817481a37171a851a85187a0879183708387a175a1938175a8918487a3918384a1a371) = box17503_7_gram394_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0xa051502121305120321021a9508792767285a97475a1a25182a021a097a85187a97497a175a1a2515187a974a08375a174a197817481a37171a851a85187a0879183708387a175a1938175a8918487a3918384a1a371 box17503_7_gram394_run0_eq (run_from_eq row17503Orientation.signs 8 27 0xa051502121305120321021a9508792767285a97475a1a25182a021a097a85187a97497a175a1a2515187a974a08375a174a197817481a37171a851a85187a0879183708387a1 box17503_7_gram394_run8_eq (run_from_eq row17503Orientation.signs 8 19 0xa051502121305120321021a9508792767285a97475a1a25182a021a097a85187a97497a175a1a2515187a974a08375a174a197817481 box17503_7_gram394_run16_eq (run_from_eq row17503Orientation.signs 8 11 0xa051502121305120321021a9508792767285a97475a1a25182a021a097a85187a97497a175a1 box17503_7_gram394_run24_eq (run_from_eq row17503Orientation.signs 8 3 0xa051502121305120321021a9508792767285a97475a1 box17503_7_gram394_run32_eq (box17503_7_gram394_run40_eq)))))

def box17503_7_gram394 : Tree 11 := .close 43 0xa051502121305120321021a9508792767285a97475a1a25182a021a097a85187a97497a175a1a2515187a974a08375a174a197817481a37171a851a85187a0879183708387a175a1938175a8918487a3918384a1a371
private theorem box17503_7_gram394_checked : box17503_7_gram394.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram392_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram394_run (by decide +kernel)

def box17503_7_gram392 : Tree 11 := .split 8 0x518353a851a8a38787a3a38184318031 1 10 (83614375205027) box17503_7_gram393 box17503_7_gram394
private theorem box17503_7_gram392_checked : box17503_7_gram392.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram390_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram392_run box17503_7_gram392_left_eq box17503_7_gram392_right_eq box17503_7_gram393_checked box17503_7_gram394_checked

def box17503_7_gram390 : Tree 11 := .split 0 0x0 1 8 (173097215861337) box17503_7_gram391 box17503_7_gram392
private theorem box17503_7_gram390_checked : box17503_7_gram390.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram388_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram390_run box17503_7_gram390_left_eq box17503_7_gram390_right_eq box17503_7_gram391_checked box17503_7_gram392_checked

def box17503_7_gram388 : Tree 11 := .split 0 0x0 1 10 (70943010843551) box17503_7_gram389 box17503_7_gram390
private theorem box17503_7_gram388_checked : box17503_7_gram388.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram387_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram388_run box17503_7_gram388_left_eq box17503_7_gram388_right_eq box17503_7_gram389_checked box17503_7_gram390_checked

private def box17503_7_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram387_right.bind (run row17503Orientation.signs 8 0x905495439582907297629062605254a192a190a140a19781938143816571a0715071a2517251a94190417031403182a021a0a25075a871a851a850a881a7a187a087a285619491849183708381738073607387a184a14381a87187318431703171a881a7a18787a5708375a171a851a787a3518375a853a8a381))).map Grid.toRows)
private def box17503_7_gram395_run0 : Option (Grid 11) := box17503_7_gram395_run0Rows.map Grid.ofRows
private theorem box17503_7_gram395_run0_eq : (box17503_7_gram387_right.bind (run row17503Orientation.signs 8 0x905495439582907297629062605254a192a190a140a19781938143816571a0715071a2517251a94190417031403182a021a0a25075a871a851a850a881a7a187a087a285619491849183708381738073607387a184a14381a87187318431703171a881a7a18787a5708375a171a851a787a3518375a853a8a381)) = box17503_7_gram395_run0 := by decide +kernel

private def box17503_7_gram395_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram395_run0.bind (run row17503Orientation.signs 8 0x905495439582907297629062605254a192a190a140a19781938143816571a0715071a2517251a94190417031403182a021a0a25075a871a851a850a881a7a187a087a285619491849183708381738073607387a184a14381a87187318431703171a881a7a18787a57083))).map Grid.toRows)
private def box17503_7_gram395_run8 : Option (Grid 11) := box17503_7_gram395_run8Rows.map Grid.ofRows
private theorem box17503_7_gram395_run8_eq : (box17503_7_gram395_run0.bind (run row17503Orientation.signs 8 0x905495439582907297629062605254a192a190a140a19781938143816571a0715071a2517251a94190417031403182a021a0a25075a871a851a850a881a7a187a087a285619491849183708381738073607387a184a14381a87187318431703171a881a7a18787a57083)) = box17503_7_gram395_run8 := by decide +kernel

private def box17503_7_gram395_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram395_run8.bind (run row17503Orientation.signs 8 0x905495439582907297629062605254a192a190a140a19781938143816571a0715071a2517251a94190417031403182a021a0a25075a871a851a850a881a7a187a087a285619491849183708381738073607387a184a14381a871))).map Grid.toRows)
private def box17503_7_gram395_run16 : Option (Grid 11) := box17503_7_gram395_run16Rows.map Grid.ofRows
private theorem box17503_7_gram395_run16_eq : (box17503_7_gram395_run8.bind (run row17503Orientation.signs 8 0x905495439582907297629062605254a192a190a140a19781938143816571a0715071a2517251a94190417031403182a021a0a25075a871a851a850a881a7a187a087a285619491849183708381738073607387a184a14381a871)) = box17503_7_gram395_run16 := by decide +kernel

private def box17503_7_gram395_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram395_run16.bind (run row17503Orientation.signs 8 0x905495439582907297629062605254a192a190a140a19781938143816571a0715071a2517251a94190417031403182a021a0a25075a871a851a850a881a7a187a087a285619491849183))).map Grid.toRows)
private def box17503_7_gram395_run24 : Option (Grid 11) := box17503_7_gram395_run24Rows.map Grid.ofRows
private theorem box17503_7_gram395_run24_eq : (box17503_7_gram395_run16.bind (run row17503Orientation.signs 8 0x905495439582907297629062605254a192a190a140a19781938143816571a0715071a2517251a94190417031403182a021a0a25075a871a851a850a881a7a187a087a285619491849183)) = box17503_7_gram395_run24 := by decide +kernel

private def box17503_7_gram395_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram395_run24.bind (run row17503Orientation.signs 8 0x905495439582907297629062605254a192a190a140a19781938143816571a0715071a2517251a94190417031403182a021a0a25075a871a851a8))).map Grid.toRows)
private def box17503_7_gram395_run32 : Option (Grid 11) := box17503_7_gram395_run32Rows.map Grid.ofRows
private theorem box17503_7_gram395_run32_eq : (box17503_7_gram395_run24.bind (run row17503Orientation.signs 8 0x905495439582907297629062605254a192a190a140a19781938143816571a0715071a2517251a94190417031403182a021a0a25075a871a851a8)) = box17503_7_gram395_run32 := by decide +kernel

private def box17503_7_gram395_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram395_run32.bind (run row17503Orientation.signs 8 0x905495439582907297629062605254a192a190a140a19781938143816571a0715071a2517251a9419041))).map Grid.toRows)
private def box17503_7_gram395_run40 : Option (Grid 11) := box17503_7_gram395_run40Rows.map Grid.ofRows
private theorem box17503_7_gram395_run40_eq : (box17503_7_gram395_run32.bind (run row17503Orientation.signs 8 0x905495439582907297629062605254a192a190a140a19781938143816571a0715071a2517251a9419041)) = box17503_7_gram395_run40 := by decide +kernel

private def box17503_7_gram395_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram395_run40.bind (run row17503Orientation.signs 8 0x905495439582907297629062605254a192a190a140a197819381))).map Grid.toRows)
private def box17503_7_gram395_run48 : Option (Grid 11) := box17503_7_gram395_run48Rows.map Grid.ofRows
private theorem box17503_7_gram395_run48_eq : (box17503_7_gram395_run40.bind (run row17503Orientation.signs 8 0x905495439582907297629062605254a192a190a140a197819381)) = box17503_7_gram395_run48 := by decide +kernel

private def box17503_7_gram395_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram395_run48.bind (run row17503Orientation.signs 5 0x90549543958290729762))).map Grid.toRows)
private def box17503_7_gram395_run56 : Option (Grid 11) := box17503_7_gram395_run56Rows.map Grid.ofRows
private theorem box17503_7_gram395_run56_eq : (box17503_7_gram395_run48.bind (run row17503Orientation.signs 5 0x90549543958290729762)) = box17503_7_gram395_run56 := by decide +kernel

private theorem box17503_7_gram395_run : box17503_7_gram387_right.bind (run row17503Orientation.signs 61 0x905495439582907297629062605254a192a190a140a19781938143816571a0715071a2517251a94190417031403182a021a0a25075a871a851a850a881a7a187a087a285619491849183708381738073607387a184a14381a87187318431703171a881a7a18787a5708375a171a851a787a3518375a853a8a381) = box17503_7_gram395_run56 :=
  run_from_eq row17503Orientation.signs 8 53 0x905495439582907297629062605254a192a190a140a19781938143816571a0715071a2517251a94190417031403182a021a0a25075a871a851a850a881a7a187a087a285619491849183708381738073607387a184a14381a87187318431703171a881a7a18787a5708375a171a851a787a3518375a853a8a381 box17503_7_gram395_run0_eq (run_from_eq row17503Orientation.signs 8 45 0x905495439582907297629062605254a192a190a140a19781938143816571a0715071a2517251a94190417031403182a021a0a25075a871a851a850a881a7a187a087a285619491849183708381738073607387a184a14381a87187318431703171a881a7a18787a57083 box17503_7_gram395_run8_eq (run_from_eq row17503Orientation.signs 8 37 0x905495439582907297629062605254a192a190a140a19781938143816571a0715071a2517251a94190417031403182a021a0a25075a871a851a850a881a7a187a087a285619491849183708381738073607387a184a14381a871 box17503_7_gram395_run16_eq (run_from_eq row17503Orientation.signs 8 29 0x905495439582907297629062605254a192a190a140a19781938143816571a0715071a2517251a94190417031403182a021a0a25075a871a851a850a881a7a187a087a285619491849183 box17503_7_gram395_run24_eq (run_from_eq row17503Orientation.signs 8 21 0x905495439582907297629062605254a192a190a140a19781938143816571a0715071a2517251a94190417031403182a021a0a25075a871a851a8 box17503_7_gram395_run32_eq (run_from_eq row17503Orientation.signs 8 13 0x905495439582907297629062605254a192a190a140a19781938143816571a0715071a2517251a9419041 box17503_7_gram395_run40_eq (run_from_eq row17503Orientation.signs 8 5 0x905495439582907297629062605254a192a190a140a197819381 box17503_7_gram395_run48_eq (box17503_7_gram395_run56_eq)))))))

def box17503_7_gram395 : Tree 11 := .close 61 0x905495439582907297629062605254a192a190a140a19781938143816571a0715071a2517251a94190417031403182a021a0a25075a871a851a850a881a7a187a087a285619491849183708381738073607387a184a14381a87187318431703171a881a7a18787a5708375a171a851a787a3518375a853a8a381
private theorem box17503_7_gram395_checked : box17503_7_gram395.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram387_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram395_run (by decide +kernel)

def box17503_7_gram387 : Tree 11 := .split 0 0x0 8 10 (-20257553397647) box17503_7_gram388 box17503_7_gram395
private theorem box17503_7_gram387_checked : box17503_7_gram387.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram385_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram387_run box17503_7_gram387_left_eq box17503_7_gram387_right_eq box17503_7_gram388_checked box17503_7_gram395_checked

def box17503_7_gram385 : Tree 11 := .split 0 0x0 1 8 (148537777264360) box17503_7_gram386 box17503_7_gram387
private theorem box17503_7_gram385_checked : box17503_7_gram385.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram383_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram385_run box17503_7_gram385_left_eq box17503_7_gram385_right_eq box17503_7_gram386_checked box17503_7_gram387_checked

def box17503_7_gram383 : Tree 11 := .split 0 0x0 1 10 (45600282120599) box17503_7_gram384 box17503_7_gram385
theorem box17503_7_gram383_checked : box17503_7_gram383.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram321_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram383_run box17503_7_gram383_left_eq box17503_7_gram383_right_eq box17503_7_gram384_checked box17503_7_gram385_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
