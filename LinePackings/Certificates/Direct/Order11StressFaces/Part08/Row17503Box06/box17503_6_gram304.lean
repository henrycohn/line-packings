module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

/-! # Gram checks for row 17503 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_6_gram304_run : box17503_6_gram296_right.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram296_right :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram296_right

private def box17503_6_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram296_right 0 0 1 8 (147939440568982) false).map Grid.toRows)
private def box17503_6_gram304_left : Option (Grid 11) := box17503_6_gram304_leftRows.map Grid.ofRows
private theorem box17503_6_gram304_left_eq : splitChild? row17503Orientation.signs box17503_6_gram296_right 0 0 1 8 (147939440568982) false = box17503_6_gram304_left := by decide +kernel

private def box17503_6_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram296_right 0 0 1 8 (147939440568982) true).map Grid.toRows)
private def box17503_6_gram304_right : Option (Grid 11) := box17503_6_gram304_rightRows.map Grid.ofRows
private theorem box17503_6_gram304_right_eq : splitChild? row17503Orientation.signs box17503_6_gram296_right 0 0 1 8 (147939440568982) true = box17503_6_gram304_right := by decide +kernel

private theorem box17503_6_gram305_run : box17503_6_gram304_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram304_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram304_left

private def box17503_6_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram304_left 0 0 1 10 (70029626330934) false).map Grid.toRows)
private def box17503_6_gram305_left : Option (Grid 11) := box17503_6_gram305_leftRows.map Grid.ofRows
private theorem box17503_6_gram305_left_eq : splitChild? row17503Orientation.signs box17503_6_gram304_left 0 0 1 10 (70029626330934) false = box17503_6_gram305_left := by decide +kernel

private def box17503_6_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram304_left 0 0 1 10 (70029626330934) true).map Grid.toRows)
private def box17503_6_gram305_right : Option (Grid 11) := box17503_6_gram305_rightRows.map Grid.ofRows
private theorem box17503_6_gram305_right_eq : splitChild? row17503Orientation.signs box17503_6_gram304_left 0 0 1 10 (70029626330934) true = box17503_6_gram305_right := by decide +kernel

private def box17503_6_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram305_left.bind (run row17503Orientation.signs 3 0x518353a8a381))).map Grid.toRows)
private def box17503_6_gram306_run0 : Option (Grid 11) := box17503_6_gram306_run0Rows.map Grid.ofRows
private theorem box17503_6_gram306_run0_eq : (box17503_6_gram305_left.bind (run row17503Orientation.signs 3 0x518353a8a381)) = box17503_6_gram306_run0 := by decide +kernel

private theorem box17503_6_gram306_run : box17503_6_gram305_left.bind (run row17503Orientation.signs 3 0x518353a8a381) = box17503_6_gram306_run0 :=
  box17503_6_gram306_run0_eq

private def box17503_6_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram306_run0 0 0 8 10 (-70029626330935) false).map Grid.toRows)
private def box17503_6_gram306_left : Option (Grid 11) := box17503_6_gram306_leftRows.map Grid.ofRows
private theorem box17503_6_gram306_left_eq : splitChild? row17503Orientation.signs box17503_6_gram306_run0 0 0 8 10 (-70029626330935) false = box17503_6_gram306_left := by decide +kernel

private def box17503_6_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram306_run0 0 0 8 10 (-70029626330935) true).map Grid.toRows)
private def box17503_6_gram306_right : Option (Grid 11) := box17503_6_gram306_rightRows.map Grid.ofRows
private theorem box17503_6_gram306_right_eq : splitChild? row17503Orientation.signs box17503_6_gram306_run0 0 0 8 10 (-70029626330935) true = box17503_6_gram306_right := by decide +kernel

private def box17503_6_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram306_left.bind (run row17503Orientation.signs 8 0xa871873171a887a575a175a851a887a3a381))).map Grid.toRows)
private def box17503_6_gram307_run0 : Option (Grid 11) := box17503_6_gram307_run0Rows.map Grid.ofRows
private theorem box17503_6_gram307_run0_eq : (box17503_6_gram306_left.bind (run row17503Orientation.signs 8 0xa871873171a887a575a175a851a887a3a381)) = box17503_6_gram307_run0 := by decide +kernel

private def box17503_6_gram307_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram307_run0.bind (run row17503Orientation.signs 1 0xa871))).map Grid.toRows)
private def box17503_6_gram307_run8 : Option (Grid 11) := box17503_6_gram307_run8Rows.map Grid.ofRows
private theorem box17503_6_gram307_run8_eq : (box17503_6_gram307_run0.bind (run row17503Orientation.signs 1 0xa871)) = box17503_6_gram307_run8 := by decide +kernel

private theorem box17503_6_gram307_run : box17503_6_gram306_left.bind (run row17503Orientation.signs 9 0xa871873171a887a575a175a851a887a3a381) = box17503_6_gram307_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa871873171a887a575a175a851a887a3a381 box17503_6_gram307_run0_eq (box17503_6_gram307_run8_eq)

def box17503_6_gram307 : Tree 11 := .close 9 0xa871873171a887a575a175a851a887a3a381
private theorem box17503_6_gram307_checked : box17503_6_gram307.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram306_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram307_run (by decide +kernel)

private def box17503_6_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram306_right.bind (run row17503Orientation.signs 2 0xa87387a1))).map Grid.toRows)
private def box17503_6_gram308_run0 : Option (Grid 11) := box17503_6_gram308_run0Rows.map Grid.ofRows
private theorem box17503_6_gram308_run0_eq : (box17503_6_gram306_right.bind (run row17503Orientation.signs 2 0xa87387a1)) = box17503_6_gram308_run0 := by decide +kernel

private theorem box17503_6_gram308_run : box17503_6_gram306_right.bind (run row17503Orientation.signs 2 0xa87387a1) = box17503_6_gram308_run0 :=
  box17503_6_gram308_run0_eq

def box17503_6_gram308 : Tree 11 := .close 2 0xa87387a1
private theorem box17503_6_gram308_checked : box17503_6_gram308.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram306_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram308_run (by decide +kernel)

def box17503_6_gram306 : Tree 11 := .split 3 0x518353a8a381 8 10 (-70029626330935) box17503_6_gram307 box17503_6_gram308
private theorem box17503_6_gram306_checked : box17503_6_gram306.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram305_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram306_run box17503_6_gram306_left_eq box17503_6_gram306_right_eq box17503_6_gram307_checked box17503_6_gram308_checked

private def box17503_6_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram305_right.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_6_gram309_run0 : Option (Grid 11) := box17503_6_gram309_run0Rows.map Grid.ofRows
private theorem box17503_6_gram309_run0_eq : (box17503_6_gram305_right.bind (run row17503Orientation.signs 1 0xa371)) = box17503_6_gram309_run0 := by decide +kernel

private theorem box17503_6_gram309_run : box17503_6_gram305_right.bind (run row17503Orientation.signs 1 0xa371) = box17503_6_gram309_run0 :=
  box17503_6_gram309_run0_eq

private def box17503_6_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram309_run0 0 0 8 10 (-70029626330935) false).map Grid.toRows)
private def box17503_6_gram309_left : Option (Grid 11) := box17503_6_gram309_leftRows.map Grid.ofRows
private theorem box17503_6_gram309_left_eq : splitChild? row17503Orientation.signs box17503_6_gram309_run0 0 0 8 10 (-70029626330935) false = box17503_6_gram309_left := by decide +kernel

private def box17503_6_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram309_run0 0 0 8 10 (-70029626330935) true).map Grid.toRows)
private def box17503_6_gram309_right : Option (Grid 11) := box17503_6_gram309_rightRows.map Grid.ofRows
private theorem box17503_6_gram309_right_eq : splitChild? row17503Orientation.signs box17503_6_gram309_run0 0 0 8 10 (-70029626330935) true = box17503_6_gram309_right := by decide +kernel

private def box17503_6_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram309_left.bind (run row17503Orientation.signs 8 0xa28582a1a28582a1a28582a1a28582a1a28582a1a0414081a251403151a85183438153a884a1a381))).map Grid.toRows)
private def box17503_6_gram310_run0 : Option (Grid 11) := box17503_6_gram310_run0Rows.map Grid.ofRows
private theorem box17503_6_gram310_run0_eq : (box17503_6_gram309_left.bind (run row17503Orientation.signs 8 0xa28582a1a28582a1a28582a1a28582a1a28582a1a0414081a251403151a85183438153a884a1a381)) = box17503_6_gram310_run0 := by decide +kernel

private def box17503_6_gram310_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram310_run0.bind (run row17503Orientation.signs 8 0xa28582a1a28582a1a28582a1a28582a1a28582a1a0414081))).map Grid.toRows)
private def box17503_6_gram310_run8 : Option (Grid 11) := box17503_6_gram310_run8Rows.map Grid.ofRows
private theorem box17503_6_gram310_run8_eq : (box17503_6_gram310_run0.bind (run row17503Orientation.signs 8 0xa28582a1a28582a1a28582a1a28582a1a28582a1a0414081)) = box17503_6_gram310_run8 := by decide +kernel

private def box17503_6_gram310_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram310_run8.bind (run row17503Orientation.signs 4 0xa28582a1a28582a1))).map Grid.toRows)
private def box17503_6_gram310_run16 : Option (Grid 11) := box17503_6_gram310_run16Rows.map Grid.ofRows
private theorem box17503_6_gram310_run16_eq : (box17503_6_gram310_run8.bind (run row17503Orientation.signs 4 0xa28582a1a28582a1)) = box17503_6_gram310_run16 := by decide +kernel

private theorem box17503_6_gram310_run : box17503_6_gram309_left.bind (run row17503Orientation.signs 20 0xa28582a1a28582a1a28582a1a28582a1a28582a1a0414081a251403151a85183438153a884a1a381) = box17503_6_gram310_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa28582a1a28582a1a28582a1a28582a1a28582a1a0414081a251403151a85183438153a884a1a381 box17503_6_gram310_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa28582a1a28582a1a28582a1a28582a1a28582a1a0414081 box17503_6_gram310_run8_eq (box17503_6_gram310_run16_eq))

private def box17503_6_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram310_run16 0 0 1 8 (123295766157314) false).map Grid.toRows)
private def box17503_6_gram310_left : Option (Grid 11) := box17503_6_gram310_leftRows.map Grid.ofRows
private theorem box17503_6_gram310_left_eq : splitChild? row17503Orientation.signs box17503_6_gram310_run16 0 0 1 8 (123295766157314) false = box17503_6_gram310_left := by decide +kernel

private def box17503_6_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram310_run16 0 0 1 8 (123295766157314) true).map Grid.toRows)
private def box17503_6_gram310_right : Option (Grid 11) := box17503_6_gram310_rightRows.map Grid.ofRows
private theorem box17503_6_gram310_right_eq : splitChild? row17503Orientation.signs box17503_6_gram310_run16 0 0 1 8 (123295766157314) true = box17503_6_gram310_right := by decide +kernel

private def box17503_6_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram310_left.bind (run row17503Orientation.signs 3 0xa87387a18731))).map Grid.toRows)
private def box17503_6_gram311_run0 : Option (Grid 11) := box17503_6_gram311_run0Rows.map Grid.ofRows
private theorem box17503_6_gram311_run0_eq : (box17503_6_gram310_left.bind (run row17503Orientation.signs 3 0xa87387a18731)) = box17503_6_gram311_run0 := by decide +kernel

private theorem box17503_6_gram311_run : box17503_6_gram310_left.bind (run row17503Orientation.signs 3 0xa87387a18731) = box17503_6_gram311_run0 :=
  box17503_6_gram311_run0_eq

def box17503_6_gram311 : Tree 11 := .close 3 0xa87387a18731
private theorem box17503_6_gram311_checked : box17503_6_gram311.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram310_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram311_run (by decide +kernel)

private def box17503_6_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram310_right.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285728575a174a192a142a197817481a251873184a082a042a021a0a9805187a087a285718387a175a182a1904175a8a285918487a384a182a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram312_run0 : Option (Grid 11) := box17503_6_gram312_run0Rows.map Grid.ofRows
private theorem box17503_6_gram312_run0_eq : (box17503_6_gram310_right.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285728575a174a192a142a197817481a251873184a082a042a021a0a9805187a087a285718387a175a182a1904175a8a285918487a384a182a1a381a0818031)) = box17503_6_gram312_run0 := by decide +kernel

private def box17503_6_gram312_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram312_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285728575a174a192a142a197817481a251873184a082a042a021a0a9805187a087a285718387a175a182a1904175a8))).map Grid.toRows)
private def box17503_6_gram312_run8 : Option (Grid 11) := box17503_6_gram312_run8Rows.map Grid.ofRows
private theorem box17503_6_gram312_run8_eq : (box17503_6_gram312_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285728575a174a192a142a197817481a251873184a082a042a021a0a9805187a087a285718387a175a182a1904175a8)) = box17503_6_gram312_run8 := by decide +kernel

private def box17503_6_gram312_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram312_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285728575a174a192a142a197817481a251873184a082a042a021a0a9805187))).map Grid.toRows)
private def box17503_6_gram312_run16 : Option (Grid 11) := box17503_6_gram312_run16Rows.map Grid.ofRows
private theorem box17503_6_gram312_run16_eq : (box17503_6_gram312_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285728575a174a192a142a197817481a251873184a082a042a021a0a9805187)) = box17503_6_gram312_run16 := by decide +kernel

private def box17503_6_gram312_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram312_run16.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285728575a174a192a142a197817481))).map Grid.toRows)
private def box17503_6_gram312_run24 : Option (Grid 11) := box17503_6_gram312_run24Rows.map Grid.ofRows
private theorem box17503_6_gram312_run24_eq : (box17503_6_gram312_run16.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285728575a174a192a142a197817481)) = box17503_6_gram312_run24 := by decide +kernel

private def box17503_6_gram312_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram312_run24.bind (run row17503Orientation.signs 5 0x429882a742a772969276))).map Grid.toRows)
private def box17503_6_gram312_run32 : Option (Grid 11) := box17503_6_gram312_run32Rows.map Grid.ofRows
private theorem box17503_6_gram312_run32_eq : (box17503_6_gram312_run24.bind (run row17503Orientation.signs 5 0x429882a742a772969276)) = box17503_6_gram312_run32 := by decide +kernel

private theorem box17503_6_gram312_run : box17503_6_gram310_right.bind (run row17503Orientation.signs 37 0x429882a742a772969276a285728575a174a192a142a197817481a251873184a082a042a021a0a9805187a087a285718387a175a182a1904175a8a285918487a384a182a1a381a0818031) = box17503_6_gram312_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x429882a742a772969276a285728575a174a192a142a197817481a251873184a082a042a021a0a9805187a087a285718387a175a182a1904175a8a285918487a384a182a1a381a0818031 box17503_6_gram312_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x429882a742a772969276a285728575a174a192a142a197817481a251873184a082a042a021a0a9805187a087a285718387a175a182a1904175a8 box17503_6_gram312_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x429882a742a772969276a285728575a174a192a142a197817481a251873184a082a042a021a0a9805187 box17503_6_gram312_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x429882a742a772969276a285728575a174a192a142a197817481 box17503_6_gram312_run24_eq (box17503_6_gram312_run32_eq))))

def box17503_6_gram312 : Tree 11 := .close 37 0x429882a742a772969276a285728575a174a192a142a197817481a251873184a082a042a021a0a9805187a087a285718387a175a182a1904175a8a285918487a384a182a1a381a0818031
private theorem box17503_6_gram312_checked : box17503_6_gram312.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram310_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram312_run (by decide +kernel)

def box17503_6_gram310 : Tree 11 := .split 20 0xa28582a1a28582a1a28582a1a28582a1a28582a1a0414081a251403151a85183438153a884a1a381 1 8 (123295766157314) box17503_6_gram311 box17503_6_gram312
private theorem box17503_6_gram310_checked : box17503_6_gram310.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram309_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram310_run box17503_6_gram310_left_eq box17503_6_gram310_right_eq box17503_6_gram311_checked box17503_6_gram312_checked

private theorem box17503_6_gram313_run : box17503_6_gram309_right.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram309_right :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram309_right

private def box17503_6_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram309_right 0 0 1 8 (123295766157314) false).map Grid.toRows)
private def box17503_6_gram313_left : Option (Grid 11) := box17503_6_gram313_leftRows.map Grid.ofRows
private theorem box17503_6_gram313_left_eq : splitChild? row17503Orientation.signs box17503_6_gram309_right 0 0 1 8 (123295766157314) false = box17503_6_gram313_left := by decide +kernel

private def box17503_6_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram309_right 0 0 1 8 (123295766157314) true).map Grid.toRows)
private def box17503_6_gram313_right : Option (Grid 11) := box17503_6_gram313_rightRows.map Grid.ofRows
private theorem box17503_6_gram313_right_eq : splitChild? row17503Orientation.signs box17503_6_gram309_right 0 0 1 8 (123295766157314) true = box17503_6_gram313_right := by decide +kernel

private def box17503_6_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram313_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_6_gram314_run0 : Option (Grid 11) := box17503_6_gram314_run0Rows.map Grid.ofRows
private theorem box17503_6_gram314_run0_eq : (box17503_6_gram313_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_6_gram314_run0 := by decide +kernel

private theorem box17503_6_gram314_run : box17503_6_gram313_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_6_gram314_run0 :=
  box17503_6_gram314_run0_eq

def box17503_6_gram314 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_6_gram314_checked : box17503_6_gram314.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram313_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram314_run (by decide +kernel)

private def box17503_6_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram313_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381))).map Grid.toRows)
private def box17503_6_gram315_run0 : Option (Grid 11) := box17503_6_gram315_run0Rows.map Grid.ofRows
private theorem box17503_6_gram315_run0_eq : (box17503_6_gram313_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381)) = box17503_6_gram315_run0 := by decide +kernel

private theorem box17503_6_gram315_run : box17503_6_gram313_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381) = box17503_6_gram315_run0 :=
  box17503_6_gram315_run0_eq

def box17503_6_gram315 : Tree 11 := .close 4 0x817387a187a3a381
private theorem box17503_6_gram315_checked : box17503_6_gram315.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram313_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram315_run (by decide +kernel)

def box17503_6_gram313 : Tree 11 := .split 0 0x0 1 8 (123295766157314) box17503_6_gram314 box17503_6_gram315
private theorem box17503_6_gram313_checked : box17503_6_gram313.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram309_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram313_run box17503_6_gram313_left_eq box17503_6_gram313_right_eq box17503_6_gram314_checked box17503_6_gram315_checked

def box17503_6_gram309 : Tree 11 := .split 1 0xa371 8 10 (-70029626330935) box17503_6_gram310 box17503_6_gram313
private theorem box17503_6_gram309_checked : box17503_6_gram309.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram305_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram309_run box17503_6_gram309_left_eq box17503_6_gram309_right_eq box17503_6_gram310_checked box17503_6_gram313_checked

def box17503_6_gram305 : Tree 11 := .split 0 0x0 1 10 (70029626330934) box17503_6_gram306 box17503_6_gram309
private theorem box17503_6_gram305_checked : box17503_6_gram305.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram304_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram305_run box17503_6_gram305_left_eq box17503_6_gram305_right_eq box17503_6_gram306_checked box17503_6_gram309_checked

private def box17503_6_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram304_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_6_gram316_run0 : Option (Grid 11) := box17503_6_gram316_run0Rows.map Grid.ofRows
private theorem box17503_6_gram316_run0_eq : (box17503_6_gram304_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_6_gram316_run0 := by decide +kernel

private theorem box17503_6_gram316_run : box17503_6_gram304_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_6_gram316_run0 :=
  box17503_6_gram316_run0_eq

private def box17503_6_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram316_run0 0 0 1 10 (70029626330934) false).map Grid.toRows)
private def box17503_6_gram316_left : Option (Grid 11) := box17503_6_gram316_leftRows.map Grid.ofRows
private theorem box17503_6_gram316_left_eq : splitChild? row17503Orientation.signs box17503_6_gram316_run0 0 0 1 10 (70029626330934) false = box17503_6_gram316_left := by decide +kernel

private def box17503_6_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram316_run0 0 0 1 10 (70029626330934) true).map Grid.toRows)
private def box17503_6_gram316_right : Option (Grid 11) := box17503_6_gram316_rightRows.map Grid.ofRows
private theorem box17503_6_gram316_right_eq : splitChild? row17503Orientation.signs box17503_6_gram316_run0 0 0 1 10 (70029626330934) true = box17503_6_gram316_right := by decide +kernel

private theorem box17503_6_gram317_run : box17503_6_gram316_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram316_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram316_left

private def box17503_6_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram316_left 0 0 8 10 (-70029626330935) false).map Grid.toRows)
private def box17503_6_gram317_left : Option (Grid 11) := box17503_6_gram317_leftRows.map Grid.ofRows
private theorem box17503_6_gram317_left_eq : splitChild? row17503Orientation.signs box17503_6_gram316_left 0 0 8 10 (-70029626330935) false = box17503_6_gram317_left := by decide +kernel

private def box17503_6_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram316_left 0 0 8 10 (-70029626330935) true).map Grid.toRows)
private def box17503_6_gram317_right : Option (Grid 11) := box17503_6_gram317_rightRows.map Grid.ofRows
private theorem box17503_6_gram317_right_eq : splitChild? row17503Orientation.signs box17503_6_gram316_left 0 0 8 10 (-70029626330935) true = box17503_6_gram317_right := by decide +kernel

private def box17503_6_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram317_left.bind (run row17503Orientation.signs 2 0x53a8a381))).map Grid.toRows)
private def box17503_6_gram318_run0 : Option (Grid 11) := box17503_6_gram318_run0Rows.map Grid.ofRows
private theorem box17503_6_gram318_run0_eq : (box17503_6_gram317_left.bind (run row17503Orientation.signs 2 0x53a8a381)) = box17503_6_gram318_run0 := by decide +kernel

private theorem box17503_6_gram318_run : box17503_6_gram317_left.bind (run row17503Orientation.signs 2 0x53a8a381) = box17503_6_gram318_run0 :=
  box17503_6_gram318_run0_eq

private def box17503_6_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram318_run0 0 0 1 8 (172583114980650) false).map Grid.toRows)
private def box17503_6_gram318_left : Option (Grid 11) := box17503_6_gram318_leftRows.map Grid.ofRows
private theorem box17503_6_gram318_left_eq : splitChild? row17503Orientation.signs box17503_6_gram318_run0 0 0 1 8 (172583114980650) false = box17503_6_gram318_left := by decide +kernel

private def box17503_6_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram318_run0 0 0 1 8 (172583114980650) true).map Grid.toRows)
private def box17503_6_gram318_right : Option (Grid 11) := box17503_6_gram318_rightRows.map Grid.ofRows
private theorem box17503_6_gram318_right_eq : splitChild? row17503Orientation.signs box17503_6_gram318_run0 0 0 1 8 (172583114980650) true = box17503_6_gram318_right := by decide +kernel

private def box17503_6_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram318_left.bind (run row17503Orientation.signs 8 0x21a9927672859184a97484a174a197817481a25121a0827071a884a7a1875187a08772859183708387a175a182a1a25151a887a35183a3818031))).map Grid.toRows)
private def box17503_6_gram319_run0 : Option (Grid 11) := box17503_6_gram319_run0Rows.map Grid.ofRows
private theorem box17503_6_gram319_run0_eq : (box17503_6_gram318_left.bind (run row17503Orientation.signs 8 0x21a9927672859184a97484a174a197817481a25121a0827071a884a7a1875187a08772859183708387a175a182a1a25151a887a35183a3818031)) = box17503_6_gram319_run0 := by decide +kernel

private def box17503_6_gram319_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram319_run0.bind (run row17503Orientation.signs 8 0x21a9927672859184a97484a174a197817481a25121a0827071a884a7a1875187a08772859183708387a1))).map Grid.toRows)
private def box17503_6_gram319_run8 : Option (Grid 11) := box17503_6_gram319_run8Rows.map Grid.ofRows
private theorem box17503_6_gram319_run8_eq : (box17503_6_gram319_run0.bind (run row17503Orientation.signs 8 0x21a9927672859184a97484a174a197817481a25121a0827071a884a7a1875187a08772859183708387a1)) = box17503_6_gram319_run8 := by decide +kernel

private def box17503_6_gram319_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram319_run8.bind (run row17503Orientation.signs 8 0x21a9927672859184a97484a174a197817481a25121a0827071a8))).map Grid.toRows)
private def box17503_6_gram319_run16 : Option (Grid 11) := box17503_6_gram319_run16Rows.map Grid.ofRows
private theorem box17503_6_gram319_run16_eq : (box17503_6_gram319_run8.bind (run row17503Orientation.signs 8 0x21a9927672859184a97484a174a197817481a25121a0827071a8)) = box17503_6_gram319_run16 := by decide +kernel

private def box17503_6_gram319_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram319_run16.bind (run row17503Orientation.signs 5 0x21a9927672859184a974))).map Grid.toRows)
private def box17503_6_gram319_run24 : Option (Grid 11) := box17503_6_gram319_run24Rows.map Grid.ofRows
private theorem box17503_6_gram319_run24_eq : (box17503_6_gram319_run16.bind (run row17503Orientation.signs 5 0x21a9927672859184a974)) = box17503_6_gram319_run24 := by decide +kernel

private theorem box17503_6_gram319_run : box17503_6_gram318_left.bind (run row17503Orientation.signs 29 0x21a9927672859184a97484a174a197817481a25121a0827071a884a7a1875187a08772859183708387a175a182a1a25151a887a35183a3818031) = box17503_6_gram319_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x21a9927672859184a97484a174a197817481a25121a0827071a884a7a1875187a08772859183708387a175a182a1a25151a887a35183a3818031 box17503_6_gram319_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x21a9927672859184a97484a174a197817481a25121a0827071a884a7a1875187a08772859183708387a1 box17503_6_gram319_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x21a9927672859184a97484a174a197817481a25121a0827071a8 box17503_6_gram319_run16_eq (box17503_6_gram319_run24_eq)))

def box17503_6_gram319 : Tree 11 := .close 29 0x21a9927672859184a97484a174a197817481a25121a0827071a884a7a1875187a08772859183708387a175a182a1a25151a887a35183a3818031
private theorem box17503_6_gram319_checked : box17503_6_gram319.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram318_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram319_run (by decide +kernel)

private def box17503_6_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram318_right.bind (run row17503Orientation.signs 8 0x5183438153a8a08384a1a38184318031))).map Grid.toRows)
private def box17503_6_gram320_run0 : Option (Grid 11) := box17503_6_gram320_run0Rows.map Grid.ofRows
private theorem box17503_6_gram320_run0_eq : (box17503_6_gram318_right.bind (run row17503Orientation.signs 8 0x5183438153a8a08384a1a38184318031)) = box17503_6_gram320_run0 := by decide +kernel

private theorem box17503_6_gram320_run : box17503_6_gram318_right.bind (run row17503Orientation.signs 8 0x5183438153a8a08384a1a38184318031) = box17503_6_gram320_run0 :=
  box17503_6_gram320_run0_eq

private def box17503_6_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram320_run0 0 0 1 10 (57309910024795) false).map Grid.toRows)
private def box17503_6_gram320_left : Option (Grid 11) := box17503_6_gram320_leftRows.map Grid.ofRows
private theorem box17503_6_gram320_left_eq : splitChild? row17503Orientation.signs box17503_6_gram320_run0 0 0 1 10 (57309910024795) false = box17503_6_gram320_left := by decide +kernel

private def box17503_6_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram320_run0 0 0 1 10 (57309910024795) true).map Grid.toRows)
private def box17503_6_gram320_right : Option (Grid 11) := box17503_6_gram320_rightRows.map Grid.ofRows
private theorem box17503_6_gram320_right_eq : splitChild? row17503Orientation.signs box17503_6_gram320_run0 0 0 1 10 (57309910024795) true = box17503_6_gram320_right := by decide +kernel

private def box17503_6_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram320_left.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a950879276a97474a197817451a251725121a071a85187a0879183708387a175a154a1a25151a89384918487a384a1a381))).map Grid.toRows)
private def box17503_6_gram321_run0 : Option (Grid 11) := box17503_6_gram321_run0Rows.map Grid.ofRows
private theorem box17503_6_gram321_run0_eq : (box17503_6_gram320_left.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a950879276a97474a197817451a251725121a071a85187a0879183708387a175a154a1a25151a89384918487a384a1a381)) = box17503_6_gram321_run0 := by decide +kernel

private def box17503_6_gram321_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram321_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a950879276a97474a197817451a251725121a071a85187a0879183708387a175a1))).map Grid.toRows)
private def box17503_6_gram321_run8 : Option (Grid 11) := box17503_6_gram321_run8Rows.map Grid.ofRows
private theorem box17503_6_gram321_run8_eq : (box17503_6_gram321_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a950879276a97474a197817451a251725121a071a85187a0879183708387a175a1)) = box17503_6_gram321_run8 := by decide +kernel

private def box17503_6_gram321_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram321_run8.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a950879276a97474a197817451a2517251))).map Grid.toRows)
private def box17503_6_gram321_run16 : Option (Grid 11) := box17503_6_gram321_run16Rows.map Grid.ofRows
private theorem box17503_6_gram321_run16_eq : (box17503_6_gram321_run8.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a950879276a97474a197817451a2517251)) = box17503_6_gram321_run16 := by decide +kernel

private def box17503_6_gram321_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram321_run16.bind (run row17503Orientation.signs 5 0xa52121a05120a21021a9))).map Grid.toRows)
private def box17503_6_gram321_run24 : Option (Grid 11) := box17503_6_gram321_run24Rows.map Grid.ofRows
private theorem box17503_6_gram321_run24_eq : (box17503_6_gram321_run16.bind (run row17503Orientation.signs 5 0xa52121a05120a21021a9)) = box17503_6_gram321_run24 := by decide +kernel

private theorem box17503_6_gram321_run : box17503_6_gram320_left.bind (run row17503Orientation.signs 29 0xa52121a05120a21021a950879276a97474a197817451a251725121a071a85187a0879183708387a175a154a1a25151a89384918487a384a1a381) = box17503_6_gram321_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa52121a05120a21021a950879276a97474a197817451a251725121a071a85187a0879183708387a175a154a1a25151a89384918487a384a1a381 box17503_6_gram321_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa52121a05120a21021a950879276a97474a197817451a251725121a071a85187a0879183708387a175a1 box17503_6_gram321_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa52121a05120a21021a950879276a97474a197817451a2517251 box17503_6_gram321_run16_eq (box17503_6_gram321_run24_eq)))

def box17503_6_gram321 : Tree 11 := .close 29 0xa52121a05120a21021a950879276a97474a197817451a251725121a071a85187a0879183708387a175a154a1a25151a89384918487a384a1a381
private theorem box17503_6_gram321_checked : box17503_6_gram321.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram320_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram321_run (by decide +kernel)

private def box17503_6_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram320_right.bind (run row17503Orientation.signs 8 0x9183518353a8938487a384a1a381a371))).map Grid.toRows)
private def box17503_6_gram322_run0 : Option (Grid 11) := box17503_6_gram322_run0Rows.map Grid.ofRows
private theorem box17503_6_gram322_run0_eq : (box17503_6_gram320_right.bind (run row17503Orientation.signs 8 0x9183518353a8938487a384a1a381a371)) = box17503_6_gram322_run0 := by decide +kernel

private theorem box17503_6_gram322_run : box17503_6_gram320_right.bind (run row17503Orientation.signs 8 0x9183518353a8938487a384a1a381a371) = box17503_6_gram322_run0 :=
  box17503_6_gram322_run0_eq

private def box17503_6_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram322_run0 0 0 8 10 (-82749342637074) false).map Grid.toRows)
private def box17503_6_gram322_left : Option (Grid 11) := box17503_6_gram322_leftRows.map Grid.ofRows
private theorem box17503_6_gram322_left_eq : splitChild? row17503Orientation.signs box17503_6_gram322_run0 0 0 8 10 (-82749342637074) false = box17503_6_gram322_left := by decide +kernel

private def box17503_6_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram322_run0 0 0 8 10 (-82749342637074) true).map Grid.toRows)
private def box17503_6_gram322_right : Option (Grid 11) := box17503_6_gram322_rightRows.map Grid.ofRows
private theorem box17503_6_gram322_right_eq : splitChild? row17503Orientation.signs box17503_6_gram322_run0 0 0 8 10 (-82749342637074) true = box17503_6_gram322_right := by decide +kernel

private def box17503_6_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram322_left.bind (run row17503Orientation.signs 8 0xa192a94242a1a251425121a0512021a942969276a28597a4a97474a154a1725182a021a0518797a471a475a174a17481a25151a850a8a087918487a184a1a081))).map Grid.toRows)
private def box17503_6_gram323_run0 : Option (Grid 11) := box17503_6_gram323_run0Rows.map Grid.ofRows
private theorem box17503_6_gram323_run0_eq : (box17503_6_gram322_left.bind (run row17503Orientation.signs 8 0xa192a94242a1a251425121a0512021a942969276a28597a4a97474a154a1725182a021a0518797a471a475a174a17481a25151a850a8a087918487a184a1a081)) = box17503_6_gram323_run0 := by decide +kernel

private def box17503_6_gram323_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram323_run0.bind (run row17503Orientation.signs 8 0xa192a94242a1a251425121a0512021a942969276a28597a4a97474a154a1725182a021a0518797a471a475a174a17481))).map Grid.toRows)
private def box17503_6_gram323_run8 : Option (Grid 11) := box17503_6_gram323_run8Rows.map Grid.ofRows
private theorem box17503_6_gram323_run8_eq : (box17503_6_gram323_run0.bind (run row17503Orientation.signs 8 0xa192a94242a1a251425121a0512021a942969276a28597a4a97474a154a1725182a021a0518797a471a475a174a17481)) = box17503_6_gram323_run8 := by decide +kernel

private def box17503_6_gram323_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram323_run8.bind (run row17503Orientation.signs 8 0xa192a94242a1a251425121a0512021a942969276a28597a4a97474a154a17251))).map Grid.toRows)
private def box17503_6_gram323_run16 : Option (Grid 11) := box17503_6_gram323_run16Rows.map Grid.ofRows
private theorem box17503_6_gram323_run16_eq : (box17503_6_gram323_run8.bind (run row17503Orientation.signs 8 0xa192a94242a1a251425121a0512021a942969276a28597a4a97474a154a17251)) = box17503_6_gram323_run16 := by decide +kernel

private def box17503_6_gram323_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram323_run16.bind (run row17503Orientation.signs 8 0xa192a94242a1a251425121a0512021a9))).map Grid.toRows)
private def box17503_6_gram323_run24 : Option (Grid 11) := box17503_6_gram323_run24Rows.map Grid.ofRows
private theorem box17503_6_gram323_run24_eq : (box17503_6_gram323_run16.bind (run row17503Orientation.signs 8 0xa192a94242a1a251425121a0512021a9)) = box17503_6_gram323_run24 := by decide +kernel

private theorem box17503_6_gram323_run : box17503_6_gram322_left.bind (run row17503Orientation.signs 32 0xa192a94242a1a251425121a0512021a942969276a28597a4a97474a154a1725182a021a0518797a471a475a174a17481a25151a850a8a087918487a184a1a081) = box17503_6_gram323_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa192a94242a1a251425121a0512021a942969276a28597a4a97474a154a1725182a021a0518797a471a475a174a17481a25151a850a8a087918487a184a1a081 box17503_6_gram323_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa192a94242a1a251425121a0512021a942969276a28597a4a97474a154a1725182a021a0518797a471a475a174a17481 box17503_6_gram323_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa192a94242a1a251425121a0512021a942969276a28597a4a97474a154a17251 box17503_6_gram323_run16_eq (box17503_6_gram323_run24_eq)))

def box17503_6_gram323 : Tree 11 := .close 32 0xa192a94242a1a251425121a0512021a942969276a28597a4a97474a154a1725182a021a0518797a471a475a174a17481a25151a850a8a087918487a184a1a081
private theorem box17503_6_gram323_checked : box17503_6_gram323.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram322_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram323_run (by decide +kernel)

private def box17503_6_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram322_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a251903121a0518750879276a97474a140a197817481a251725175a871a851a8a0879384918487a184a1a081))).map Grid.toRows)
private def box17503_6_gram324_run0 : Option (Grid 11) := box17503_6_gram324_run0Rows.map Grid.ofRows
private theorem box17503_6_gram324_run0_eq : (box17503_6_gram322_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a251903121a0518750879276a97474a140a197817481a251725175a871a851a8a0879384918487a184a1a081)) = box17503_6_gram324_run0 := by decide +kernel

private def box17503_6_gram324_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram324_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a251903121a0518750879276a97474a140a197817481a251725175a8))).map Grid.toRows)
private def box17503_6_gram324_run8 : Option (Grid 11) := box17503_6_gram324_run8Rows.map Grid.ofRows
private theorem box17503_6_gram324_run8_eq : (box17503_6_gram324_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a251903121a0518750879276a97474a140a197817481a251725175a8)) = box17503_6_gram324_run8 := by decide +kernel

private def box17503_6_gram324_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram324_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a251903121a0518750879276))).map Grid.toRows)
private def box17503_6_gram324_run16 : Option (Grid 11) := box17503_6_gram324_run16Rows.map Grid.ofRows
private theorem box17503_6_gram324_run16_eq : (box17503_6_gram324_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a251903121a0518750879276)) = box17503_6_gram324_run16 := by decide +kernel

private def box17503_6_gram324_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram324_run16.bind (run row17503Orientation.signs 2 0x809490a2))).map Grid.toRows)
private def box17503_6_gram324_run24 : Option (Grid 11) := box17503_6_gram324_run24Rows.map Grid.ofRows
private theorem box17503_6_gram324_run24_eq : (box17503_6_gram324_run16.bind (run row17503Orientation.signs 2 0x809490a2)) = box17503_6_gram324_run24 := by decide +kernel

private theorem box17503_6_gram324_run : box17503_6_gram322_right.bind (run row17503Orientation.signs 26 0x809490a2905292a1a251903121a0518750879276a97474a140a197817481a251725175a871a851a8a0879384918487a184a1a081) = box17503_6_gram324_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x809490a2905292a1a251903121a0518750879276a97474a140a197817481a251725175a871a851a8a0879384918487a184a1a081 box17503_6_gram324_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x809490a2905292a1a251903121a0518750879276a97474a140a197817481a251725175a8 box17503_6_gram324_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x809490a2905292a1a251903121a0518750879276 box17503_6_gram324_run16_eq (box17503_6_gram324_run24_eq)))

def box17503_6_gram324 : Tree 11 := .close 26 0x809490a2905292a1a251903121a0518750879276a97474a140a197817481a251725175a871a851a8a0879384918487a184a1a081
private theorem box17503_6_gram324_checked : box17503_6_gram324.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram322_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram324_run (by decide +kernel)

def box17503_6_gram322 : Tree 11 := .split 8 0x9183518353a8938487a384a1a381a371 8 10 (-82749342637074) box17503_6_gram323 box17503_6_gram324
private theorem box17503_6_gram322_checked : box17503_6_gram322.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram320_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram322_run box17503_6_gram322_left_eq box17503_6_gram322_right_eq box17503_6_gram323_checked box17503_6_gram324_checked

def box17503_6_gram320 : Tree 11 := .split 8 0x5183438153a8a08384a1a38184318031 1 10 (57309910024795) box17503_6_gram321 box17503_6_gram322
private theorem box17503_6_gram320_checked : box17503_6_gram320.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram318_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram320_run box17503_6_gram320_left_eq box17503_6_gram320_right_eq box17503_6_gram321_checked box17503_6_gram322_checked

def box17503_6_gram318 : Tree 11 := .split 2 0x53a8a381 1 8 (172583114980650) box17503_6_gram319 box17503_6_gram320
private theorem box17503_6_gram318_checked : box17503_6_gram318.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram317_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram318_run box17503_6_gram318_left_eq box17503_6_gram318_right_eq box17503_6_gram319_checked box17503_6_gram320_checked

private theorem box17503_6_gram325_run : box17503_6_gram317_right.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram317_right :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram317_right

private def box17503_6_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram317_right 0 0 1 8 (172583114980650) false).map Grid.toRows)
private def box17503_6_gram325_left : Option (Grid 11) := box17503_6_gram325_leftRows.map Grid.ofRows
private theorem box17503_6_gram325_left_eq : splitChild? row17503Orientation.signs box17503_6_gram317_right 0 0 1 8 (172583114980650) false = box17503_6_gram325_left := by decide +kernel

private def box17503_6_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram317_right 0 0 1 8 (172583114980650) true).map Grid.toRows)
private def box17503_6_gram325_right : Option (Grid 11) := box17503_6_gram325_rightRows.map Grid.ofRows
private theorem box17503_6_gram325_right_eq : splitChild? row17503Orientation.signs box17503_6_gram317_right 0 0 1 8 (172583114980650) true = box17503_6_gram325_right := by decide +kernel

private def box17503_6_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram325_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_6_gram326_run0 : Option (Grid 11) := box17503_6_gram326_run0Rows.map Grid.ofRows
private theorem box17503_6_gram326_run0_eq : (box17503_6_gram325_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_6_gram326_run0 := by decide +kernel

private theorem box17503_6_gram326_run : box17503_6_gram325_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_6_gram326_run0 :=
  box17503_6_gram326_run0_eq

def box17503_6_gram326 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_6_gram326_checked : box17503_6_gram326.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram325_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram326_run (by decide +kernel)

private def box17503_6_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram325_right.bind (run row17503Orientation.signs 8 0x809490a2905292a150a140a1a2519041803121a05187a08792769184a974a08375a184a174a140a197817481a081a371a251725175a871a851a884a781a7a1875187518387a153a871a887a39183a083a3818431))).map Grid.toRows)
private def box17503_6_gram327_run0 : Option (Grid 11) := box17503_6_gram327_run0Rows.map Grid.ofRows
private theorem box17503_6_gram327_run0_eq : (box17503_6_gram325_right.bind (run row17503Orientation.signs 8 0x809490a2905292a150a140a1a2519041803121a05187a08792769184a974a08375a184a174a140a197817481a081a371a251725175a871a851a884a781a7a1875187518387a153a871a887a39183a083a3818431)) = box17503_6_gram327_run0 := by decide +kernel

private def box17503_6_gram327_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram327_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a150a140a1a2519041803121a05187a08792769184a974a08375a184a174a140a197817481a081a371a251725175a871a851a884a781a7a18751875183))).map Grid.toRows)
private def box17503_6_gram327_run8 : Option (Grid 11) := box17503_6_gram327_run8Rows.map Grid.ofRows
private theorem box17503_6_gram327_run8_eq : (box17503_6_gram327_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a150a140a1a2519041803121a05187a08792769184a974a08375a184a174a140a197817481a081a371a251725175a871a851a884a781a7a18751875183)) = box17503_6_gram327_run8 := by decide +kernel

private def box17503_6_gram327_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram327_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a150a140a1a2519041803121a05187a08792769184a974a08375a184a174a140a197817481a081a371a2517251))).map Grid.toRows)
private def box17503_6_gram327_run16 : Option (Grid 11) := box17503_6_gram327_run16Rows.map Grid.ofRows
private theorem box17503_6_gram327_run16_eq : (box17503_6_gram327_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a150a140a1a2519041803121a05187a08792769184a974a08375a184a174a140a197817481a081a371a2517251)) = box17503_6_gram327_run16 := by decide +kernel

private def box17503_6_gram327_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram327_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a150a140a1a2519041803121a05187a08792769184a974a08375a184a1))).map Grid.toRows)
private def box17503_6_gram327_run24 : Option (Grid 11) := box17503_6_gram327_run24Rows.map Grid.ofRows
private theorem box17503_6_gram327_run24_eq : (box17503_6_gram327_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a150a140a1a2519041803121a05187a08792769184a974a08375a184a1)) = box17503_6_gram327_run24 := by decide +kernel

private def box17503_6_gram327_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram327_run24.bind (run row17503Orientation.signs 8 0x809490a2905292a150a140a1a2519041803121a0))).map Grid.toRows)
private def box17503_6_gram327_run32 : Option (Grid 11) := box17503_6_gram327_run32Rows.map Grid.ofRows
private theorem box17503_6_gram327_run32_eq : (box17503_6_gram327_run24.bind (run row17503Orientation.signs 8 0x809490a2905292a150a140a1a2519041803121a0)) = box17503_6_gram327_run32 := by decide +kernel

private def box17503_6_gram327_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram327_run32.bind (run row17503Orientation.signs 2 0x809490a2))).map Grid.toRows)
private def box17503_6_gram327_run40 : Option (Grid 11) := box17503_6_gram327_run40Rows.map Grid.ofRows
private theorem box17503_6_gram327_run40_eq : (box17503_6_gram327_run32.bind (run row17503Orientation.signs 2 0x809490a2)) = box17503_6_gram327_run40 := by decide +kernel

private theorem box17503_6_gram327_run : box17503_6_gram325_right.bind (run row17503Orientation.signs 42 0x809490a2905292a150a140a1a2519041803121a05187a08792769184a974a08375a184a174a140a197817481a081a371a251725175a871a851a884a781a7a1875187518387a153a871a887a39183a083a3818431) = box17503_6_gram327_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x809490a2905292a150a140a1a2519041803121a05187a08792769184a974a08375a184a174a140a197817481a081a371a251725175a871a851a884a781a7a1875187518387a153a871a887a39183a083a3818431 box17503_6_gram327_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x809490a2905292a150a140a1a2519041803121a05187a08792769184a974a08375a184a174a140a197817481a081a371a251725175a871a851a884a781a7a18751875183 box17503_6_gram327_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x809490a2905292a150a140a1a2519041803121a05187a08792769184a974a08375a184a174a140a197817481a081a371a2517251 box17503_6_gram327_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x809490a2905292a150a140a1a2519041803121a05187a08792769184a974a08375a184a1 box17503_6_gram327_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x809490a2905292a150a140a1a2519041803121a0 box17503_6_gram327_run32_eq (box17503_6_gram327_run40_eq)))))

def box17503_6_gram327 : Tree 11 := .close 42 0x809490a2905292a150a140a1a2519041803121a05187a08792769184a974a08375a184a174a140a197817481a081a371a251725175a871a851a884a781a7a1875187518387a153a871a887a39183a083a3818431
private theorem box17503_6_gram327_checked : box17503_6_gram327.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram325_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram327_run (by decide +kernel)

def box17503_6_gram325 : Tree 11 := .split 0 0x0 1 8 (172583114980650) box17503_6_gram326 box17503_6_gram327
private theorem box17503_6_gram325_checked : box17503_6_gram325.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram317_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram325_run box17503_6_gram325_left_eq box17503_6_gram325_right_eq box17503_6_gram326_checked box17503_6_gram327_checked

def box17503_6_gram317 : Tree 11 := .split 0 0x0 8 10 (-70029626330935) box17503_6_gram318 box17503_6_gram325
private theorem box17503_6_gram317_checked : box17503_6_gram317.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram316_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram317_run box17503_6_gram317_left_eq box17503_6_gram317_right_eq box17503_6_gram318_checked box17503_6_gram325_checked

private def box17503_6_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram316_right.bind (run row17503Orientation.signs 2 0x51a4a371))).map Grid.toRows)
private def box17503_6_gram328_run0 : Option (Grid 11) := box17503_6_gram328_run0Rows.map Grid.ofRows
private theorem box17503_6_gram328_run0_eq : (box17503_6_gram316_right.bind (run row17503Orientation.signs 2 0x51a4a371)) = box17503_6_gram328_run0 := by decide +kernel

private theorem box17503_6_gram328_run : box17503_6_gram316_right.bind (run row17503Orientation.signs 2 0x51a4a371) = box17503_6_gram328_run0 :=
  box17503_6_gram328_run0_eq

private def box17503_6_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram328_run0 0 0 8 10 (-70029626330935) false).map Grid.toRows)
private def box17503_6_gram328_left : Option (Grid 11) := box17503_6_gram328_leftRows.map Grid.ofRows
private theorem box17503_6_gram328_left_eq : splitChild? row17503Orientation.signs box17503_6_gram328_run0 0 0 8 10 (-70029626330935) false = box17503_6_gram328_left := by decide +kernel

private def box17503_6_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram328_run0 0 0 8 10 (-70029626330935) true).map Grid.toRows)
private def box17503_6_gram328_right : Option (Grid 11) := box17503_6_gram328_rightRows.map Grid.ofRows
private theorem box17503_6_gram328_right_eq : splitChild? row17503Orientation.signs box17503_6_gram328_run0 0 0 8 10 (-70029626330935) true = box17503_6_gram328_right := by decide +kernel

private theorem box17503_6_gram329_run : box17503_6_gram328_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram328_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram328_left

private def box17503_6_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram328_left 0 0 1 8 (172583114980650) false).map Grid.toRows)
private def box17503_6_gram329_left : Option (Grid 11) := box17503_6_gram329_leftRows.map Grid.ofRows
private theorem box17503_6_gram329_left_eq : splitChild? row17503Orientation.signs box17503_6_gram328_left 0 0 1 8 (172583114980650) false = box17503_6_gram329_left := by decide +kernel

private def box17503_6_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram328_left 0 0 1 8 (172583114980650) true).map Grid.toRows)
private def box17503_6_gram329_right : Option (Grid 11) := box17503_6_gram329_rightRows.map Grid.ofRows
private theorem box17503_6_gram329_right_eq : splitChild? row17503Orientation.signs box17503_6_gram328_left 0 0 1 8 (172583114980650) true = box17503_6_gram329_right := by decide +kernel

private def box17503_6_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram329_left.bind (run row17503Orientation.signs 8 0x809490a2905292a190a1a94191a221a09276a2857285a97475a1978182a0a28582a050a85187a087918387a174a19381745187a575a154a1a251904151a85183a0814081403153a8a08384a1a38143818031))).map Grid.toRows)
private def box17503_6_gram330_run0 : Option (Grid 11) := box17503_6_gram330_run0Rows.map Grid.ofRows
private theorem box17503_6_gram330_run0_eq : (box17503_6_gram329_left.bind (run row17503Orientation.signs 8 0x809490a2905292a190a1a94191a221a09276a2857285a97475a1978182a0a28582a050a85187a087918387a174a19381745187a575a154a1a251904151a85183a0814081403153a8a08384a1a38143818031)) = box17503_6_gram330_run0 := by decide +kernel

private def box17503_6_gram330_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram330_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a190a1a94191a221a09276a2857285a97475a1978182a0a28582a050a85187a087918387a174a19381745187a575a154a1a251904151a85183a081))).map Grid.toRows)
private def box17503_6_gram330_run8 : Option (Grid 11) := box17503_6_gram330_run8Rows.map Grid.ofRows
private theorem box17503_6_gram330_run8_eq : (box17503_6_gram330_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a190a1a94191a221a09276a2857285a97475a1978182a0a28582a050a85187a087918387a174a19381745187a575a154a1a251904151a85183a081)) = box17503_6_gram330_run8 := by decide +kernel

private def box17503_6_gram330_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram330_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a190a1a94191a221a09276a2857285a97475a1978182a0a28582a050a85187a087918387a174a193817451))).map Grid.toRows)
private def box17503_6_gram330_run16 : Option (Grid 11) := box17503_6_gram330_run16Rows.map Grid.ofRows
private theorem box17503_6_gram330_run16_eq : (box17503_6_gram330_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a190a1a94191a221a09276a2857285a97475a1978182a0a28582a050a85187a087918387a174a193817451)) = box17503_6_gram330_run16 := by decide +kernel

private def box17503_6_gram330_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram330_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a190a1a94191a221a09276a2857285a97475a1978182a0a28582a0))).map Grid.toRows)
private def box17503_6_gram330_run24 : Option (Grid 11) := box17503_6_gram330_run24Rows.map Grid.ofRows
private theorem box17503_6_gram330_run24_eq : (box17503_6_gram330_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a190a1a94191a221a09276a2857285a97475a1978182a0a28582a0)) = box17503_6_gram330_run24 := by decide +kernel

private def box17503_6_gram330_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram330_run24.bind (run row17503Orientation.signs 8 0x809490a2905292a190a1a94191a221a09276))).map Grid.toRows)
private def box17503_6_gram330_run32 : Option (Grid 11) := box17503_6_gram330_run32Rows.map Grid.ofRows
private theorem box17503_6_gram330_run32_eq : (box17503_6_gram330_run24.bind (run row17503Orientation.signs 8 0x809490a2905292a190a1a94191a221a09276)) = box17503_6_gram330_run32 := by decide +kernel

private def box17503_6_gram330_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram330_run32.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_6_gram330_run40 : Option (Grid 11) := box17503_6_gram330_run40Rows.map Grid.ofRows
private theorem box17503_6_gram330_run40_eq : (box17503_6_gram330_run32.bind (run row17503Orientation.signs 1 0x8094)) = box17503_6_gram330_run40 := by decide +kernel

private theorem box17503_6_gram330_run : box17503_6_gram329_left.bind (run row17503Orientation.signs 41 0x809490a2905292a190a1a94191a221a09276a2857285a97475a1978182a0a28582a050a85187a087918387a174a19381745187a575a154a1a251904151a85183a0814081403153a8a08384a1a38143818031) = box17503_6_gram330_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x809490a2905292a190a1a94191a221a09276a2857285a97475a1978182a0a28582a050a85187a087918387a174a19381745187a575a154a1a251904151a85183a0814081403153a8a08384a1a38143818031 box17503_6_gram330_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x809490a2905292a190a1a94191a221a09276a2857285a97475a1978182a0a28582a050a85187a087918387a174a19381745187a575a154a1a251904151a85183a081 box17503_6_gram330_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x809490a2905292a190a1a94191a221a09276a2857285a97475a1978182a0a28582a050a85187a087918387a174a193817451 box17503_6_gram330_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x809490a2905292a190a1a94191a221a09276a2857285a97475a1978182a0a28582a0 box17503_6_gram330_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x809490a2905292a190a1a94191a221a09276 box17503_6_gram330_run32_eq (box17503_6_gram330_run40_eq)))))

def box17503_6_gram330 : Tree 11 := .close 41 0x809490a2905292a190a1a94191a221a09276a2857285a97475a1978182a0a28582a050a85187a087918387a174a19381745187a575a154a1a251904151a85183a0814081403153a8a08384a1a38143818031
private theorem box17503_6_gram330_checked : box17503_6_gram330.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram329_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram330_run (by decide +kernel)

private def box17503_6_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram329_right.bind (run row17503Orientation.signs 2 0x84318031))).map Grid.toRows)
private def box17503_6_gram331_run0 : Option (Grid 11) := box17503_6_gram331_run0Rows.map Grid.ofRows
private theorem box17503_6_gram331_run0_eq : (box17503_6_gram329_right.bind (run row17503Orientation.signs 2 0x84318031)) = box17503_6_gram331_run0 := by decide +kernel

private theorem box17503_6_gram331_run : box17503_6_gram329_right.bind (run row17503Orientation.signs 2 0x84318031) = box17503_6_gram331_run0 :=
  box17503_6_gram331_run0_eq

private def box17503_6_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram331_run0 0 0 1 10 (82749342637072) false).map Grid.toRows)
private def box17503_6_gram331_left : Option (Grid 11) := box17503_6_gram331_leftRows.map Grid.ofRows
private theorem box17503_6_gram331_left_eq : splitChild? row17503Orientation.signs box17503_6_gram331_run0 0 0 1 10 (82749342637072) false = box17503_6_gram331_left := by decide +kernel

private def box17503_6_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram331_run0 0 0 1 10 (82749342637072) true).map Grid.toRows)
private def box17503_6_gram331_right : Option (Grid 11) := box17503_6_gram331_rightRows.map Grid.ofRows
private theorem box17503_6_gram331_right_eq : splitChild? row17503Orientation.signs box17503_6_gram331_run0 0 0 1 10 (82749342637072) true = box17503_6_gram331_right := by decide +kernel

private def box17503_6_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram331_left.bind (run row17503Orientation.signs 4 0x54a151a8a083a381))).map Grid.toRows)
private def box17503_6_gram332_run0 : Option (Grid 11) := box17503_6_gram332_run0Rows.map Grid.ofRows
private theorem box17503_6_gram332_run0_eq : (box17503_6_gram331_left.bind (run row17503Orientation.signs 4 0x54a151a8a083a381)) = box17503_6_gram332_run0 := by decide +kernel

private theorem box17503_6_gram332_run : box17503_6_gram331_left.bind (run row17503Orientation.signs 4 0x54a151a8a083a381) = box17503_6_gram332_run0 :=
  box17503_6_gram332_run0_eq

private def box17503_6_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram332_run0 0 0 8 10 (-82749342637074) false).map Grid.toRows)
private def box17503_6_gram332_left : Option (Grid 11) := box17503_6_gram332_leftRows.map Grid.ofRows
private theorem box17503_6_gram332_left_eq : splitChild? row17503Orientation.signs box17503_6_gram332_run0 0 0 8 10 (-82749342637074) false = box17503_6_gram332_left := by decide +kernel

private def box17503_6_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram332_run0 0 0 8 10 (-82749342637074) true).map Grid.toRows)
private def box17503_6_gram332_right : Option (Grid 11) := box17503_6_gram332_rightRows.map Grid.ofRows
private theorem box17503_6_gram332_right_eq : splitChild? row17503Orientation.signs box17503_6_gram332_run0 0 0 8 10 (-82749342637074) true = box17503_6_gram332_right := by decide +kernel

private def box17503_6_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram332_left.bind (run row17503Orientation.signs 8 0x64a7927697a474a1725171a475a174a17451a25151a8518375a175a853a884a1))).map Grid.toRows)
private def box17503_6_gram333_run0 : Option (Grid 11) := box17503_6_gram333_run0Rows.map Grid.ofRows
private theorem box17503_6_gram333_run0_eq : (box17503_6_gram332_left.bind (run row17503Orientation.signs 8 0x64a7927697a474a1725171a475a174a17451a25151a8518375a175a853a884a1)) = box17503_6_gram333_run0 := by decide +kernel

private def box17503_6_gram333_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram333_run0.bind (run row17503Orientation.signs 8 0x64a7927697a474a1725171a475a174a1))).map Grid.toRows)
private def box17503_6_gram333_run8 : Option (Grid 11) := box17503_6_gram333_run8Rows.map Grid.ofRows
private theorem box17503_6_gram333_run8_eq : (box17503_6_gram333_run0.bind (run row17503Orientation.signs 8 0x64a7927697a474a1725171a475a174a1)) = box17503_6_gram333_run8 := by decide +kernel

private theorem box17503_6_gram333_run : box17503_6_gram332_left.bind (run row17503Orientation.signs 16 0x64a7927697a474a1725171a475a174a17451a25151a8518375a175a853a884a1) = box17503_6_gram333_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x64a7927697a474a1725171a475a174a17451a25151a8518375a175a853a884a1 box17503_6_gram333_run0_eq (box17503_6_gram333_run8_eq)

private def box17503_6_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram333_run8 0 0 1 8 (184904952186484) false).map Grid.toRows)
private def box17503_6_gram333_left : Option (Grid 11) := box17503_6_gram333_leftRows.map Grid.ofRows
private theorem box17503_6_gram333_left_eq : splitChild? row17503Orientation.signs box17503_6_gram333_run8 0 0 1 8 (184904952186484) false = box17503_6_gram333_left := by decide +kernel

private def box17503_6_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram333_run8 0 0 1 8 (184904952186484) true).map Grid.toRows)
private def box17503_6_gram333_right : Option (Grid 11) := box17503_6_gram333_rightRows.map Grid.ofRows
private theorem box17503_6_gram333_right_eq : splitChild? row17503Orientation.signs box17503_6_gram333_run8 0 0 1 8 (184904952186484) true = box17503_6_gram333_right := by decide +kernel

private def box17503_6_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram333_left.bind (run row17503Orientation.signs 8 0x80949062605240816571903150a861949384918484a14381a0818031))).map Grid.toRows)
private def box17503_6_gram334_run0 : Option (Grid 11) := box17503_6_gram334_run0Rows.map Grid.ofRows
private theorem box17503_6_gram334_run0_eq : (box17503_6_gram333_left.bind (run row17503Orientation.signs 8 0x80949062605240816571903150a861949384918484a14381a0818031)) = box17503_6_gram334_run0 := by decide +kernel

private def box17503_6_gram334_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram334_run0.bind (run row17503Orientation.signs 6 0x809490626052408165719031))).map Grid.toRows)
private def box17503_6_gram334_run8 : Option (Grid 11) := box17503_6_gram334_run8Rows.map Grid.ofRows
private theorem box17503_6_gram334_run8_eq : (box17503_6_gram334_run0.bind (run row17503Orientation.signs 6 0x809490626052408165719031)) = box17503_6_gram334_run8 := by decide +kernel

private theorem box17503_6_gram334_run : box17503_6_gram333_left.bind (run row17503Orientation.signs 14 0x80949062605240816571903150a861949384918484a14381a0818031) = box17503_6_gram334_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x80949062605240816571903150a861949384918484a14381a0818031 box17503_6_gram334_run0_eq (box17503_6_gram334_run8_eq)

def box17503_6_gram334 : Tree 11 := .close 14 0x80949062605240816571903150a861949384918484a14381a0818031
private theorem box17503_6_gram334_checked : box17503_6_gram334.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram333_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram334_run (by decide +kernel)

private def box17503_6_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram333_right.bind (run row17503Orientation.signs 8 0x72969285954397a154a143817251a94182a021a091a851a89384918484a14381a0818031))).map Grid.toRows)
private def box17503_6_gram335_run0 : Option (Grid 11) := box17503_6_gram335_run0Rows.map Grid.ofRows
private theorem box17503_6_gram335_run0_eq : (box17503_6_gram333_right.bind (run row17503Orientation.signs 8 0x72969285954397a154a143817251a94182a021a091a851a89384918484a14381a0818031)) = box17503_6_gram335_run0 := by decide +kernel

private def box17503_6_gram335_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram335_run0.bind (run row17503Orientation.signs 8 0x72969285954397a154a143817251a94182a021a0))).map Grid.toRows)
private def box17503_6_gram335_run8 : Option (Grid 11) := box17503_6_gram335_run8Rows.map Grid.ofRows
private theorem box17503_6_gram335_run8_eq : (box17503_6_gram335_run0.bind (run row17503Orientation.signs 8 0x72969285954397a154a143817251a94182a021a0)) = box17503_6_gram335_run8 := by decide +kernel

private def box17503_6_gram335_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram335_run8.bind (run row17503Orientation.signs 2 0x72969285))).map Grid.toRows)
private def box17503_6_gram335_run16 : Option (Grid 11) := box17503_6_gram335_run16Rows.map Grid.ofRows
private theorem box17503_6_gram335_run16_eq : (box17503_6_gram335_run8.bind (run row17503Orientation.signs 2 0x72969285)) = box17503_6_gram335_run16 := by decide +kernel

private theorem box17503_6_gram335_run : box17503_6_gram333_right.bind (run row17503Orientation.signs 18 0x72969285954397a154a143817251a94182a021a091a851a89384918484a14381a0818031) = box17503_6_gram335_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x72969285954397a154a143817251a94182a021a091a851a89384918484a14381a0818031 box17503_6_gram335_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x72969285954397a154a143817251a94182a021a0 box17503_6_gram335_run8_eq (box17503_6_gram335_run16_eq))

def box17503_6_gram335 : Tree 11 := .close 18 0x72969285954397a154a143817251a94182a021a091a851a89384918484a14381a0818031
private theorem box17503_6_gram335_checked : box17503_6_gram335.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram333_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram335_run (by decide +kernel)

def box17503_6_gram333 : Tree 11 := .split 16 0x64a7927697a474a1725171a475a174a17451a25151a8518375a175a853a884a1 1 8 (184904952186484) box17503_6_gram334 box17503_6_gram335
private theorem box17503_6_gram333_checked : box17503_6_gram333.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram332_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram333_run box17503_6_gram333_left_eq box17503_6_gram333_right_eq box17503_6_gram334_checked box17503_6_gram335_checked

private def box17503_6_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram332_right.bind (run row17503Orientation.signs 8 0xa941a92121a09276a28591a2a251725182a021a09276a28597a4a97474a1725182a021a0a08797a471a487a175a174a17451a25175a851a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_6_gram336_run0 : Option (Grid 11) := box17503_6_gram336_run0Rows.map Grid.ofRows
private theorem box17503_6_gram336_run0_eq : (box17503_6_gram332_right.bind (run row17503Orientation.signs 8 0xa941a92121a09276a28591a2a251725182a021a09276a28597a4a97474a1725182a021a0a08797a471a487a175a174a17451a25175a851a8918487a384a1a381a081)) = box17503_6_gram336_run0 := by decide +kernel

private def box17503_6_gram336_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram336_run0.bind (run row17503Orientation.signs 8 0xa941a92121a09276a28591a2a251725182a021a09276a28597a4a97474a1725182a021a0a08797a471a487a175a174a17451))).map Grid.toRows)
private def box17503_6_gram336_run8 : Option (Grid 11) := box17503_6_gram336_run8Rows.map Grid.ofRows
private theorem box17503_6_gram336_run8_eq : (box17503_6_gram336_run0.bind (run row17503Orientation.signs 8 0xa941a92121a09276a28591a2a251725182a021a09276a28597a4a97474a1725182a021a0a08797a471a487a175a174a17451)) = box17503_6_gram336_run8 := by decide +kernel

private def box17503_6_gram336_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram336_run8.bind (run row17503Orientation.signs 8 0xa941a92121a09276a28591a2a251725182a021a09276a28597a4a97474a1725182a0))).map Grid.toRows)
private def box17503_6_gram336_run16 : Option (Grid 11) := box17503_6_gram336_run16Rows.map Grid.ofRows
private theorem box17503_6_gram336_run16_eq : (box17503_6_gram336_run8.bind (run row17503Orientation.signs 8 0xa941a92121a09276a28591a2a251725182a021a09276a28597a4a97474a1725182a0)) = box17503_6_gram336_run16 := by decide +kernel

private def box17503_6_gram336_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram336_run16.bind (run row17503Orientation.signs 8 0xa941a92121a09276a28591a2a251725182a0))).map Grid.toRows)
private def box17503_6_gram336_run24 : Option (Grid 11) := box17503_6_gram336_run24Rows.map Grid.ofRows
private theorem box17503_6_gram336_run24_eq : (box17503_6_gram336_run16.bind (run row17503Orientation.signs 8 0xa941a92121a09276a28591a2a251725182a0)) = box17503_6_gram336_run24 := by decide +kernel

private def box17503_6_gram336_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram336_run24.bind (run row17503Orientation.signs 1 0xa941))).map Grid.toRows)
private def box17503_6_gram336_run32 : Option (Grid 11) := box17503_6_gram336_run32Rows.map Grid.ofRows
private theorem box17503_6_gram336_run32_eq : (box17503_6_gram336_run24.bind (run row17503Orientation.signs 1 0xa941)) = box17503_6_gram336_run32 := by decide +kernel

private theorem box17503_6_gram336_run : box17503_6_gram332_right.bind (run row17503Orientation.signs 33 0xa941a92121a09276a28591a2a251725182a021a09276a28597a4a97474a1725182a021a0a08797a471a487a175a174a17451a25175a851a8918487a384a1a381a081) = box17503_6_gram336_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa941a92121a09276a28591a2a251725182a021a09276a28597a4a97474a1725182a021a0a08797a471a487a175a174a17451a25175a851a8918487a384a1a381a081 box17503_6_gram336_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa941a92121a09276a28591a2a251725182a021a09276a28597a4a97474a1725182a021a0a08797a471a487a175a174a17451 box17503_6_gram336_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa941a92121a09276a28591a2a251725182a021a09276a28597a4a97474a1725182a0 box17503_6_gram336_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa941a92121a09276a28591a2a251725182a0 box17503_6_gram336_run24_eq (box17503_6_gram336_run32_eq))))

def box17503_6_gram336 : Tree 11 := .close 33 0xa941a92121a09276a28591a2a251725182a021a09276a28597a4a97474a1725182a021a0a08797a471a487a175a174a17451a25175a851a8918487a384a1a381a081
private theorem box17503_6_gram336_checked : box17503_6_gram336.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram332_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram336_run (by decide +kernel)

def box17503_6_gram332 : Tree 11 := .split 4 0x54a151a8a083a381 8 10 (-82749342637074) box17503_6_gram333 box17503_6_gram336
private theorem box17503_6_gram332_checked : box17503_6_gram332.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram331_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram332_run box17503_6_gram332_left_eq box17503_6_gram332_right_eq box17503_6_gram333_checked box17503_6_gram336_checked

private def box17503_6_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram331_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_6_gram337_run0 : Option (Grid 11) := box17503_6_gram337_run0Rows.map Grid.ofRows
private theorem box17503_6_gram337_run0_eq : (box17503_6_gram331_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_6_gram337_run0 := by decide +kernel

private theorem box17503_6_gram337_run : box17503_6_gram331_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_6_gram337_run0 :=
  box17503_6_gram337_run0_eq

private def box17503_6_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram337_run0 0 0 8 10 (-82749342637074) false).map Grid.toRows)
private def box17503_6_gram337_left : Option (Grid 11) := box17503_6_gram337_leftRows.map Grid.ofRows
private theorem box17503_6_gram337_left_eq : splitChild? row17503Orientation.signs box17503_6_gram337_run0 0 0 8 10 (-82749342637074) false = box17503_6_gram337_left := by decide +kernel

private def box17503_6_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram337_run0 0 0 8 10 (-82749342637074) true).map Grid.toRows)
private def box17503_6_gram337_right : Option (Grid 11) := box17503_6_gram337_rightRows.map Grid.ofRows
private theorem box17503_6_gram337_right_eq : splitChild? row17503Orientation.signs box17503_6_gram337_run0 0 0 8 10 (-82749342637074) true = box17503_6_gram337_right := by decide +kernel

private def box17503_6_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram337_left.bind (run row17503Orientation.signs 5 0x54a151a8a08384a1a381))).map Grid.toRows)
private def box17503_6_gram338_run0 : Option (Grid 11) := box17503_6_gram338_run0Rows.map Grid.ofRows
private theorem box17503_6_gram338_run0_eq : (box17503_6_gram337_left.bind (run row17503Orientation.signs 5 0x54a151a8a08384a1a381)) = box17503_6_gram338_run0 := by decide +kernel

private theorem box17503_6_gram338_run : box17503_6_gram337_left.bind (run row17503Orientation.signs 5 0x54a151a8a08384a1a381) = box17503_6_gram338_run0 :=
  box17503_6_gram338_run0_eq

private def box17503_6_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram338_run0 0 0 1 8 (184904952186484) false).map Grid.toRows)
private def box17503_6_gram338_left : Option (Grid 11) := box17503_6_gram338_leftRows.map Grid.ofRows
private theorem box17503_6_gram338_left_eq : splitChild? row17503Orientation.signs box17503_6_gram338_run0 0 0 1 8 (184904952186484) false = box17503_6_gram338_left := by decide +kernel

private def box17503_6_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram338_run0 0 0 1 8 (184904952186484) true).map Grid.toRows)
private def box17503_6_gram338_right : Option (Grid 11) := box17503_6_gram338_rightRows.map Grid.ofRows
private theorem box17503_6_gram338_right_eq : splitChild? row17503Orientation.signs box17503_6_gram338_run0 0 0 1 8 (184904952186484) true = box17503_6_gram338_right := by decide +kernel

private def box17503_6_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram338_left.bind (run row17503Orientation.signs 8 0x8094905292a1a25121a09276a9859785954387a175a154a143814081a25172519031215075a853a851a850a89384918487a384a1a3814381a0818031))).map Grid.toRows)
private def box17503_6_gram339_run0 : Option (Grid 11) := box17503_6_gram339_run0Rows.map Grid.ofRows
private theorem box17503_6_gram339_run0_eq : (box17503_6_gram338_left.bind (run row17503Orientation.signs 8 0x8094905292a1a25121a09276a9859785954387a175a154a143814081a25172519031215075a853a851a850a89384918487a384a1a3814381a0818031)) = box17503_6_gram339_run0 := by decide +kernel

private def box17503_6_gram339_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram339_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a25121a09276a9859785954387a175a154a143814081a25172519031215075a853a851a850a8))).map Grid.toRows)
private def box17503_6_gram339_run8 : Option (Grid 11) := box17503_6_gram339_run8Rows.map Grid.ofRows
private theorem box17503_6_gram339_run8_eq : (box17503_6_gram339_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a25121a09276a9859785954387a175a154a143814081a25172519031215075a853a851a850a8)) = box17503_6_gram339_run8 := by decide +kernel

private def box17503_6_gram339_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram339_run8.bind (run row17503Orientation.signs 8 0x8094905292a1a25121a09276a9859785954387a175a154a143814081))).map Grid.toRows)
private def box17503_6_gram339_run16 : Option (Grid 11) := box17503_6_gram339_run16Rows.map Grid.ofRows
private theorem box17503_6_gram339_run16_eq : (box17503_6_gram339_run8.bind (run row17503Orientation.signs 8 0x8094905292a1a25121a09276a9859785954387a175a154a143814081)) = box17503_6_gram339_run16 := by decide +kernel

private def box17503_6_gram339_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram339_run16.bind (run row17503Orientation.signs 6 0x8094905292a1a25121a09276))).map Grid.toRows)
private def box17503_6_gram339_run24 : Option (Grid 11) := box17503_6_gram339_run24Rows.map Grid.ofRows
private theorem box17503_6_gram339_run24_eq : (box17503_6_gram339_run16.bind (run row17503Orientation.signs 6 0x8094905292a1a25121a09276)) = box17503_6_gram339_run24 := by decide +kernel

private theorem box17503_6_gram339_run : box17503_6_gram338_left.bind (run row17503Orientation.signs 30 0x8094905292a1a25121a09276a9859785954387a175a154a143814081a25172519031215075a853a851a850a89384918487a384a1a3814381a0818031) = box17503_6_gram339_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x8094905292a1a25121a09276a9859785954387a175a154a143814081a25172519031215075a853a851a850a89384918487a384a1a3814381a0818031 box17503_6_gram339_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x8094905292a1a25121a09276a9859785954387a175a154a143814081a25172519031215075a853a851a850a8 box17503_6_gram339_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x8094905292a1a25121a09276a9859785954387a175a154a143814081 box17503_6_gram339_run16_eq (box17503_6_gram339_run24_eq)))

def box17503_6_gram339 : Tree 11 := .close 30 0x8094905292a1a25121a09276a9859785954387a175a154a143814081a25172519031215075a853a851a850a89384918487a384a1a3814381a0818031
private theorem box17503_6_gram339_checked : box17503_6_gram339.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram338_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram339_run (by decide +kernel)

private def box17503_6_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram338_right.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a474a192a1a2517251a94182a021a091a8a985954375a154a143817451a251215075a853a851a850a89384918484a1a3814381a0818031))).map Grid.toRows)
private def box17503_6_gram340_run0 : Option (Grid 11) := box17503_6_gram340_run0Rows.map Grid.ofRows
private theorem box17503_6_gram340_run0_eq : (box17503_6_gram338_right.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a474a192a1a2517251a94182a021a091a8a985954375a154a143817451a251215075a853a851a850a89384918484a1a3814381a0818031)) = box17503_6_gram340_run0 := by decide +kernel

private def box17503_6_gram340_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram340_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a474a192a1a2517251a94182a021a091a8a985954375a154a143817451a251215075a853a851a8))).map Grid.toRows)
private def box17503_6_gram340_run8 : Option (Grid 11) := box17503_6_gram340_run8Rows.map Grid.ofRows
private theorem box17503_6_gram340_run8_eq : (box17503_6_gram340_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a474a192a1a2517251a94182a021a091a8a985954375a154a143817451a251215075a853a851a8)) = box17503_6_gram340_run8 := by decide +kernel

private def box17503_6_gram340_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram340_run8.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a474a192a1a2517251a94182a021a091a8a985954375a1))).map Grid.toRows)
private def box17503_6_gram340_run16 : Option (Grid 11) := box17503_6_gram340_run16Rows.map Grid.ofRows
private theorem box17503_6_gram340_run16_eq : (box17503_6_gram340_run8.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a474a192a1a2517251a94182a021a091a8a985954375a1)) = box17503_6_gram340_run16 := by decide +kernel

private def box17503_6_gram340_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram340_run16.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a474a192a1a251))).map Grid.toRows)
private def box17503_6_gram340_run24 : Option (Grid 11) := box17503_6_gram340_run24Rows.map Grid.ofRows
private theorem box17503_6_gram340_run24_eq : (box17503_6_gram340_run16.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a474a192a1a251)) = box17503_6_gram340_run24 := by decide +kernel

private def box17503_6_gram340_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram340_run24.bind (run row17503Orientation.signs 1 0x21a9))).map Grid.toRows)
private def box17503_6_gram340_run32 : Option (Grid 11) := box17503_6_gram340_run32Rows.map Grid.ofRows
private theorem box17503_6_gram340_run32_eq : (box17503_6_gram340_run24.bind (run row17503Orientation.signs 1 0x21a9)) = box17503_6_gram340_run32 := by decide +kernel

private theorem box17503_6_gram340_run : box17503_6_gram338_right.bind (run row17503Orientation.signs 33 0x21a921a772969276a28597a474a192a1a2517251a94182a021a091a8a985954375a154a143817451a251215075a853a851a850a89384918484a1a3814381a0818031) = box17503_6_gram340_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x21a921a772969276a28597a474a192a1a2517251a94182a021a091a8a985954375a154a143817451a251215075a853a851a850a89384918484a1a3814381a0818031 box17503_6_gram340_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x21a921a772969276a28597a474a192a1a2517251a94182a021a091a8a985954375a154a143817451a251215075a853a851a8 box17503_6_gram340_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x21a921a772969276a28597a474a192a1a2517251a94182a021a091a8a985954375a1 box17503_6_gram340_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x21a921a772969276a28597a474a192a1a251 box17503_6_gram340_run24_eq (box17503_6_gram340_run32_eq))))

def box17503_6_gram340 : Tree 11 := .close 33 0x21a921a772969276a28597a474a192a1a2517251a94182a021a091a8a985954375a154a143817451a251215075a853a851a850a89384918484a1a3814381a0818031
private theorem box17503_6_gram340_checked : box17503_6_gram340.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram338_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram340_run (by decide +kernel)

def box17503_6_gram338 : Tree 11 := .split 5 0x54a151a8a08384a1a381 1 8 (184904952186484) box17503_6_gram339 box17503_6_gram340
private theorem box17503_6_gram338_checked : box17503_6_gram338.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram337_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram338_run box17503_6_gram338_left_eq box17503_6_gram338_right_eq box17503_6_gram339_checked box17503_6_gram340_checked

private def box17503_6_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram337_right.bind (run row17503Orientation.signs 8 0xa08797a49183708387a174a1745187a575a154a1a25151a8))).map Grid.toRows)
private def box17503_6_gram341_run0 : Option (Grid 11) := box17503_6_gram341_run0Rows.map Grid.ofRows
private theorem box17503_6_gram341_run0_eq : (box17503_6_gram337_right.bind (run row17503Orientation.signs 8 0xa08797a49183708387a174a1745187a575a154a1a25151a8)) = box17503_6_gram341_run0 := by decide +kernel

private def box17503_6_gram341_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram341_run0.bind (run row17503Orientation.signs 4 0xa08797a491837083))).map Grid.toRows)
private def box17503_6_gram341_run8 : Option (Grid 11) := box17503_6_gram341_run8Rows.map Grid.ofRows
private theorem box17503_6_gram341_run8_eq : (box17503_6_gram341_run0.bind (run row17503Orientation.signs 4 0xa08797a491837083)) = box17503_6_gram341_run8 := by decide +kernel

private theorem box17503_6_gram341_run : box17503_6_gram337_right.bind (run row17503Orientation.signs 12 0xa08797a49183708387a174a1745187a575a154a1a25151a8) = box17503_6_gram341_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa08797a49183708387a174a1745187a575a154a1a25151a8 box17503_6_gram341_run0_eq (box17503_6_gram341_run8_eq)

private def box17503_6_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram341_run8 0 0 1 8 (184904952186484) false).map Grid.toRows)
private def box17503_6_gram341_left : Option (Grid 11) := box17503_6_gram341_leftRows.map Grid.ofRows
private theorem box17503_6_gram341_left_eq : splitChild? row17503Orientation.signs box17503_6_gram341_run8 0 0 1 8 (184904952186484) false = box17503_6_gram341_left := by decide +kernel

private def box17503_6_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram341_run8 0 0 1 8 (184904952186484) true).map Grid.toRows)
private def box17503_6_gram341_right : Option (Grid 11) := box17503_6_gram341_rightRows.map Grid.ofRows
private theorem box17503_6_gram341_right_eq : splitChild? row17503Orientation.signs box17503_6_gram341_run8 0 0 1 8 (184904952186484) true = box17503_6_gram341_right := by decide +kernel

private def box17503_6_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram341_left.bind (run row17503Orientation.signs 8 0x927692857285954397a175a154a1a98197819381438182a053a851a89184918387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_6_gram342_run0 : Option (Grid 11) := box17503_6_gram342_run0Rows.map Grid.ofRows
private theorem box17503_6_gram342_run0_eq : (box17503_6_gram341_left.bind (run row17503Orientation.signs 8 0x927692857285954397a175a154a1a98197819381438182a053a851a89184918387a184a1a3819381a0818031)) = box17503_6_gram342_run0 := by decide +kernel

private def box17503_6_gram342_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram342_run0.bind (run row17503Orientation.signs 8 0x927692857285954397a175a154a1a98197819381438182a053a851a8))).map Grid.toRows)
private def box17503_6_gram342_run8 : Option (Grid 11) := box17503_6_gram342_run8Rows.map Grid.ofRows
private theorem box17503_6_gram342_run8_eq : (box17503_6_gram342_run0.bind (run row17503Orientation.signs 8 0x927692857285954397a175a154a1a98197819381438182a053a851a8)) = box17503_6_gram342_run8 := by decide +kernel

private def box17503_6_gram342_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram342_run8.bind (run row17503Orientation.signs 6 0x927692857285954397a175a1))).map Grid.toRows)
private def box17503_6_gram342_run16 : Option (Grid 11) := box17503_6_gram342_run16Rows.map Grid.ofRows
private theorem box17503_6_gram342_run16_eq : (box17503_6_gram342_run8.bind (run row17503Orientation.signs 6 0x927692857285954397a175a1)) = box17503_6_gram342_run16 := by decide +kernel

private theorem box17503_6_gram342_run : box17503_6_gram341_left.bind (run row17503Orientation.signs 22 0x927692857285954397a175a154a1a98197819381438182a053a851a89184918387a184a1a3819381a0818031) = box17503_6_gram342_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x927692857285954397a175a154a1a98197819381438182a053a851a89184918387a184a1a3819381a0818031 box17503_6_gram342_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x927692857285954397a175a154a1a98197819381438182a053a851a8 box17503_6_gram342_run8_eq (box17503_6_gram342_run16_eq))

def box17503_6_gram342 : Tree 11 := .close 22 0x927692857285954397a175a154a1a98197819381438182a053a851a89184918387a184a1a3819381a0818031
private theorem box17503_6_gram342_checked : box17503_6_gram342.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram341_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram342_run (by decide +kernel)

private def box17503_6_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram341_right.bind (run row17503Orientation.signs 8 0xa21021a99276a28597a17251a94182a021a091a851a8918484a1a0818031))).map Grid.toRows)
private def box17503_6_gram343_run0 : Option (Grid 11) := box17503_6_gram343_run0Rows.map Grid.ofRows
private theorem box17503_6_gram343_run0_eq : (box17503_6_gram341_right.bind (run row17503Orientation.signs 8 0xa21021a99276a28597a17251a94182a021a091a851a8918484a1a0818031)) = box17503_6_gram343_run0 := by decide +kernel

private def box17503_6_gram343_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram343_run0.bind (run row17503Orientation.signs 7 0xa21021a99276a28597a17251a941))).map Grid.toRows)
private def box17503_6_gram343_run8 : Option (Grid 11) := box17503_6_gram343_run8Rows.map Grid.ofRows
private theorem box17503_6_gram343_run8_eq : (box17503_6_gram343_run0.bind (run row17503Orientation.signs 7 0xa21021a99276a28597a17251a941)) = box17503_6_gram343_run8 := by decide +kernel

private theorem box17503_6_gram343_run : box17503_6_gram341_right.bind (run row17503Orientation.signs 15 0xa21021a99276a28597a17251a94182a021a091a851a8918484a1a0818031) = box17503_6_gram343_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa21021a99276a28597a17251a94182a021a091a851a8918484a1a0818031 box17503_6_gram343_run0_eq (box17503_6_gram343_run8_eq)

def box17503_6_gram343 : Tree 11 := .close 15 0xa21021a99276a28597a17251a94182a021a091a851a8918484a1a0818031
private theorem box17503_6_gram343_checked : box17503_6_gram343.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram341_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram343_run (by decide +kernel)

def box17503_6_gram341 : Tree 11 := .split 12 0xa08797a49183708387a174a1745187a575a154a1a25151a8 1 8 (184904952186484) box17503_6_gram342 box17503_6_gram343
private theorem box17503_6_gram341_checked : box17503_6_gram341.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram337_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram341_run box17503_6_gram341_left_eq box17503_6_gram341_right_eq box17503_6_gram342_checked box17503_6_gram343_checked

def box17503_6_gram337 : Tree 11 := .split 1 0x51a4 8 10 (-82749342637074) box17503_6_gram338 box17503_6_gram341
private theorem box17503_6_gram337_checked : box17503_6_gram337.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram331_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram337_run box17503_6_gram337_left_eq box17503_6_gram337_right_eq box17503_6_gram338_checked box17503_6_gram341_checked

def box17503_6_gram331 : Tree 11 := .split 2 0x84318031 1 10 (82749342637072) box17503_6_gram332 box17503_6_gram337
private theorem box17503_6_gram331_checked : box17503_6_gram331.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram329_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram331_run box17503_6_gram331_left_eq box17503_6_gram331_right_eq box17503_6_gram332_checked box17503_6_gram337_checked

def box17503_6_gram329 : Tree 11 := .split 0 0x0 1 8 (172583114980650) box17503_6_gram330 box17503_6_gram331
private theorem box17503_6_gram329_checked : box17503_6_gram329.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram328_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram329_run box17503_6_gram329_left_eq box17503_6_gram329_right_eq box17503_6_gram330_checked box17503_6_gram331_checked

private theorem box17503_6_gram344_run : box17503_6_gram328_right.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram328_right :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram328_right

private def box17503_6_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram328_right 0 0 1 8 (172583114980650) false).map Grid.toRows)
private def box17503_6_gram344_left : Option (Grid 11) := box17503_6_gram344_leftRows.map Grid.ofRows
private theorem box17503_6_gram344_left_eq : splitChild? row17503Orientation.signs box17503_6_gram328_right 0 0 1 8 (172583114980650) false = box17503_6_gram344_left := by decide +kernel

private def box17503_6_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram328_right 0 0 1 8 (172583114980650) true).map Grid.toRows)
private def box17503_6_gram344_right : Option (Grid 11) := box17503_6_gram344_rightRows.map Grid.ofRows
private theorem box17503_6_gram344_right_eq : splitChild? row17503Orientation.signs box17503_6_gram328_right 0 0 1 8 (172583114980650) true = box17503_6_gram344_right := by decide +kernel

private def box17503_6_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram344_left.bind (run row17503Orientation.signs 8 0x905292a190a150a1a2519041a92150212130321021a9518792769184a97475a174a140a197817481a251725184a075a871a851a85187a0879183718387a19381a0814081403175a8918487a3a08384a1a38143818031))).map Grid.toRows)
private def box17503_6_gram345_run0 : Option (Grid 11) := box17503_6_gram345_run0Rows.map Grid.ofRows
private theorem box17503_6_gram345_run0_eq : (box17503_6_gram344_left.bind (run row17503Orientation.signs 8 0x905292a190a150a1a2519041a92150212130321021a9518792769184a97475a174a140a197817481a251725184a075a871a851a85187a0879183718387a19381a0814081403175a8918487a3a08384a1a38143818031)) = box17503_6_gram345_run0 := by decide +kernel

private def box17503_6_gram345_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram345_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a2519041a92150212130321021a9518792769184a97475a174a140a197817481a251725184a075a871a851a85187a0879183718387a19381a08140814031))).map Grid.toRows)
private def box17503_6_gram345_run8 : Option (Grid 11) := box17503_6_gram345_run8Rows.map Grid.ofRows
private theorem box17503_6_gram345_run8_eq : (box17503_6_gram345_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a2519041a92150212130321021a9518792769184a97475a174a140a197817481a251725184a075a871a851a85187a0879183718387a19381a08140814031)) = box17503_6_gram345_run8 := by decide +kernel

private def box17503_6_gram345_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram345_run8.bind (run row17503Orientation.signs 8 0x905292a190a150a1a2519041a92150212130321021a9518792769184a97475a174a140a197817481a251725184a075a871a851a85187))).map Grid.toRows)
private def box17503_6_gram345_run16 : Option (Grid 11) := box17503_6_gram345_run16Rows.map Grid.ofRows
private theorem box17503_6_gram345_run16_eq : (box17503_6_gram345_run8.bind (run row17503Orientation.signs 8 0x905292a190a150a1a2519041a92150212130321021a9518792769184a97475a174a140a197817481a251725184a075a871a851a85187)) = box17503_6_gram345_run16 := by decide +kernel

private def box17503_6_gram345_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram345_run16.bind (run row17503Orientation.signs 8 0x905292a190a150a1a2519041a92150212130321021a9518792769184a97475a174a140a19781))).map Grid.toRows)
private def box17503_6_gram345_run24 : Option (Grid 11) := box17503_6_gram345_run24Rows.map Grid.ofRows
private theorem box17503_6_gram345_run24_eq : (box17503_6_gram345_run16.bind (run row17503Orientation.signs 8 0x905292a190a150a1a2519041a92150212130321021a9518792769184a97475a174a140a19781)) = box17503_6_gram345_run24 := by decide +kernel

private def box17503_6_gram345_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram345_run24.bind (run row17503Orientation.signs 8 0x905292a190a150a1a2519041a92150212130321021a9))).map Grid.toRows)
private def box17503_6_gram345_run32 : Option (Grid 11) := box17503_6_gram345_run32Rows.map Grid.ofRows
private theorem box17503_6_gram345_run32_eq : (box17503_6_gram345_run24.bind (run row17503Orientation.signs 8 0x905292a190a150a1a2519041a92150212130321021a9)) = box17503_6_gram345_run32 := by decide +kernel

private def box17503_6_gram345_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram345_run32.bind (run row17503Orientation.signs 3 0x905292a190a1))).map Grid.toRows)
private def box17503_6_gram345_run40 : Option (Grid 11) := box17503_6_gram345_run40Rows.map Grid.ofRows
private theorem box17503_6_gram345_run40_eq : (box17503_6_gram345_run32.bind (run row17503Orientation.signs 3 0x905292a190a1)) = box17503_6_gram345_run40 := by decide +kernel

private theorem box17503_6_gram345_run : box17503_6_gram344_left.bind (run row17503Orientation.signs 43 0x905292a190a150a1a2519041a92150212130321021a9518792769184a97475a174a140a197817481a251725184a075a871a851a85187a0879183718387a19381a0814081403175a8918487a3a08384a1a38143818031) = box17503_6_gram345_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x905292a190a150a1a2519041a92150212130321021a9518792769184a97475a174a140a197817481a251725184a075a871a851a85187a0879183718387a19381a0814081403175a8918487a3a08384a1a38143818031 box17503_6_gram345_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x905292a190a150a1a2519041a92150212130321021a9518792769184a97475a174a140a197817481a251725184a075a871a851a85187a0879183718387a19381a08140814031 box17503_6_gram345_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x905292a190a150a1a2519041a92150212130321021a9518792769184a97475a174a140a197817481a251725184a075a871a851a85187 box17503_6_gram345_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x905292a190a150a1a2519041a92150212130321021a9518792769184a97475a174a140a19781 box17503_6_gram345_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x905292a190a150a1a2519041a92150212130321021a9 box17503_6_gram345_run32_eq (box17503_6_gram345_run40_eq)))))

def box17503_6_gram345 : Tree 11 := .close 43 0x905292a190a150a1a2519041a92150212130321021a9518792769184a97475a174a140a197817481a251725184a075a871a851a85187a0879183718387a19381a0814081403175a8918487a3a08384a1a38143818031
private theorem box17503_6_gram345_checked : box17503_6_gram345.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram344_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram345_run (by decide +kernel)

private def box17503_6_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram344_right.bind (run row17503Orientation.signs 4 0xa083a38184318031))).map Grid.toRows)
private def box17503_6_gram346_run0 : Option (Grid 11) := box17503_6_gram346_run0Rows.map Grid.ofRows
private theorem box17503_6_gram346_run0_eq : (box17503_6_gram344_right.bind (run row17503Orientation.signs 4 0xa083a38184318031)) = box17503_6_gram346_run0 := by decide +kernel

private theorem box17503_6_gram346_run : box17503_6_gram344_right.bind (run row17503Orientation.signs 4 0xa083a38184318031) = box17503_6_gram346_run0 :=
  box17503_6_gram346_run0_eq

private def box17503_6_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram346_run0 0 0 1 10 (82749342637072) false).map Grid.toRows)
private def box17503_6_gram346_left : Option (Grid 11) := box17503_6_gram346_leftRows.map Grid.ofRows
private theorem box17503_6_gram346_left_eq : splitChild? row17503Orientation.signs box17503_6_gram346_run0 0 0 1 10 (82749342637072) false = box17503_6_gram346_left := by decide +kernel

private def box17503_6_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram346_run0 0 0 1 10 (82749342637072) true).map Grid.toRows)
private def box17503_6_gram346_right : Option (Grid 11) := box17503_6_gram346_rightRows.map Grid.ofRows
private theorem box17503_6_gram346_right_eq : splitChild? row17503Orientation.signs box17503_6_gram346_run0 0 0 1 10 (82749342637072) true = box17503_6_gram346_right := by decide +kernel

private def box17503_6_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram346_left.bind (run row17503Orientation.signs 8 0xa21021a992767285a974976275a192a1a251725182a021a05187927672859184a974918375a19381a25182a021a0518797a4918375a174a17451a25175a871a851a884a75187a08787a175a154a175a851a887a384a1a381a081))).map Grid.toRows)
private def box17503_6_gram347_run0 : Option (Grid 11) := box17503_6_gram347_run0Rows.map Grid.ofRows
private theorem box17503_6_gram347_run0_eq : (box17503_6_gram346_left.bind (run row17503Orientation.signs 8 0xa21021a992767285a974976275a192a1a251725182a021a05187927672859184a974918375a19381a25182a021a0518797a4918375a174a17451a25175a871a851a884a75187a08787a175a154a175a851a887a384a1a381a081)) = box17503_6_gram347_run0 := by decide +kernel

private def box17503_6_gram347_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram347_run0.bind (run row17503Orientation.signs 8 0xa21021a992767285a974976275a192a1a251725182a021a05187927672859184a974918375a19381a25182a021a0518797a4918375a174a17451a25175a871a851a884a75187a08787a1))).map Grid.toRows)
private def box17503_6_gram347_run8 : Option (Grid 11) := box17503_6_gram347_run8Rows.map Grid.ofRows
private theorem box17503_6_gram347_run8_eq : (box17503_6_gram347_run0.bind (run row17503Orientation.signs 8 0xa21021a992767285a974976275a192a1a251725182a021a05187927672859184a974918375a19381a25182a021a0518797a4918375a174a17451a25175a871a851a884a75187a08787a1)) = box17503_6_gram347_run8 := by decide +kernel

private def box17503_6_gram347_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram347_run8.bind (run row17503Orientation.signs 8 0xa21021a992767285a974976275a192a1a251725182a021a05187927672859184a974918375a19381a25182a021a0518797a4918375a174a17451))).map Grid.toRows)
private def box17503_6_gram347_run16 : Option (Grid 11) := box17503_6_gram347_run16Rows.map Grid.ofRows
private theorem box17503_6_gram347_run16_eq : (box17503_6_gram347_run8.bind (run row17503Orientation.signs 8 0xa21021a992767285a974976275a192a1a251725182a021a05187927672859184a974918375a19381a25182a021a0518797a4918375a174a17451)) = box17503_6_gram347_run16 := by decide +kernel

private def box17503_6_gram347_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram347_run16.bind (run row17503Orientation.signs 8 0xa21021a992767285a974976275a192a1a251725182a021a05187927672859184a974918375a19381a251))).map Grid.toRows)
private def box17503_6_gram347_run24 : Option (Grid 11) := box17503_6_gram347_run24Rows.map Grid.ofRows
private theorem box17503_6_gram347_run24_eq : (box17503_6_gram347_run16.bind (run row17503Orientation.signs 8 0xa21021a992767285a974976275a192a1a251725182a021a05187927672859184a974918375a19381a251)) = box17503_6_gram347_run24 := by decide +kernel

private def box17503_6_gram347_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram347_run24.bind (run row17503Orientation.signs 8 0xa21021a992767285a974976275a192a1a251725182a021a05187))).map Grid.toRows)
private def box17503_6_gram347_run32 : Option (Grid 11) := box17503_6_gram347_run32Rows.map Grid.ofRows
private theorem box17503_6_gram347_run32_eq : (box17503_6_gram347_run24.bind (run row17503Orientation.signs 8 0xa21021a992767285a974976275a192a1a251725182a021a05187)) = box17503_6_gram347_run32 := by decide +kernel

private def box17503_6_gram347_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram347_run32.bind (run row17503Orientation.signs 5 0xa21021a992767285a974))).map Grid.toRows)
private def box17503_6_gram347_run40 : Option (Grid 11) := box17503_6_gram347_run40Rows.map Grid.ofRows
private theorem box17503_6_gram347_run40_eq : (box17503_6_gram347_run32.bind (run row17503Orientation.signs 5 0xa21021a992767285a974)) = box17503_6_gram347_run40 := by decide +kernel

private theorem box17503_6_gram347_run : box17503_6_gram346_left.bind (run row17503Orientation.signs 45 0xa21021a992767285a974976275a192a1a251725182a021a05187927672859184a974918375a19381a25182a021a0518797a4918375a174a17451a25175a871a851a884a75187a08787a175a154a175a851a887a384a1a381a081) = box17503_6_gram347_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0xa21021a992767285a974976275a192a1a251725182a021a05187927672859184a974918375a19381a25182a021a0518797a4918375a174a17451a25175a871a851a884a75187a08787a175a154a175a851a887a384a1a381a081 box17503_6_gram347_run0_eq (run_from_eq row17503Orientation.signs 8 29 0xa21021a992767285a974976275a192a1a251725182a021a05187927672859184a974918375a19381a25182a021a0518797a4918375a174a17451a25175a871a851a884a75187a08787a1 box17503_6_gram347_run8_eq (run_from_eq row17503Orientation.signs 8 21 0xa21021a992767285a974976275a192a1a251725182a021a05187927672859184a974918375a19381a25182a021a0518797a4918375a174a17451 box17503_6_gram347_run16_eq (run_from_eq row17503Orientation.signs 8 13 0xa21021a992767285a974976275a192a1a251725182a021a05187927672859184a974918375a19381a251 box17503_6_gram347_run24_eq (run_from_eq row17503Orientation.signs 8 5 0xa21021a992767285a974976275a192a1a251725182a021a05187 box17503_6_gram347_run32_eq (box17503_6_gram347_run40_eq)))))

def box17503_6_gram347 : Tree 11 := .close 45 0xa21021a992767285a974976275a192a1a251725182a021a05187927672859184a974918375a19381a25182a021a0518797a4918375a174a17451a25175a871a851a884a75187a08787a175a154a175a851a887a384a1a381a081
private theorem box17503_6_gram347_checked : box17503_6_gram347.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram346_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram347_run (by decide +kernel)

private def box17503_6_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram346_right.bind (run row17503Orientation.signs 8 0x918393819183938191839381918375a154a175a851a891a451a487a3a371))).map Grid.toRows)
private def box17503_6_gram348_run0 : Option (Grid 11) := box17503_6_gram348_run0Rows.map Grid.ofRows
private theorem box17503_6_gram348_run0_eq : (box17503_6_gram346_right.bind (run row17503Orientation.signs 8 0x918393819183938191839381918375a154a175a851a891a451a487a3a371)) = box17503_6_gram348_run0 := by decide +kernel

private def box17503_6_gram348_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram348_run0.bind (run row17503Orientation.signs 7 0x9183938191839381918393819183))).map Grid.toRows)
private def box17503_6_gram348_run8 : Option (Grid 11) := box17503_6_gram348_run8Rows.map Grid.ofRows
private theorem box17503_6_gram348_run8_eq : (box17503_6_gram348_run0.bind (run row17503Orientation.signs 7 0x9183938191839381918393819183)) = box17503_6_gram348_run8 := by decide +kernel

private theorem box17503_6_gram348_run : box17503_6_gram346_right.bind (run row17503Orientation.signs 15 0x918393819183938191839381918375a154a175a851a891a451a487a3a371) = box17503_6_gram348_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x918393819183938191839381918375a154a175a851a891a451a487a3a371 box17503_6_gram348_run0_eq (box17503_6_gram348_run8_eq)

private def box17503_6_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram348_run8 0 0 8 10 (-57309910024797) false).map Grid.toRows)
private def box17503_6_gram348_left : Option (Grid 11) := box17503_6_gram348_leftRows.map Grid.ofRows
private theorem box17503_6_gram348_left_eq : splitChild? row17503Orientation.signs box17503_6_gram348_run8 0 0 8 10 (-57309910024797) false = box17503_6_gram348_left := by decide +kernel

private def box17503_6_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram348_run8 0 0 8 10 (-57309910024797) true).map Grid.toRows)
private def box17503_6_gram348_right : Option (Grid 11) := box17503_6_gram348_rightRows.map Grid.ofRows
private theorem box17503_6_gram348_right_eq : splitChild? row17503Orientation.signs box17503_6_gram348_run8 0 0 8 10 (-57309910024797) true = box17503_6_gram348_right := by decide +kernel

private def box17503_6_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram348_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a94195419031a28591a282a021a09276a2859381725182a021a0a285a97482a0a28597a474a182a0a087508771a487a175a174a154a17451a25151a8918487a384a140a1a381a081))).map Grid.toRows)
private def box17503_6_gram349_run0 : Option (Grid 11) := box17503_6_gram349_run0Rows.map Grid.ofRows
private theorem box17503_6_gram349_run0_eq : (box17503_6_gram348_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a94195419031a28591a282a021a09276a2859381725182a021a0a285a97482a0a28597a474a182a0a087508771a487a175a174a154a17451a25151a8918487a384a140a1a381a081)) = box17503_6_gram349_run0 := by decide +kernel

private def box17503_6_gram349_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram349_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a94195419031a28591a282a021a09276a2859381725182a021a0a285a97482a0a28597a474a182a0a087508771a487a175a174a154a17451))).map Grid.toRows)
private def box17503_6_gram349_run8 : Option (Grid 11) := box17503_6_gram349_run8Rows.map Grid.ofRows
private theorem box17503_6_gram349_run8_eq : (box17503_6_gram349_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a94195419031a28591a282a021a09276a2859381725182a021a0a285a97482a0a28597a474a182a0a087508771a487a175a174a154a17451)) = box17503_6_gram349_run8 := by decide +kernel

private def box17503_6_gram349_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram349_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a94195419031a28591a282a021a09276a2859381725182a021a0a285a97482a0a28597a474a182a0))).map Grid.toRows)
private def box17503_6_gram349_run16 : Option (Grid 11) := box17503_6_gram349_run16Rows.map Grid.ofRows
private theorem box17503_6_gram349_run16_eq : (box17503_6_gram349_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a94195419031a28591a282a021a09276a2859381725182a021a0a285a97482a0a28597a474a182a0)) = box17503_6_gram349_run16 := by decide +kernel

private def box17503_6_gram349_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram349_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a1a94195419031a28591a282a021a09276a2859381725182a0))).map Grid.toRows)
private def box17503_6_gram349_run24 : Option (Grid 11) := box17503_6_gram349_run24Rows.map Grid.ofRows
private theorem box17503_6_gram349_run24_eq : (box17503_6_gram349_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a1a94195419031a28591a282a021a09276a2859381725182a0)) = box17503_6_gram349_run24 := by decide +kernel

private def box17503_6_gram349_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram349_run24.bind (run row17503Orientation.signs 8 0x809490a2905292a1a94195419031a285))).map Grid.toRows)
private def box17503_6_gram349_run32 : Option (Grid 11) := box17503_6_gram349_run32Rows.map Grid.ofRows
private theorem box17503_6_gram349_run32_eq : (box17503_6_gram349_run24.bind (run row17503Orientation.signs 8 0x809490a2905292a1a94195419031a285)) = box17503_6_gram349_run32 := by decide +kernel

private theorem box17503_6_gram349_run : box17503_6_gram348_left.bind (run row17503Orientation.signs 40 0x809490a2905292a1a94195419031a28591a282a021a09276a2859381725182a021a0a285a97482a0a28597a474a182a0a087508771a487a175a174a154a17451a25151a8918487a384a140a1a381a081) = box17503_6_gram349_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x809490a2905292a1a94195419031a28591a282a021a09276a2859381725182a021a0a285a97482a0a28597a474a182a0a087508771a487a175a174a154a17451a25151a8918487a384a140a1a381a081 box17503_6_gram349_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x809490a2905292a1a94195419031a28591a282a021a09276a2859381725182a021a0a285a97482a0a28597a474a182a0a087508771a487a175a174a154a17451 box17503_6_gram349_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x809490a2905292a1a94195419031a28591a282a021a09276a2859381725182a021a0a285a97482a0a28597a474a182a0 box17503_6_gram349_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x809490a2905292a1a94195419031a28591a282a021a09276a2859381725182a0 box17503_6_gram349_run24_eq (box17503_6_gram349_run32_eq))))

def box17503_6_gram349 : Tree 11 := .close 40 0x809490a2905292a1a94195419031a28591a282a021a09276a2859381725182a021a0a285a97482a0a28597a474a182a0a087508771a487a175a174a154a17451a25151a8918487a384a140a1a381a081
private theorem box17503_6_gram349_checked : box17503_6_gram349.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram348_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram349_run (by decide +kernel)

private def box17503_6_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram348_right.bind (run row17503Orientation.signs 8 0xa941a92121a021a99276a2857285a97491a2976292a19781a251725182a021a09276a28572859184a974918374a19781938182a075a871a884a7a0879183708387a175a193817451a25151a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_6_gram350_run0 : Option (Grid 11) := box17503_6_gram350_run0Rows.map Grid.ofRows
private theorem box17503_6_gram350_run0_eq : (box17503_6_gram348_right.bind (run row17503Orientation.signs 8 0xa941a92121a021a99276a2857285a97491a2976292a19781a251725182a021a09276a28572859184a974918374a19781938182a075a871a884a7a0879183708387a175a193817451a25151a8918487a384a1a381a081)) = box17503_6_gram350_run0 := by decide +kernel

private def box17503_6_gram350_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram350_run0.bind (run row17503Orientation.signs 8 0xa941a92121a021a99276a2857285a97491a2976292a19781a251725182a021a09276a28572859184a974918374a19781938182a075a871a884a7a0879183708387a175a19381))).map Grid.toRows)
private def box17503_6_gram350_run8 : Option (Grid 11) := box17503_6_gram350_run8Rows.map Grid.ofRows
private theorem box17503_6_gram350_run8_eq : (box17503_6_gram350_run0.bind (run row17503Orientation.signs 8 0xa941a92121a021a99276a2857285a97491a2976292a19781a251725182a021a09276a28572859184a974918374a19781938182a075a871a884a7a0879183708387a175a19381)) = box17503_6_gram350_run8 := by decide +kernel

private def box17503_6_gram350_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram350_run8.bind (run row17503Orientation.signs 8 0xa941a92121a021a99276a2857285a97491a2976292a19781a251725182a021a09276a28572859184a974918374a19781938182a075a8))).map Grid.toRows)
private def box17503_6_gram350_run16 : Option (Grid 11) := box17503_6_gram350_run16Rows.map Grid.ofRows
private theorem box17503_6_gram350_run16_eq : (box17503_6_gram350_run8.bind (run row17503Orientation.signs 8 0xa941a92121a021a99276a2857285a97491a2976292a19781a251725182a021a09276a28572859184a974918374a19781938182a075a8)) = box17503_6_gram350_run16 := by decide +kernel

private def box17503_6_gram350_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram350_run16.bind (run row17503Orientation.signs 8 0xa941a92121a021a99276a2857285a97491a2976292a19781a251725182a021a09276a2857285))).map Grid.toRows)
private def box17503_6_gram350_run24 : Option (Grid 11) := box17503_6_gram350_run24Rows.map Grid.ofRows
private theorem box17503_6_gram350_run24_eq : (box17503_6_gram350_run16.bind (run row17503Orientation.signs 8 0xa941a92121a021a99276a2857285a97491a2976292a19781a251725182a021a09276a2857285)) = box17503_6_gram350_run24 := by decide +kernel

private def box17503_6_gram350_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram350_run24.bind (run row17503Orientation.signs 8 0xa941a92121a021a99276a2857285a97491a2976292a1))).map Grid.toRows)
private def box17503_6_gram350_run32 : Option (Grid 11) := box17503_6_gram350_run32Rows.map Grid.ofRows
private theorem box17503_6_gram350_run32_eq : (box17503_6_gram350_run24.bind (run row17503Orientation.signs 8 0xa941a92121a021a99276a2857285a97491a2976292a1)) = box17503_6_gram350_run32 := by decide +kernel

private def box17503_6_gram350_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram350_run32.bind (run row17503Orientation.signs 3 0xa941a92121a0))).map Grid.toRows)
private def box17503_6_gram350_run40 : Option (Grid 11) := box17503_6_gram350_run40Rows.map Grid.ofRows
private theorem box17503_6_gram350_run40_eq : (box17503_6_gram350_run32.bind (run row17503Orientation.signs 3 0xa941a92121a0)) = box17503_6_gram350_run40 := by decide +kernel

private theorem box17503_6_gram350_run : box17503_6_gram348_right.bind (run row17503Orientation.signs 43 0xa941a92121a021a99276a2857285a97491a2976292a19781a251725182a021a09276a28572859184a974918374a19781938182a075a871a884a7a0879183708387a175a193817451a25151a8918487a384a1a381a081) = box17503_6_gram350_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0xa941a92121a021a99276a2857285a97491a2976292a19781a251725182a021a09276a28572859184a974918374a19781938182a075a871a884a7a0879183708387a175a193817451a25151a8918487a384a1a381a081 box17503_6_gram350_run0_eq (run_from_eq row17503Orientation.signs 8 27 0xa941a92121a021a99276a2857285a97491a2976292a19781a251725182a021a09276a28572859184a974918374a19781938182a075a871a884a7a0879183708387a175a19381 box17503_6_gram350_run8_eq (run_from_eq row17503Orientation.signs 8 19 0xa941a92121a021a99276a2857285a97491a2976292a19781a251725182a021a09276a28572859184a974918374a19781938182a075a8 box17503_6_gram350_run16_eq (run_from_eq row17503Orientation.signs 8 11 0xa941a92121a021a99276a2857285a97491a2976292a19781a251725182a021a09276a2857285 box17503_6_gram350_run24_eq (run_from_eq row17503Orientation.signs 8 3 0xa941a92121a021a99276a2857285a97491a2976292a1 box17503_6_gram350_run32_eq (box17503_6_gram350_run40_eq)))))

def box17503_6_gram350 : Tree 11 := .close 43 0xa941a92121a021a99276a2857285a97491a2976292a19781a251725182a021a09276a28572859184a974918374a19781938182a075a871a884a7a0879183708387a175a193817451a25151a8918487a384a1a381a081
private theorem box17503_6_gram350_checked : box17503_6_gram350.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram348_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram350_run (by decide +kernel)

def box17503_6_gram348 : Tree 11 := .split 15 0x918393819183938191839381918375a154a175a851a891a451a487a3a371 8 10 (-57309910024797) box17503_6_gram349 box17503_6_gram350
private theorem box17503_6_gram348_checked : box17503_6_gram348.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram346_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram348_run box17503_6_gram348_left_eq box17503_6_gram348_right_eq box17503_6_gram349_checked box17503_6_gram350_checked

def box17503_6_gram346 : Tree 11 := .split 4 0xa083a38184318031 1 10 (82749342637072) box17503_6_gram347 box17503_6_gram348
private theorem box17503_6_gram346_checked : box17503_6_gram346.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram344_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram346_run box17503_6_gram346_left_eq box17503_6_gram346_right_eq box17503_6_gram347_checked box17503_6_gram348_checked

def box17503_6_gram344 : Tree 11 := .split 0 0x0 1 8 (172583114980650) box17503_6_gram345 box17503_6_gram346
private theorem box17503_6_gram344_checked : box17503_6_gram344.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram328_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram344_run box17503_6_gram344_left_eq box17503_6_gram344_right_eq box17503_6_gram345_checked box17503_6_gram346_checked

def box17503_6_gram328 : Tree 11 := .split 2 0x51a4a371 8 10 (-70029626330935) box17503_6_gram329 box17503_6_gram344
private theorem box17503_6_gram328_checked : box17503_6_gram328.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram316_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram328_run box17503_6_gram328_left_eq box17503_6_gram328_right_eq box17503_6_gram329_checked box17503_6_gram344_checked

def box17503_6_gram316 : Tree 11 := .split 1 0x8431 1 10 (70029626330934) box17503_6_gram317 box17503_6_gram328
private theorem box17503_6_gram316_checked : box17503_6_gram316.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram304_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram316_run box17503_6_gram316_left_eq box17503_6_gram316_right_eq box17503_6_gram317_checked box17503_6_gram328_checked

def box17503_6_gram304 : Tree 11 := .split 0 0x0 1 8 (147939440568982) box17503_6_gram305 box17503_6_gram316
theorem box17503_6_gram304_checked : box17503_6_gram304.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram296_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram304_run box17503_6_gram304_left_eq box17503_6_gram304_right_eq box17503_6_gram305_checked box17503_6_gram316_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
