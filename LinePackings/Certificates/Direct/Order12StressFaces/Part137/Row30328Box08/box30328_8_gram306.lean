module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box08.Bounds

/-! # Gram checks for row 30328 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_8_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram244_right.bind (run row30328Orientation.signs 4 0x72a6a6b765a7ba75))).map Grid.toRows)
private def box30328_8_gram306_run0 : Option (Grid 12) := box30328_8_gram306_run0Rows.map Grid.ofRows
private theorem box30328_8_gram306_run0_eq : (box30328_8_gram244_right.bind (run row30328Orientation.signs 4 0x72a6a6b765a7ba75)) = box30328_8_gram306_run0 := by decide +kernel

private theorem box30328_8_gram306_run : box30328_8_gram244_right.bind (run row30328Orientation.signs 4 0x72a6a6b765a7ba75) = box30328_8_gram306_run0 :=
  box30328_8_gram306_run0_eq

private def box30328_8_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram306_run0 0 0 0 5 (158563993521760) false).map Grid.toRows)
private def box30328_8_gram306_left : Option (Grid 12) := box30328_8_gram306_leftRows.map Grid.ofRows
private theorem box30328_8_gram306_left_eq : splitChild? row30328Orientation.signs box30328_8_gram306_run0 0 0 0 5 (158563993521760) false = box30328_8_gram306_left := by decide +kernel

private def box30328_8_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram306_run0 0 0 0 5 (158563993521760) true).map Grid.toRows)
private def box30328_8_gram306_right : Option (Grid 12) := box30328_8_gram306_rightRows.map Grid.ofRows
private theorem box30328_8_gram306_right_eq : splitChild? row30328Orientation.signs box30328_8_gram306_run0 0 0 0 5 (158563993521760) true = box30328_8_gram306_right := by decide +kernel

private theorem box30328_8_gram307_run : box30328_8_gram306_left.bind (run row30328Orientation.signs 0 0x0) = box30328_8_gram306_left :=
  run_from_zero row30328Orientation.signs 0 box30328_8_gram306_left

private def box30328_8_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram306_left 0 0 0 7 (158563993521760) false).map Grid.toRows)
private def box30328_8_gram307_left : Option (Grid 12) := box30328_8_gram307_leftRows.map Grid.ofRows
private theorem box30328_8_gram307_left_eq : splitChild? row30328Orientation.signs box30328_8_gram306_left 0 0 0 7 (158563993521760) false = box30328_8_gram307_left := by decide +kernel

private def box30328_8_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram306_left 0 0 0 7 (158563993521760) true).map Grid.toRows)
private def box30328_8_gram307_right : Option (Grid 12) := box30328_8_gram307_rightRows.map Grid.ofRows
private theorem box30328_8_gram307_right_eq : splitChild? row30328Orientation.signs box30328_8_gram306_left 0 0 0 7 (158563993521760) true = box30328_8_gram307_right := by decide +kernel

private theorem box30328_8_gram308_run : box30328_8_gram307_left.bind (run row30328Orientation.signs 0 0x0) = box30328_8_gram307_left :=
  run_from_zero row30328Orientation.signs 0 box30328_8_gram307_left

private def box30328_8_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram307_left 0 0 5 7 (-74524371900864) false).map Grid.toRows)
private def box30328_8_gram308_left : Option (Grid 12) := box30328_8_gram308_leftRows.map Grid.ofRows
private theorem box30328_8_gram308_left_eq : splitChild? row30328Orientation.signs box30328_8_gram307_left 0 0 5 7 (-74524371900864) false = box30328_8_gram308_left := by decide +kernel

private def box30328_8_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram307_left 0 0 5 7 (-74524371900864) true).map Grid.toRows)
private def box30328_8_gram308_right : Option (Grid 12) := box30328_8_gram308_rightRows.map Grid.ofRows
private theorem box30328_8_gram308_right_eq : splitChild? row30328Orientation.signs box30328_8_gram307_left 0 0 5 7 (-74524371900864) true = box30328_8_gram308_right := by decide +kernel

private def box30328_8_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram308_left.bind (run row30328Orientation.signs 8 0xb2a680736052a6b765b7b3a787b5ba75))).map Grid.toRows)
private def box30328_8_gram309_run0 : Option (Grid 12) := box30328_8_gram309_run0Rows.map Grid.ofRows
private theorem box30328_8_gram309_run0_eq : (box30328_8_gram308_left.bind (run row30328Orientation.signs 8 0xb2a680736052a6b765b7b3a787b5ba75)) = box30328_8_gram309_run0 := by decide +kernel

private theorem box30328_8_gram309_run : box30328_8_gram308_left.bind (run row30328Orientation.signs 8 0xb2a680736052a6b765b7b3a787b5ba75) = box30328_8_gram309_run0 :=
  box30328_8_gram309_run0_eq

private def box30328_8_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram309_run0 0 0 0 5 (135120817922785) false).map Grid.toRows)
private def box30328_8_gram309_left : Option (Grid 12) := box30328_8_gram309_leftRows.map Grid.ofRows
private theorem box30328_8_gram309_left_eq : splitChild? row30328Orientation.signs box30328_8_gram309_run0 0 0 0 5 (135120817922785) false = box30328_8_gram309_left := by decide +kernel

private def box30328_8_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram309_run0 0 0 0 5 (135120817922785) true).map Grid.toRows)
private def box30328_8_gram309_right : Option (Grid 12) := box30328_8_gram309_rightRows.map Grid.ofRows
private theorem box30328_8_gram309_right_eq : splitChild? row30328Orientation.signs box30328_8_gram309_run0 0 0 0 5 (135120817922785) true = box30328_8_gram309_right := by decide +kernel

private def box30328_8_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram309_left.bind (run row30328Orientation.signs 19 0x8530531053b7b387805231808150873082b6b285805282508230321082b63180865081502150))).map Grid.toRows)
private def box30328_8_gram310_run0 : Option (Grid 12) := box30328_8_gram310_run0Rows.map Grid.ofRows
private theorem box30328_8_gram310_run0_eq : (box30328_8_gram309_left.bind (run row30328Orientation.signs 19 0x8530531053b7b387805231808150873082b6b285805282508230321082b63180865081502150)) = box30328_8_gram310_run0 := by decide +kernel

private theorem box30328_8_gram310_run : box30328_8_gram309_left.bind (run row30328Orientation.signs 19 0x8530531053b7b387805231808150873082b6b285805282508230321082b63180865081502150) = box30328_8_gram310_run0 :=
  box30328_8_gram310_run0_eq

def box30328_8_gram310 : Tree 12 := .close 19 0x8530531053b7b387805231808150873082b6b285805282508230321082b63180865081502150
private theorem box30328_8_gram310_checked : box30328_8_gram310.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram309_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram310_run (by decide +kernel)

private def box30328_8_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram309_right.bind (run row30328Orientation.signs 11 0x763063b8b38787308052821082b66052865081502150))).map Grid.toRows)
private def box30328_8_gram311_run0 : Option (Grid 12) := box30328_8_gram311_run0Rows.map Grid.ofRows
private theorem box30328_8_gram311_run0_eq : (box30328_8_gram309_right.bind (run row30328Orientation.signs 11 0x763063b8b38787308052821082b66052865081502150)) = box30328_8_gram311_run0 := by decide +kernel

private theorem box30328_8_gram311_run : box30328_8_gram309_right.bind (run row30328Orientation.signs 11 0x763063b8b38787308052821082b66052865081502150) = box30328_8_gram311_run0 :=
  box30328_8_gram311_run0_eq

def box30328_8_gram311 : Tree 12 := .close 11 0x763063b8b38787308052821082b66052865081502150
private theorem box30328_8_gram311_checked : box30328_8_gram311.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram309_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram311_run (by decide +kernel)

def box30328_8_gram309 : Tree 12 := .split 8 0xb2a680736052a6b765b7b3a787b5ba75 0 5 (135120817922785) box30328_8_gram310 box30328_8_gram311
private theorem box30328_8_gram309_checked : box30328_8_gram309.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram308_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram309_run box30328_8_gram309_left_eq box30328_8_gram309_right_eq box30328_8_gram310_checked box30328_8_gram311_checked

private def box30328_8_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram308_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_8_gram312_run0 : Option (Grid 12) := box30328_8_gram312_run0Rows.map Grid.ofRows
private theorem box30328_8_gram312_run0_eq : (box30328_8_gram308_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_8_gram312_run0 := by decide +kernel

private theorem box30328_8_gram312_run : box30328_8_gram308_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_8_gram312_run0 :=
  box30328_8_gram312_run0_eq

def box30328_8_gram312 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_8_gram312_checked : box30328_8_gram312.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram308_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram312_run (by decide +kernel)

def box30328_8_gram308 : Tree 12 := .split 0 0x0 5 7 (-74524371900864) box30328_8_gram309 box30328_8_gram312
private theorem box30328_8_gram308_checked : box30328_8_gram308.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram307_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram308_run box30328_8_gram308_left_eq box30328_8_gram308_right_eq box30328_8_gram309_checked box30328_8_gram312_checked

private def box30328_8_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram307_right.bind (run row30328Orientation.signs 11 0xa27332707230a32032a7a073a372327072a6a6727230))).map Grid.toRows)
private def box30328_8_gram313_run0 : Option (Grid 12) := box30328_8_gram313_run0Rows.map Grid.ofRows
private theorem box30328_8_gram313_run0_eq : (box30328_8_gram307_right.bind (run row30328Orientation.signs 11 0xa27332707230a32032a7a073a372327072a6a6727230)) = box30328_8_gram313_run0 := by decide +kernel

private theorem box30328_8_gram313_run : box30328_8_gram307_right.bind (run row30328Orientation.signs 11 0xa27332707230a32032a7a073a372327072a6a6727230) = box30328_8_gram313_run0 :=
  box30328_8_gram313_run0_eq

def box30328_8_gram313 : Tree 12 := .close 11 0xa27332707230a32032a7a073a372327072a6a6727230
private theorem box30328_8_gram313_checked : box30328_8_gram313.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram307_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram313_run (by decide +kernel)

def box30328_8_gram307 : Tree 12 := .split 0 0x0 0 7 (158563993521760) box30328_8_gram308 box30328_8_gram313
private theorem box30328_8_gram307_checked : box30328_8_gram307.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram306_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram307_run box30328_8_gram307_left_eq box30328_8_gram307_right_eq box30328_8_gram308_checked box30328_8_gram313_checked

private def box30328_8_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram306_right.bind (run row30328Orientation.signs 1 0xa052))).map Grid.toRows)
private def box30328_8_gram314_run0 : Option (Grid 12) := box30328_8_gram314_run0Rows.map Grid.ofRows
private theorem box30328_8_gram314_run0_eq : (box30328_8_gram306_right.bind (run row30328Orientation.signs 1 0xa052)) = box30328_8_gram314_run0 := by decide +kernel

private theorem box30328_8_gram314_run : box30328_8_gram306_right.bind (run row30328Orientation.signs 1 0xa052) = box30328_8_gram314_run0 :=
  box30328_8_gram314_run0_eq

private def box30328_8_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram314_run0 0 0 0 7 (158563993521760) false).map Grid.toRows)
private def box30328_8_gram314_left : Option (Grid 12) := box30328_8_gram314_leftRows.map Grid.ofRows
private theorem box30328_8_gram314_left_eq : splitChild? row30328Orientation.signs box30328_8_gram314_run0 0 0 0 7 (158563993521760) false = box30328_8_gram314_left := by decide +kernel

private def box30328_8_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram314_run0 0 0 0 7 (158563993521760) true).map Grid.toRows)
private def box30328_8_gram314_right : Option (Grid 12) := box30328_8_gram314_rightRows.map Grid.ofRows
private theorem box30328_8_gram314_right_eq : splitChild? row30328Orientation.signs box30328_8_gram314_run0 0 0 0 7 (158563993521760) true = box30328_8_gram314_right := by decide +kernel

private theorem box30328_8_gram315_run : box30328_8_gram314_left.bind (run row30328Orientation.signs 0 0x0) = box30328_8_gram314_left :=
  run_from_zero row30328Orientation.signs 0 box30328_8_gram314_left

private def box30328_8_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram314_left 0 0 5 7 (-74524371900864) false).map Grid.toRows)
private def box30328_8_gram315_left : Option (Grid 12) := box30328_8_gram315_leftRows.map Grid.ofRows
private theorem box30328_8_gram315_left_eq : splitChild? row30328Orientation.signs box30328_8_gram314_left 0 0 5 7 (-74524371900864) false = box30328_8_gram315_left := by decide +kernel

private def box30328_8_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram314_left 0 0 5 7 (-74524371900864) true).map Grid.toRows)
private def box30328_8_gram315_right : Option (Grid 12) := box30328_8_gram315_rightRows.map Grid.ofRows
private theorem box30328_8_gram315_right_eq : splitChild? row30328Orientation.signs box30328_8_gram314_left 0 0 5 7 (-74524371900864) true = box30328_8_gram315_right := by decide +kernel

private def box30328_8_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram315_left.bind (run row30328Orientation.signs 6 0xb2a68073605265b787b5ba75))).map Grid.toRows)
private def box30328_8_gram316_run0 : Option (Grid 12) := box30328_8_gram316_run0Rows.map Grid.ofRows
private theorem box30328_8_gram316_run0_eq : (box30328_8_gram315_left.bind (run row30328Orientation.signs 6 0xb2a68073605265b787b5ba75)) = box30328_8_gram316_run0 := by decide +kernel

private theorem box30328_8_gram316_run : box30328_8_gram315_left.bind (run row30328Orientation.signs 6 0xb2a68073605265b787b5ba75) = box30328_8_gram316_run0 :=
  box30328_8_gram316_run0_eq

private def box30328_8_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram316_run0 0 0 0 5 (182007169120735) false).map Grid.toRows)
private def box30328_8_gram316_left : Option (Grid 12) := box30328_8_gram316_leftRows.map Grid.ofRows
private theorem box30328_8_gram316_left_eq : splitChild? row30328Orientation.signs box30328_8_gram316_run0 0 0 0 5 (182007169120735) false = box30328_8_gram316_left := by decide +kernel

private def box30328_8_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram316_run0 0 0 0 5 (182007169120735) true).map Grid.toRows)
private def box30328_8_gram316_right : Option (Grid 12) := box30328_8_gram316_rightRows.map Grid.ofRows
private theorem box30328_8_gram316_right_eq : splitChild? row30328Orientation.signs box30328_8_gram316_run0 0 0 0 5 (182007169120735) true = box30328_8_gram316_right := by decide +kernel

private def box30328_8_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram316_left.bind (run row30328Orientation.signs 2 0xb0766052))).map Grid.toRows)
private def box30328_8_gram317_run0 : Option (Grid 12) := box30328_8_gram317_run0Rows.map Grid.ofRows
private theorem box30328_8_gram317_run0_eq : (box30328_8_gram316_left.bind (run row30328Orientation.signs 2 0xb0766052)) = box30328_8_gram317_run0 := by decide +kernel

private theorem box30328_8_gram317_run : box30328_8_gram316_left.bind (run row30328Orientation.signs 2 0xb0766052) = box30328_8_gram317_run0 :=
  box30328_8_gram317_run0_eq

private def box30328_8_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram317_run0 0 0 0 7 (135120817922785) false).map Grid.toRows)
private def box30328_8_gram317_left : Option (Grid 12) := box30328_8_gram317_leftRows.map Grid.ofRows
private theorem box30328_8_gram317_left_eq : splitChild? row30328Orientation.signs box30328_8_gram317_run0 0 0 0 7 (135120817922785) false = box30328_8_gram317_left := by decide +kernel

private def box30328_8_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram317_run0 0 0 0 7 (135120817922785) true).map Grid.toRows)
private def box30328_8_gram317_right : Option (Grid 12) := box30328_8_gram317_rightRows.map Grid.ofRows
private theorem box30328_8_gram317_right_eq : splitChild? row30328Orientation.signs box30328_8_gram317_run0 0 0 0 7 (135120817922785) true = box30328_8_gram317_right := by decide +kernel

private def box30328_8_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram317_left.bind (run row30328Orientation.signs 12 0x8260865082508230652060b8b0a782b68073867032708760))).map Grid.toRows)
private def box30328_8_gram318_run0 : Option (Grid 12) := box30328_8_gram318_run0Rows.map Grid.ofRows
private theorem box30328_8_gram318_run0_eq : (box30328_8_gram317_left.bind (run row30328Orientation.signs 12 0x8260865082508230652060b8b0a782b68073867032708760)) = box30328_8_gram318_run0 := by decide +kernel

private theorem box30328_8_gram318_run : box30328_8_gram317_left.bind (run row30328Orientation.signs 12 0x8260865082508230652060b8b0a782b68073867032708760) = box30328_8_gram318_run0 :=
  box30328_8_gram318_run0_eq

def box30328_8_gram318 : Tree 12 := .close 12 0x8260865082508230652060b8b0a782b68073867032708760
private theorem box30328_8_gram318_checked : box30328_8_gram318.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram317_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram318_run (by decide +kernel)

private def box30328_8_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram317_right.bind (run row30328Orientation.signs 10 0x807380528760825082b682738073867032707230))).map Grid.toRows)
private def box30328_8_gram319_run0 : Option (Grid 12) := box30328_8_gram319_run0Rows.map Grid.ofRows
private theorem box30328_8_gram319_run0_eq : (box30328_8_gram317_right.bind (run row30328Orientation.signs 10 0x807380528760825082b682738073867032707230)) = box30328_8_gram319_run0 := by decide +kernel

private theorem box30328_8_gram319_run : box30328_8_gram317_right.bind (run row30328Orientation.signs 10 0x807380528760825082b682738073867032707230) = box30328_8_gram319_run0 :=
  box30328_8_gram319_run0_eq

def box30328_8_gram319 : Tree 12 := .close 10 0x807380528760825082b682738073867032707230
private theorem box30328_8_gram319_checked : box30328_8_gram319.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram317_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram319_run (by decide +kernel)

def box30328_8_gram317 : Tree 12 := .split 2 0xb0766052 0 7 (135120817922785) box30328_8_gram318 box30328_8_gram319
private theorem box30328_8_gram317_checked : box30328_8_gram317.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram316_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram317_run box30328_8_gram317_left_eq box30328_8_gram317_right_eq box30328_8_gram318_checked box30328_8_gram319_checked

private def box30328_8_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram316_right.bind (run row30328Orientation.signs 24 0x60b8b076b08580738052605287608250807382a08230a8b782b686758765807365208765605232a06520a05260526520))).map Grid.toRows)
private def box30328_8_gram320_run0 : Option (Grid 12) := box30328_8_gram320_run0Rows.map Grid.ofRows
private theorem box30328_8_gram320_run0_eq : (box30328_8_gram316_right.bind (run row30328Orientation.signs 24 0x60b8b076b08580738052605287608250807382a08230a8b782b686758765807365208765605232a06520a05260526520)) = box30328_8_gram320_run0 := by decide +kernel

private theorem box30328_8_gram320_run : box30328_8_gram316_right.bind (run row30328Orientation.signs 24 0x60b8b076b08580738052605287608250807382a08230a8b782b686758765807365208765605232a06520a05260526520) = box30328_8_gram320_run0 :=
  box30328_8_gram320_run0_eq

def box30328_8_gram320 : Tree 12 := .close 24 0x60b8b076b08580738052605287608250807382a08230a8b782b686758765807365208765605232a06520a05260526520
private theorem box30328_8_gram320_checked : box30328_8_gram320.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram316_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram320_run (by decide +kernel)

def box30328_8_gram316 : Tree 12 := .split 6 0xb2a68073605265b787b5ba75 0 5 (182007169120735) box30328_8_gram317 box30328_8_gram320
private theorem box30328_8_gram316_checked : box30328_8_gram316.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram315_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram316_run box30328_8_gram316_left_eq box30328_8_gram316_right_eq box30328_8_gram317_checked box30328_8_gram320_checked

private def box30328_8_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram315_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_8_gram321_run0 : Option (Grid 12) := box30328_8_gram321_run0Rows.map Grid.ofRows
private theorem box30328_8_gram321_run0_eq : (box30328_8_gram315_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_8_gram321_run0 := by decide +kernel

private theorem box30328_8_gram321_run : box30328_8_gram315_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_8_gram321_run0 :=
  box30328_8_gram321_run0_eq

def box30328_8_gram321 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_8_gram321_checked : box30328_8_gram321.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram315_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram321_run (by decide +kernel)

def box30328_8_gram315 : Tree 12 := .split 0 0x0 5 7 (-74524371900864) box30328_8_gram316 box30328_8_gram321
private theorem box30328_8_gram315_checked : box30328_8_gram315.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram314_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram315_run box30328_8_gram315_left_eq box30328_8_gram315_right_eq box30328_8_gram316_checked box30328_8_gram321_checked

private def box30328_8_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram314_right.bind (run row30328Orientation.signs 9 0xa073a32032a7a37272a6a073a67232707230))).map Grid.toRows)
private def box30328_8_gram322_run0 : Option (Grid 12) := box30328_8_gram322_run0Rows.map Grid.ofRows
private theorem box30328_8_gram322_run0_eq : (box30328_8_gram314_right.bind (run row30328Orientation.signs 9 0xa073a32032a7a37272a6a073a67232707230)) = box30328_8_gram322_run0 := by decide +kernel

private theorem box30328_8_gram322_run : box30328_8_gram314_right.bind (run row30328Orientation.signs 9 0xa073a32032a7a37272a6a073a67232707230) = box30328_8_gram322_run0 :=
  box30328_8_gram322_run0_eq

def box30328_8_gram322 : Tree 12 := .close 9 0xa073a32032a7a37272a6a073a67232707230
private theorem box30328_8_gram322_checked : box30328_8_gram322.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram314_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram322_run (by decide +kernel)

def box30328_8_gram314 : Tree 12 := .split 1 0xa052 0 7 (158563993521760) box30328_8_gram315 box30328_8_gram322
private theorem box30328_8_gram314_checked : box30328_8_gram314.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram306_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram314_run box30328_8_gram314_left_eq box30328_8_gram314_right_eq box30328_8_gram315_checked box30328_8_gram322_checked

def box30328_8_gram306 : Tree 12 := .split 4 0x72a6a6b765a7ba75 0 5 (158563993521760) box30328_8_gram307 box30328_8_gram314
theorem box30328_8_gram306_checked : box30328_8_gram306.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram244_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram306_run box30328_8_gram306_left_eq box30328_8_gram306_right_eq box30328_8_gram307_checked box30328_8_gram314_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
