module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box11.Bounds

/-! # Gram checks for row 12133 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_11_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram86_right.bind (run row12133Orientation.signs 2 0xba84b498))).map Grid.toRows)
private def box12133_11_gram132_run0 : Option (Grid 12) := box12133_11_gram132_run0Rows.map Grid.ofRows
private theorem box12133_11_gram132_run0_eq : (box12133_11_gram86_right.bind (run row12133Orientation.signs 2 0xba84b498)) = box12133_11_gram132_run0 := by decide +kernel

private theorem box12133_11_gram132_run : box12133_11_gram86_right.bind (run row12133Orientation.signs 2 0xba84b498) = box12133_11_gram132_run0 :=
  box12133_11_gram132_run0_eq

private def box12133_11_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram132_run0 0 0 1 10 (48336613357174) false).map Grid.toRows)
private def box12133_11_gram132_left : Option (Grid 12) := box12133_11_gram132_leftRows.map Grid.ofRows
private theorem box12133_11_gram132_left_eq : splitChild? row12133Orientation.signs box12133_11_gram132_run0 0 0 1 10 (48336613357174) false = box12133_11_gram132_left := by decide +kernel

private def box12133_11_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram132_run0 0 0 1 10 (48336613357174) true).map Grid.toRows)
private def box12133_11_gram132_right : Option (Grid 12) := box12133_11_gram132_rightRows.map Grid.ofRows
private theorem box12133_11_gram132_right_eq : splitChild? row12133Orientation.signs box12133_11_gram132_run0 0 0 1 10 (48336613357174) true = box12133_11_gram132_right := by decide +kernel

private def box12133_11_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram132_left.bind (run row12133Orientation.signs 2 0x74a142a1))).map Grid.toRows)
private def box12133_11_gram133_run0 : Option (Grid 12) := box12133_11_gram133_run0Rows.map Grid.ofRows
private theorem box12133_11_gram133_run0_eq : (box12133_11_gram132_left.bind (run row12133Orientation.signs 2 0x74a142a1)) = box12133_11_gram133_run0 := by decide +kernel

private theorem box12133_11_gram133_run : box12133_11_gram132_left.bind (run row12133Orientation.signs 2 0x74a142a1) = box12133_11_gram133_run0 :=
  box12133_11_gram133_run0_eq

private def box12133_11_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram133_run0 0 0 1 8 (141247229609602) false).map Grid.toRows)
private def box12133_11_gram133_left : Option (Grid 12) := box12133_11_gram133_leftRows.map Grid.ofRows
private theorem box12133_11_gram133_left_eq : splitChild? row12133Orientation.signs box12133_11_gram133_run0 0 0 1 8 (141247229609602) false = box12133_11_gram133_left := by decide +kernel

private def box12133_11_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram133_run0 0 0 1 8 (141247229609602) true).map Grid.toRows)
private def box12133_11_gram133_right : Option (Grid 12) := box12133_11_gram133_rightRows.map Grid.ofRows
private theorem box12133_11_gram133_right_eq : splitChild? row12133Orientation.signs box12133_11_gram133_run0 0 0 1 8 (141247229609602) true = box12133_11_gram133_right := by decide +kernel

private def box12133_11_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram133_left.bind (run row12133Orientation.signs 24 0xb07670b360a2a2b1ba71b7212130321021b772b6b243b7a1ba41a041b73132404210b198b3849184b084438140818031))).map Grid.toRows)
private def box12133_11_gram134_run0 : Option (Grid 12) := box12133_11_gram134_run0Rows.map Grid.ofRows
private theorem box12133_11_gram134_run0_eq : (box12133_11_gram133_left.bind (run row12133Orientation.signs 24 0xb07670b360a2a2b1ba71b7212130321021b772b6b243b7a1ba41a041b73132404210b198b3849184b084438140818031)) = box12133_11_gram134_run0 := by decide +kernel

private theorem box12133_11_gram134_run : box12133_11_gram133_left.bind (run row12133Orientation.signs 24 0xb07670b360a2a2b1ba71b7212130321021b772b6b243b7a1ba41a041b73132404210b198b3849184b084438140818031) = box12133_11_gram134_run0 :=
  box12133_11_gram134_run0_eq

def box12133_11_gram134 : Tree 12 := .close 24 0xb07670b360a2a2b1ba71b7212130321021b772b6b243b7a1ba41a041b73132404210b198b3849184b084438140818031
private theorem box12133_11_gram134_checked : box12133_11_gram134.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram133_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram134_run (by decide +kernel)

private def box12133_11_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram133_right.bind (run row12133Orientation.signs 6 0x538050a2a041421040818031))).map Grid.toRows)
private def box12133_11_gram135_run0 : Option (Grid 12) := box12133_11_gram135_run0Rows.map Grid.ofRows
private theorem box12133_11_gram135_run0_eq : (box12133_11_gram133_right.bind (run row12133Orientation.signs 6 0x538050a2a041421040818031)) = box12133_11_gram135_run0 := by decide +kernel

private theorem box12133_11_gram135_run : box12133_11_gram133_right.bind (run row12133Orientation.signs 6 0x538050a2a041421040818031) = box12133_11_gram135_run0 :=
  box12133_11_gram135_run0_eq

private def box12133_11_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram135_run0 0 0 4 8 (82512469130464) false).map Grid.toRows)
private def box12133_11_gram135_left : Option (Grid 12) := box12133_11_gram135_leftRows.map Grid.ofRows
private theorem box12133_11_gram135_left_eq : splitChild? row12133Orientation.signs box12133_11_gram135_run0 0 0 4 8 (82512469130464) false = box12133_11_gram135_left := by decide +kernel

private def box12133_11_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram135_run0 0 0 4 8 (82512469130464) true).map Grid.toRows)
private def box12133_11_gram135_right : Option (Grid 12) := box12133_11_gram135_rightRows.map Grid.ofRows
private theorem box12133_11_gram135_right_eq : splitChild? row12133Orientation.signs box12133_11_gram135_run0 0 0 4 8 (82512469130464) true = box12133_11_gram135_right := by decide +kernel

private def box12133_11_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram135_left.bind (run row12133Orientation.signs 32 0x10b3b172b062603272b132b1b2312130321021b772b6b7a6ba71b27121303210a6b721b772b6b7a6b7a1ba71b27172b6b7a6ba85b7a1b5a1ba71a871b271ba5172b6b7a687b45183b24374b1b7a1ba71ba51ba41b73153805098a6b7b384b18490845183ba71b7319031b580b4985398b198ba8493849184b0844381a841))).map Grid.toRows)
private def box12133_11_gram136_run0 : Option (Grid 12) := box12133_11_gram136_run0Rows.map Grid.ofRows
private theorem box12133_11_gram136_run0_eq : (box12133_11_gram135_left.bind (run row12133Orientation.signs 32 0x10b3b172b062603272b132b1b2312130321021b772b6b7a6ba71b27121303210a6b721b772b6b7a6b7a1ba71b27172b6b7a6ba85b7a1b5a1ba71a871b271ba5172b6b7a687b45183b24374b1b7a1ba71ba51ba41b73153805098a6b7b384b18490845183ba71b7319031b580b4985398b198ba8493849184b0844381a841)) = box12133_11_gram136_run0 := by decide +kernel

private def box12133_11_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram136_run0.bind (run row12133Orientation.signs 31 0x10b3b172b062603272b132b1b2312130321021b772b6b7a6ba71b27121303210a6b721b772b6b7a6b7a1ba71b27172b6b7a6ba85b7a1b5a1ba71a871b271))).map Grid.toRows)
private def box12133_11_gram136_run32 : Option (Grid 12) := box12133_11_gram136_run32Rows.map Grid.ofRows
private theorem box12133_11_gram136_run32_eq : (box12133_11_gram136_run0.bind (run row12133Orientation.signs 31 0x10b3b172b062603272b132b1b2312130321021b772b6b7a6ba71b27121303210a6b721b772b6b7a6b7a1ba71b27172b6b7a6ba85b7a1b5a1ba71a871b271)) = box12133_11_gram136_run32 := by decide +kernel

private theorem box12133_11_gram136_run : box12133_11_gram135_left.bind (run row12133Orientation.signs 63 0x10b3b172b062603272b132b1b2312130321021b772b6b7a6ba71b27121303210a6b721b772b6b7a6b7a1ba71b27172b6b7a6ba85b7a1b5a1ba71a871b271ba5172b6b7a687b45183b24374b1b7a1ba71ba51ba41b73153805098a6b7b384b18490845183ba71b7319031b580b4985398b198ba8493849184b0844381a841) = box12133_11_gram136_run32 :=
  run_from_eq row12133Orientation.signs 32 31 0x10b3b172b062603272b132b1b2312130321021b772b6b7a6ba71b27121303210a6b721b772b6b7a6b7a1ba71b27172b6b7a6ba85b7a1b5a1ba71a871b271ba5172b6b7a687b45183b24374b1b7a1ba71ba51ba41b73153805098a6b7b384b18490845183ba71b7319031b580b4985398b198ba8493849184b0844381a841 box12133_11_gram136_run0_eq (box12133_11_gram136_run32_eq)

def box12133_11_gram136 : Tree 12 := .close 63 0x10b3b172b062603272b132b1b2312130321021b772b6b7a6ba71b27121303210a6b721b772b6b7a6b7a1ba71b27172b6b7a6ba85b7a1b5a1ba71a871b271ba5172b6b7a687b45183b24374b1b7a1ba71ba51ba41b73153805098a6b7b384b18490845183ba71b7319031b580b4985398b198ba8493849184b0844381a841
private theorem box12133_11_gram136_checked : box12133_11_gram136.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram135_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram136_run (by decide +kernel)

private def box12133_11_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram135_right.bind (run row12133Orientation.signs 19 0x72b1b731b3212130321021b772b6b243b7a1ba71ba41b73132404210b498b198918443814081))).map Grid.toRows)
private def box12133_11_gram137_run0 : Option (Grid 12) := box12133_11_gram137_run0Rows.map Grid.ofRows
private theorem box12133_11_gram137_run0_eq : (box12133_11_gram135_right.bind (run row12133Orientation.signs 19 0x72b1b731b3212130321021b772b6b243b7a1ba71ba41b73132404210b498b198918443814081)) = box12133_11_gram137_run0 := by decide +kernel

private theorem box12133_11_gram137_run : box12133_11_gram135_right.bind (run row12133Orientation.signs 19 0x72b1b731b3212130321021b772b6b243b7a1ba71ba41b73132404210b498b198918443814081) = box12133_11_gram137_run0 :=
  box12133_11_gram137_run0_eq

def box12133_11_gram137 : Tree 12 := .close 19 0x72b1b731b3212130321021b772b6b243b7a1ba71ba41b73132404210b498b198918443814081
private theorem box12133_11_gram137_checked : box12133_11_gram137.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram135_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram137_run (by decide +kernel)

def box12133_11_gram135 : Tree 12 := .split 6 0x538050a2a041421040818031 4 8 (82512469130464) box12133_11_gram136 box12133_11_gram137
private theorem box12133_11_gram135_checked : box12133_11_gram135.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram133_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram135_run box12133_11_gram135_left_eq box12133_11_gram135_right_eq box12133_11_gram136_checked box12133_11_gram137_checked

def box12133_11_gram133 : Tree 12 := .split 2 0x74a142a1 1 8 (141247229609602) box12133_11_gram134 box12133_11_gram135
private theorem box12133_11_gram133_checked : box12133_11_gram133.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram132_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram133_run box12133_11_gram133_left_eq box12133_11_gram133_right_eq box12133_11_gram134_checked box12133_11_gram135_checked

private def box12133_11_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram132_right.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_11_gram138_run0 : Option (Grid 12) := box12133_11_gram138_run0Rows.map Grid.ofRows
private theorem box12133_11_gram138_run0_eq : (box12133_11_gram132_right.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_11_gram138_run0 := by decide +kernel

private theorem box12133_11_gram138_run : box12133_11_gram132_right.bind (run row12133Orientation.signs 1 0x42a1) = box12133_11_gram138_run0 :=
  box12133_11_gram138_run0_eq

private def box12133_11_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram138_run0 0 0 1 8 (141247229609602) false).map Grid.toRows)
private def box12133_11_gram138_left : Option (Grid 12) := box12133_11_gram138_leftRows.map Grid.ofRows
private theorem box12133_11_gram138_left_eq : splitChild? row12133Orientation.signs box12133_11_gram138_run0 0 0 1 8 (141247229609602) false = box12133_11_gram138_left := by decide +kernel

private def box12133_11_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram138_run0 0 0 1 8 (141247229609602) true).map Grid.toRows)
private def box12133_11_gram138_right : Option (Grid 12) := box12133_11_gram138_rightRows.map Grid.ofRows
private theorem box12133_11_gram138_right_eq : splitChild? row12133Orientation.signs box12133_11_gram138_run0 0 0 1 8 (141247229609602) true = box12133_11_gram138_right := by decide +kernel

private def box12133_11_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram138_left.bind (run row12133Orientation.signs 7 0xb58032404210b084438140818031))).map Grid.toRows)
private def box12133_11_gram139_run0 : Option (Grid 12) := box12133_11_gram139_run0Rows.map Grid.ofRows
private theorem box12133_11_gram139_run0_eq : (box12133_11_gram138_left.bind (run row12133Orientation.signs 7 0xb58032404210b084438140818031)) = box12133_11_gram139_run0 := by decide +kernel

private theorem box12133_11_gram139_run : box12133_11_gram138_left.bind (run row12133Orientation.signs 7 0xb58032404210b084438140818031) = box12133_11_gram139_run0 :=
  box12133_11_gram139_run0_eq

private def box12133_11_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram139_run0 0 0 4 8 (82512469130464) false).map Grid.toRows)
private def box12133_11_gram139_left : Option (Grid 12) := box12133_11_gram139_leftRows.map Grid.ofRows
private theorem box12133_11_gram139_left_eq : splitChild? row12133Orientation.signs box12133_11_gram139_run0 0 0 4 8 (82512469130464) false = box12133_11_gram139_left := by decide +kernel

private def box12133_11_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram139_run0 0 0 4 8 (82512469130464) true).map Grid.toRows)
private def box12133_11_gram139_right : Option (Grid 12) := box12133_11_gram139_rightRows.map Grid.ofRows
private theorem box12133_11_gram139_right_eq : splitChild? row12133Orientation.signs box12133_11_gram139_run0 0 0 4 8 (82512469130464) true = box12133_11_gram139_right := by decide +kernel

private def box12133_11_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram139_left.bind (run row12133Orientation.signs 23 0x218021308210321021b772b682a5b243a2b1b7a1ba71b73132404210b198ba85ba84b384b18491844381a8412130))).map Grid.toRows)
private def box12133_11_gram140_run0 : Option (Grid 12) := box12133_11_gram140_run0Rows.map Grid.ofRows
private theorem box12133_11_gram140_run0_eq : (box12133_11_gram139_left.bind (run row12133Orientation.signs 23 0x218021308210321021b772b682a5b243a2b1b7a1ba71b73132404210b198ba85ba84b384b18491844381a8412130)) = box12133_11_gram140_run0 := by decide +kernel

private theorem box12133_11_gram140_run : box12133_11_gram139_left.bind (run row12133Orientation.signs 23 0x218021308210321021b772b682a5b243a2b1b7a1ba71b73132404210b198ba85ba84b384b18491844381a8412130) = box12133_11_gram140_run0 :=
  box12133_11_gram140_run0_eq

def box12133_11_gram140 : Tree 12 := .close 23 0x218021308210321021b772b682a5b243a2b1b7a1ba71b73132404210b198ba85ba84b384b18491844381a8412130
private theorem box12133_11_gram140_checked : box12133_11_gram140.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram139_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram140_run (by decide +kernel)

private def box12133_11_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram139_right.bind (run row12133Orientation.signs 12 0xa072a2b172b1b2a1ba71ba41b731b498b198ba8491842130))).map Grid.toRows)
private def box12133_11_gram141_run0 : Option (Grid 12) := box12133_11_gram141_run0Rows.map Grid.ofRows
private theorem box12133_11_gram141_run0_eq : (box12133_11_gram139_right.bind (run row12133Orientation.signs 12 0xa072a2b172b1b2a1ba71ba41b731b498b198ba8491842130)) = box12133_11_gram141_run0 := by decide +kernel

private theorem box12133_11_gram141_run : box12133_11_gram139_right.bind (run row12133Orientation.signs 12 0xa072a2b172b1b2a1ba71ba41b731b498b198ba8491842130) = box12133_11_gram141_run0 :=
  box12133_11_gram141_run0_eq

def box12133_11_gram141 : Tree 12 := .close 12 0xa072a2b172b1b2a1ba71ba41b731b498b198ba8491842130
private theorem box12133_11_gram141_checked : box12133_11_gram141.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram139_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram141_run (by decide +kernel)

def box12133_11_gram139 : Tree 12 := .split 7 0xb58032404210b084438140818031 4 8 (82512469130464) box12133_11_gram140 box12133_11_gram141
private theorem box12133_11_gram139_checked : box12133_11_gram139.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram138_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram139_run box12133_11_gram139_left_eq box12133_11_gram139_right_eq box12133_11_gram140_checked box12133_11_gram141_checked

private def box12133_11_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram138_right.bind (run row12133Orientation.signs 8 0x9031b58093849184b084438140818031))).map Grid.toRows)
private def box12133_11_gram142_run0 : Option (Grid 12) := box12133_11_gram142_run0Rows.map Grid.ofRows
private theorem box12133_11_gram142_run0_eq : (box12133_11_gram138_right.bind (run row12133Orientation.signs 8 0x9031b58093849184b084438140818031)) = box12133_11_gram142_run0 := by decide +kernel

private theorem box12133_11_gram142_run : box12133_11_gram138_right.bind (run row12133Orientation.signs 8 0x9031b58093849184b084438140818031) = box12133_11_gram142_run0 :=
  box12133_11_gram142_run0_eq

private def box12133_11_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram142_run0 0 0 4 8 (82512469130464) false).map Grid.toRows)
private def box12133_11_gram142_left : Option (Grid 12) := box12133_11_gram142_leftRows.map Grid.ofRows
private theorem box12133_11_gram142_left_eq : splitChild? row12133Orientation.signs box12133_11_gram142_run0 0 0 4 8 (82512469130464) false = box12133_11_gram142_left := by decide +kernel

private def box12133_11_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram142_run0 0 0 4 8 (82512469130464) true).map Grid.toRows)
private def box12133_11_gram142_right : Option (Grid 12) := box12133_11_gram142_rightRows.map Grid.ofRows
private theorem box12133_11_gram142_right_eq : splitChild? row12133Orientation.signs box12133_11_gram142_run0 0 0 4 8 (82512469130464) true = box12133_11_gram142_right := by decide +kernel

private def box12133_11_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram142_left.bind (run row12133Orientation.signs 32 0x312021a551a4a2b12130321021ba54b8b5a1ba51a25151a454b8b5a1ba8551a4b5a1ba4154b851a4b1845183b58054b8b4985398b198ba85ba849384b0844381a841))).map Grid.toRows)
private def box12133_11_gram143_run0 : Option (Grid 12) := box12133_11_gram143_run0Rows.map Grid.ofRows
private theorem box12133_11_gram143_run0_eq : (box12133_11_gram142_left.bind (run row12133Orientation.signs 32 0x312021a551a4a2b12130321021ba54b8b5a1ba51a25151a454b8b5a1ba8551a4b5a1ba4154b851a4b1845183b58054b8b4985398b198ba85ba849384b0844381a841)) = box12133_11_gram143_run0 := by decide +kernel

private def box12133_11_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram143_run0.bind (run row12133Orientation.signs 1 0x3120))).map Grid.toRows)
private def box12133_11_gram143_run32 : Option (Grid 12) := box12133_11_gram143_run32Rows.map Grid.ofRows
private theorem box12133_11_gram143_run32_eq : (box12133_11_gram143_run0.bind (run row12133Orientation.signs 1 0x3120)) = box12133_11_gram143_run32 := by decide +kernel

private theorem box12133_11_gram143_run : box12133_11_gram142_left.bind (run row12133Orientation.signs 33 0x312021a551a4a2b12130321021ba54b8b5a1ba51a25151a454b8b5a1ba8551a4b5a1ba4154b851a4b1845183b58054b8b4985398b198ba85ba849384b0844381a841) = box12133_11_gram143_run32 :=
  run_from_eq row12133Orientation.signs 32 1 0x312021a551a4a2b12130321021ba54b8b5a1ba51a25151a454b8b5a1ba8551a4b5a1ba4154b851a4b1845183b58054b8b4985398b198ba85ba849384b0844381a841 box12133_11_gram143_run0_eq (box12133_11_gram143_run32_eq)

def box12133_11_gram143 : Tree 12 := .close 33 0x312021a551a4a2b12130321021ba54b8b5a1ba51a25151a454b8b5a1ba8551a4b5a1ba4154b851a4b1845183b58054b8b4985398b198ba85ba849384b0844381a841
private theorem box12133_11_gram143_checked : box12133_11_gram143.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram142_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram143_run (by decide +kernel)

private def box12133_11_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram142_right.bind (run row12133Orientation.signs 32 0xb3212130b120321021b772b6b7a1b2a1ba51a25151a4b052213054b8b5985198ba71ba41b7319580b5403240421054b8b498b1985098ba84b38491849084b04343814081))).map Grid.toRows)
private def box12133_11_gram144_run0 : Option (Grid 12) := box12133_11_gram144_run0Rows.map Grid.ofRows
private theorem box12133_11_gram144_run0_eq : (box12133_11_gram142_right.bind (run row12133Orientation.signs 32 0xb3212130b120321021b772b6b7a1b2a1ba51a25151a4b052213054b8b5985198ba71ba41b7319580b5403240421054b8b498b1985098ba84b38491849084b04343814081)) = box12133_11_gram144_run0 := by decide +kernel

private def box12133_11_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram144_run0.bind (run row12133Orientation.signs 2 0xb3212130))).map Grid.toRows)
private def box12133_11_gram144_run32 : Option (Grid 12) := box12133_11_gram144_run32Rows.map Grid.ofRows
private theorem box12133_11_gram144_run32_eq : (box12133_11_gram144_run0.bind (run row12133Orientation.signs 2 0xb3212130)) = box12133_11_gram144_run32 := by decide +kernel

private theorem box12133_11_gram144_run : box12133_11_gram142_right.bind (run row12133Orientation.signs 34 0xb3212130b120321021b772b6b7a1b2a1ba51a25151a4b052213054b8b5985198ba71ba41b7319580b5403240421054b8b498b1985098ba84b38491849084b04343814081) = box12133_11_gram144_run32 :=
  run_from_eq row12133Orientation.signs 32 2 0xb3212130b120321021b772b6b7a1b2a1ba51a25151a4b052213054b8b5985198ba71ba41b7319580b5403240421054b8b498b1985098ba84b38491849084b04343814081 box12133_11_gram144_run0_eq (box12133_11_gram144_run32_eq)

def box12133_11_gram144 : Tree 12 := .close 34 0xb3212130b120321021b772b6b7a1b2a1ba51a25151a4b052213054b8b5985198ba71ba41b7319580b5403240421054b8b498b1985098ba84b38491849084b04343814081
private theorem box12133_11_gram144_checked : box12133_11_gram144.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram142_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram144_run (by decide +kernel)

def box12133_11_gram142 : Tree 12 := .split 8 0x9031b58093849184b084438140818031 4 8 (82512469130464) box12133_11_gram143 box12133_11_gram144
private theorem box12133_11_gram142_checked : box12133_11_gram142.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram138_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram142_run box12133_11_gram142_left_eq box12133_11_gram142_right_eq box12133_11_gram143_checked box12133_11_gram144_checked

def box12133_11_gram138 : Tree 12 := .split 1 0x42a1 1 8 (141247229609602) box12133_11_gram139 box12133_11_gram142
private theorem box12133_11_gram138_checked : box12133_11_gram138.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram132_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram138_run box12133_11_gram138_left_eq box12133_11_gram138_right_eq box12133_11_gram139_checked box12133_11_gram142_checked

def box12133_11_gram132 : Tree 12 := .split 2 0xba84b498 1 10 (48336613357174) box12133_11_gram133 box12133_11_gram138
theorem box12133_11_gram132_checked : box12133_11_gram132.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram86_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram132_run box12133_11_gram132_left_eq box12133_11_gram132_right_eq box12133_11_gram133_checked box12133_11_gram138_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
