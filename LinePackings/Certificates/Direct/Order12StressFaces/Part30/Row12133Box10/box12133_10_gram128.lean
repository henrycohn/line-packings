module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box10.Bounds

/-! # Gram checks for row 12133 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_10_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram84_right.bind (run row12133Orientation.signs 2 0xba84b498))).map Grid.toRows)
private def box12133_10_gram128_run0 : Option (Grid 12) := box12133_10_gram128_run0Rows.map Grid.ofRows
private theorem box12133_10_gram128_run0_eq : (box12133_10_gram84_right.bind (run row12133Orientation.signs 2 0xba84b498)) = box12133_10_gram128_run0 := by decide +kernel

private theorem box12133_10_gram128_run : box12133_10_gram84_right.bind (run row12133Orientation.signs 2 0xba84b498) = box12133_10_gram128_run0 :=
  box12133_10_gram128_run0_eq

private def box12133_10_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram128_run0 0 0 1 10 (47336463770565) false).map Grid.toRows)
private def box12133_10_gram128_left : Option (Grid 12) := box12133_10_gram128_leftRows.map Grid.ofRows
private theorem box12133_10_gram128_left_eq : splitChild? row12133Orientation.signs box12133_10_gram128_run0 0 0 1 10 (47336463770565) false = box12133_10_gram128_left := by decide +kernel

private def box12133_10_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram128_run0 0 0 1 10 (47336463770565) true).map Grid.toRows)
private def box12133_10_gram128_right : Option (Grid 12) := box12133_10_gram128_rightRows.map Grid.ofRows
private theorem box12133_10_gram128_right_eq : splitChild? row12133Orientation.signs box12133_10_gram128_run0 0 0 1 10 (47336463770565) true = box12133_10_gram128_right := by decide +kernel

private def box12133_10_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram128_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_10_gram129_run0 : Option (Grid 12) := box12133_10_gram129_run0Rows.map Grid.ofRows
private theorem box12133_10_gram129_run0_eq : (box12133_10_gram128_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_10_gram129_run0 := by decide +kernel

private theorem box12133_10_gram129_run : box12133_10_gram128_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_10_gram129_run0 :=
  box12133_10_gram129_run0_eq

private def box12133_10_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram129_run0 0 0 1 8 (140631616471862) false).map Grid.toRows)
private def box12133_10_gram129_left : Option (Grid 12) := box12133_10_gram129_leftRows.map Grid.ofRows
private theorem box12133_10_gram129_left_eq : splitChild? row12133Orientation.signs box12133_10_gram129_run0 0 0 1 8 (140631616471862) false = box12133_10_gram129_left := by decide +kernel

private def box12133_10_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram129_run0 0 0 1 8 (140631616471862) true).map Grid.toRows)
private def box12133_10_gram129_right : Option (Grid 12) := box12133_10_gram129_rightRows.map Grid.ofRows
private theorem box12133_10_gram129_right_eq : splitChild? row12133Orientation.signs box12133_10_gram129_run0 0 0 1 8 (140631616471862) true = box12133_10_gram129_right := by decide +kernel

private def box12133_10_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram129_left.bind (run row12133Orientation.signs 20 0xb07670b36032b7212130321021b772b6b243b7a1ba41b73132404210b1989184b084438140818031))).map Grid.toRows)
private def box12133_10_gram130_run0 : Option (Grid 12) := box12133_10_gram130_run0Rows.map Grid.ofRows
private theorem box12133_10_gram130_run0_eq : (box12133_10_gram129_left.bind (run row12133Orientation.signs 20 0xb07670b36032b7212130321021b772b6b243b7a1ba41b73132404210b1989184b084438140818031)) = box12133_10_gram130_run0 := by decide +kernel

private theorem box12133_10_gram130_run : box12133_10_gram129_left.bind (run row12133Orientation.signs 20 0xb07670b36032b7212130321021b772b6b243b7a1ba41b73132404210b1989184b084438140818031) = box12133_10_gram130_run0 :=
  box12133_10_gram130_run0_eq

def box12133_10_gram130 : Tree 12 := .close 20 0xb07670b36032b7212130321021b772b6b243b7a1ba41b73132404210b1989184b084438140818031
private theorem box12133_10_gram130_checked : box12133_10_gram130.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram129_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram130_run (by decide +kernel)

private def box12133_10_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram129_right.bind (run row12133Orientation.signs 3 0x421040818031))).map Grid.toRows)
private def box12133_10_gram131_run0 : Option (Grid 12) := box12133_10_gram131_run0Rows.map Grid.ofRows
private theorem box12133_10_gram131_run0_eq : (box12133_10_gram129_right.bind (run row12133Orientation.signs 3 0x421040818031)) = box12133_10_gram131_run0 := by decide +kernel

private theorem box12133_10_gram131_run : box12133_10_gram129_right.bind (run row12133Orientation.signs 3 0x421040818031) = box12133_10_gram131_run0 :=
  box12133_10_gram131_run0_eq

private def box12133_10_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram131_run0 0 0 4 8 (81645103894080) false).map Grid.toRows)
private def box12133_10_gram131_left : Option (Grid 12) := box12133_10_gram131_leftRows.map Grid.ofRows
private theorem box12133_10_gram131_left_eq : splitChild? row12133Orientation.signs box12133_10_gram131_run0 0 0 4 8 (81645103894080) false = box12133_10_gram131_left := by decide +kernel

private def box12133_10_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram131_run0 0 0 4 8 (81645103894080) true).map Grid.toRows)
private def box12133_10_gram131_right : Option (Grid 12) := box12133_10_gram131_rightRows.map Grid.ofRows
private theorem box12133_10_gram131_right_eq : splitChild? row12133Orientation.signs box12133_10_gram131_run0 0 0 4 8 (81645103894080) true = box12133_10_gram131_right := by decide +kernel

private def box12133_10_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram131_left.bind (run row12133Orientation.signs 32 0xb13232b1b2312130321021b772b6b7212130321021b772b6b7a6b7a1ba71b271ba51a6b772b6b7a65183b243b7a1ba71ba51ba41b73153805098b384b18451839031b580b4985398b198ba8493849184b0844381))).map Grid.toRows)
private def box12133_10_gram132_run0 : Option (Grid 12) := box12133_10_gram132_run0Rows.map Grid.ofRows
private theorem box12133_10_gram132_run0_eq : (box12133_10_gram131_left.bind (run row12133Orientation.signs 32 0xb13232b1b2312130321021b772b6b7212130321021b772b6b7a6b7a1ba71b271ba51a6b772b6b7a65183b243b7a1ba71ba51ba41b73153805098b384b18451839031b580b4985398b198ba8493849184b0844381)) = box12133_10_gram132_run0 := by decide +kernel

private def box12133_10_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram132_run0.bind (run row12133Orientation.signs 10 0xb13232b1b2312130321021b772b6b72121303210))).map Grid.toRows)
private def box12133_10_gram132_run32 : Option (Grid 12) := box12133_10_gram132_run32Rows.map Grid.ofRows
private theorem box12133_10_gram132_run32_eq : (box12133_10_gram132_run0.bind (run row12133Orientation.signs 10 0xb13232b1b2312130321021b772b6b72121303210)) = box12133_10_gram132_run32 := by decide +kernel

private theorem box12133_10_gram132_run : box12133_10_gram131_left.bind (run row12133Orientation.signs 42 0xb13232b1b2312130321021b772b6b7212130321021b772b6b7a6b7a1ba71b271ba51a6b772b6b7a65183b243b7a1ba71ba51ba41b73153805098b384b18451839031b580b4985398b198ba8493849184b0844381) = box12133_10_gram132_run32 :=
  run_from_eq row12133Orientation.signs 32 10 0xb13232b1b2312130321021b772b6b7212130321021b772b6b7a6b7a1ba71b271ba51a6b772b6b7a65183b243b7a1ba71ba51ba41b73153805098b384b18451839031b580b4985398b198ba8493849184b0844381 box12133_10_gram132_run0_eq (box12133_10_gram132_run32_eq)

def box12133_10_gram132 : Tree 12 := .close 42 0xb13232b1b2312130321021b772b6b7212130321021b772b6b7a6b7a1ba71b271ba51a6b772b6b7a65183b243b7a1ba71ba51ba41b73153805098b384b18451839031b580b4985398b198ba8493849184b0844381
private theorem box12133_10_gram132_checked : box12133_10_gram132.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram131_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram132_run (by decide +kernel)

private def box12133_10_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram131_right.bind (run row12133Orientation.signs 19 0xb731b721b3212130321021b772b6b243b7a1ba71ba41b73132404210b498b198918443814081))).map Grid.toRows)
private def box12133_10_gram133_run0 : Option (Grid 12) := box12133_10_gram133_run0Rows.map Grid.ofRows
private theorem box12133_10_gram133_run0_eq : (box12133_10_gram131_right.bind (run row12133Orientation.signs 19 0xb731b721b3212130321021b772b6b243b7a1ba71ba41b73132404210b498b198918443814081)) = box12133_10_gram133_run0 := by decide +kernel

private theorem box12133_10_gram133_run : box12133_10_gram131_right.bind (run row12133Orientation.signs 19 0xb731b721b3212130321021b772b6b243b7a1ba71ba41b73132404210b498b198918443814081) = box12133_10_gram133_run0 :=
  box12133_10_gram133_run0_eq

def box12133_10_gram133 : Tree 12 := .close 19 0xb731b721b3212130321021b772b6b243b7a1ba71ba41b73132404210b498b198918443814081
private theorem box12133_10_gram133_checked : box12133_10_gram133.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram131_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram133_run (by decide +kernel)

def box12133_10_gram131 : Tree 12 := .split 3 0x421040818031 4 8 (81645103894080) box12133_10_gram132 box12133_10_gram133
private theorem box12133_10_gram131_checked : box12133_10_gram131.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram129_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram131_run box12133_10_gram131_left_eq box12133_10_gram131_right_eq box12133_10_gram132_checked box12133_10_gram133_checked

def box12133_10_gram129 : Tree 12 := .split 1 0x42a1 1 8 (140631616471862) box12133_10_gram130 box12133_10_gram131
private theorem box12133_10_gram129_checked : box12133_10_gram129.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram128_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram129_run box12133_10_gram129_left_eq box12133_10_gram129_right_eq box12133_10_gram130_checked box12133_10_gram131_checked

private def box12133_10_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram128_right.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_10_gram134_run0 : Option (Grid 12) := box12133_10_gram134_run0Rows.map Grid.ofRows
private theorem box12133_10_gram134_run0_eq : (box12133_10_gram128_right.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_10_gram134_run0 := by decide +kernel

private theorem box12133_10_gram134_run : box12133_10_gram128_right.bind (run row12133Orientation.signs 1 0x42a1) = box12133_10_gram134_run0 :=
  box12133_10_gram134_run0_eq

private def box12133_10_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram134_run0 0 0 1 8 (140631616471862) false).map Grid.toRows)
private def box12133_10_gram134_left : Option (Grid 12) := box12133_10_gram134_leftRows.map Grid.ofRows
private theorem box12133_10_gram134_left_eq : splitChild? row12133Orientation.signs box12133_10_gram134_run0 0 0 1 8 (140631616471862) false = box12133_10_gram134_left := by decide +kernel

private def box12133_10_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram134_run0 0 0 1 8 (140631616471862) true).map Grid.toRows)
private def box12133_10_gram134_right : Option (Grid 12) := box12133_10_gram134_rightRows.map Grid.ofRows
private theorem box12133_10_gram134_right_eq : splitChild? row12133Orientation.signs box12133_10_gram134_run0 0 0 1 8 (140631616471862) true = box12133_10_gram134_right := by decide +kernel

private def box12133_10_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram134_left.bind (run row12133Orientation.signs 7 0xb58032404210b084438140818031))).map Grid.toRows)
private def box12133_10_gram135_run0 : Option (Grid 12) := box12133_10_gram135_run0Rows.map Grid.ofRows
private theorem box12133_10_gram135_run0_eq : (box12133_10_gram134_left.bind (run row12133Orientation.signs 7 0xb58032404210b084438140818031)) = box12133_10_gram135_run0 := by decide +kernel

private theorem box12133_10_gram135_run : box12133_10_gram134_left.bind (run row12133Orientation.signs 7 0xb58032404210b084438140818031) = box12133_10_gram135_run0 :=
  box12133_10_gram135_run0_eq

private def box12133_10_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram135_run0 0 0 4 8 (81645103894080) false).map Grid.toRows)
private def box12133_10_gram135_left : Option (Grid 12) := box12133_10_gram135_leftRows.map Grid.ofRows
private theorem box12133_10_gram135_left_eq : splitChild? row12133Orientation.signs box12133_10_gram135_run0 0 0 4 8 (81645103894080) false = box12133_10_gram135_left := by decide +kernel

private def box12133_10_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram135_run0 0 0 4 8 (81645103894080) true).map Grid.toRows)
private def box12133_10_gram135_right : Option (Grid 12) := box12133_10_gram135_rightRows.map Grid.ofRows
private theorem box12133_10_gram135_right_eq : splitChild? row12133Orientation.signs box12133_10_gram135_run0 0 0 4 8 (81645103894080) true = box12133_10_gram135_right := by decide +kernel

private def box12133_10_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram135_left.bind (run row12133Orientation.signs 20 0x218021308210321021b772b682a5b243a2b1b7a1ba71b731b198ba85ba84b384b1849184a8412130))).map Grid.toRows)
private def box12133_10_gram136_run0 : Option (Grid 12) := box12133_10_gram136_run0Rows.map Grid.ofRows
private theorem box12133_10_gram136_run0_eq : (box12133_10_gram135_left.bind (run row12133Orientation.signs 20 0x218021308210321021b772b682a5b243a2b1b7a1ba71b731b198ba85ba84b384b1849184a8412130)) = box12133_10_gram136_run0 := by decide +kernel

private theorem box12133_10_gram136_run : box12133_10_gram135_left.bind (run row12133Orientation.signs 20 0x218021308210321021b772b682a5b243a2b1b7a1ba71b731b198ba85ba84b384b1849184a8412130) = box12133_10_gram136_run0 :=
  box12133_10_gram136_run0_eq

def box12133_10_gram136 : Tree 12 := .close 20 0x218021308210321021b772b682a5b243a2b1b7a1ba71b731b198ba85ba84b384b1849184a8412130
private theorem box12133_10_gram136_checked : box12133_10_gram136.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram135_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram136_run (by decide +kernel)

private def box12133_10_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram135_right.bind (run row12133Orientation.signs 12 0xa072a2b172b1b2a1ba71ba41b731b498b198ba8491842130))).map Grid.toRows)
private def box12133_10_gram137_run0 : Option (Grid 12) := box12133_10_gram137_run0Rows.map Grid.ofRows
private theorem box12133_10_gram137_run0_eq : (box12133_10_gram135_right.bind (run row12133Orientation.signs 12 0xa072a2b172b1b2a1ba71ba41b731b498b198ba8491842130)) = box12133_10_gram137_run0 := by decide +kernel

private theorem box12133_10_gram137_run : box12133_10_gram135_right.bind (run row12133Orientation.signs 12 0xa072a2b172b1b2a1ba71ba41b731b498b198ba8491842130) = box12133_10_gram137_run0 :=
  box12133_10_gram137_run0_eq

def box12133_10_gram137 : Tree 12 := .close 12 0xa072a2b172b1b2a1ba71ba41b731b498b198ba8491842130
private theorem box12133_10_gram137_checked : box12133_10_gram137.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram135_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram137_run (by decide +kernel)

def box12133_10_gram135 : Tree 12 := .split 7 0xb58032404210b084438140818031 4 8 (81645103894080) box12133_10_gram136 box12133_10_gram137
private theorem box12133_10_gram135_checked : box12133_10_gram135.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram134_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram135_run box12133_10_gram135_left_eq box12133_10_gram135_right_eq box12133_10_gram136_checked box12133_10_gram137_checked

private def box12133_10_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram134_right.bind (run row12133Orientation.signs 5 0xb58090b4b08440818031))).map Grid.toRows)
private def box12133_10_gram138_run0 : Option (Grid 12) := box12133_10_gram138_run0Rows.map Grid.ofRows
private theorem box12133_10_gram138_run0_eq : (box12133_10_gram134_right.bind (run row12133Orientation.signs 5 0xb58090b4b08440818031)) = box12133_10_gram138_run0 := by decide +kernel

private theorem box12133_10_gram138_run : box12133_10_gram134_right.bind (run row12133Orientation.signs 5 0xb58090b4b08440818031) = box12133_10_gram138_run0 :=
  box12133_10_gram138_run0_eq

private def box12133_10_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram138_run0 0 0 4 8 (81645103894080) false).map Grid.toRows)
private def box12133_10_gram138_left : Option (Grid 12) := box12133_10_gram138_leftRows.map Grid.ofRows
private theorem box12133_10_gram138_left_eq : splitChild? row12133Orientation.signs box12133_10_gram138_run0 0 0 4 8 (81645103894080) false = box12133_10_gram138_left := by decide +kernel

private def box12133_10_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram138_run0 0 0 4 8 (81645103894080) true).map Grid.toRows)
private def box12133_10_gram138_right : Option (Grid 12) := box12133_10_gram138_rightRows.map Grid.ofRows
private theorem box12133_10_gram138_right_eq : splitChild? row12133Orientation.signs box12133_10_gram138_run0 0 0 4 8 (81645103894080) true = box12133_10_gram138_right := by decide +kernel

private def box12133_10_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram138_left.bind (run row12133Orientation.signs 32 0x715272b175a1b2a1ba51b7212130321021b772b6b7a651a4b7a1b2a1ba51a25154b8a6b751a4b5a154b8ba8551a4b5a1ba4154b8ba8551a4b1845183b58054b8b4985398b198ba849384b0844381a841))).map Grid.toRows)
private def box12133_10_gram139_run0 : Option (Grid 12) := box12133_10_gram139_run0Rows.map Grid.ofRows
private theorem box12133_10_gram139_run0_eq : (box12133_10_gram138_left.bind (run row12133Orientation.signs 32 0x715272b175a1b2a1ba51b7212130321021b772b6b7a651a4b7a1b2a1ba51a25154b8a6b751a4b5a154b8ba8551a4b5a1ba4154b8ba8551a4b1845183b58054b8b4985398b198ba849384b0844381a841)) = box12133_10_gram139_run0 := by decide +kernel

private def box12133_10_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram139_run0.bind (run row12133Orientation.signs 8 0x715272b175a1b2a1ba51b72121303210))).map Grid.toRows)
private def box12133_10_gram139_run32 : Option (Grid 12) := box12133_10_gram139_run32Rows.map Grid.ofRows
private theorem box12133_10_gram139_run32_eq : (box12133_10_gram139_run0.bind (run row12133Orientation.signs 8 0x715272b175a1b2a1ba51b72121303210)) = box12133_10_gram139_run32 := by decide +kernel

private theorem box12133_10_gram139_run : box12133_10_gram138_left.bind (run row12133Orientation.signs 40 0x715272b175a1b2a1ba51b7212130321021b772b6b7a651a4b7a1b2a1ba51a25154b8a6b751a4b5a154b8ba8551a4b5a1ba4154b8ba8551a4b1845183b58054b8b4985398b198ba849384b0844381a841) = box12133_10_gram139_run32 :=
  run_from_eq row12133Orientation.signs 32 8 0x715272b175a1b2a1ba51b7212130321021b772b6b7a651a4b7a1b2a1ba51a25154b8a6b751a4b5a154b8ba8551a4b5a1ba4154b8ba8551a4b1845183b58054b8b4985398b198ba849384b0844381a841 box12133_10_gram139_run0_eq (box12133_10_gram139_run32_eq)

def box12133_10_gram139 : Tree 12 := .close 40 0x715272b175a1b2a1ba51b7212130321021b772b6b7a651a4b7a1b2a1ba51a25154b8a6b751a4b5a154b8ba8551a4b5a1ba4154b8ba8551a4b1845183b58054b8b4985398b198ba849384b0844381a841
private theorem box12133_10_gram139_checked : box12133_10_gram139.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram138_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram139_run (by decide +kernel)

private def box12133_10_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram138_right.bind (run row12133Orientation.signs 32 0x72b1b731b231b721b3212130321072b621a551a4a2b1b7a1ba71213054b8b5985198ba85b243b7319580b5403240421054b8b498b1985098ba8491849084b04343814081a841))).map Grid.toRows)
private def box12133_10_gram140_run0 : Option (Grid 12) := box12133_10_gram140_run0Rows.map Grid.ofRows
private theorem box12133_10_gram140_run0_eq : (box12133_10_gram138_right.bind (run row12133Orientation.signs 32 0x72b1b731b231b721b3212130321072b621a551a4a2b1b7a1ba71213054b8b5985198ba85b243b7319580b5403240421054b8b498b1985098ba8491849084b04343814081a841)) = box12133_10_gram140_run0 := by decide +kernel

private def box12133_10_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram140_run0.bind (run row12133Orientation.signs 3 0x72b1b731b231))).map Grid.toRows)
private def box12133_10_gram140_run32 : Option (Grid 12) := box12133_10_gram140_run32Rows.map Grid.ofRows
private theorem box12133_10_gram140_run32_eq : (box12133_10_gram140_run0.bind (run row12133Orientation.signs 3 0x72b1b731b231)) = box12133_10_gram140_run32 := by decide +kernel

private theorem box12133_10_gram140_run : box12133_10_gram138_right.bind (run row12133Orientation.signs 35 0x72b1b731b231b721b3212130321072b621a551a4a2b1b7a1ba71213054b8b5985198ba85b243b7319580b5403240421054b8b498b1985098ba8491849084b04343814081a841) = box12133_10_gram140_run32 :=
  run_from_eq row12133Orientation.signs 32 3 0x72b1b731b231b721b3212130321072b621a551a4a2b1b7a1ba71213054b8b5985198ba85b243b7319580b5403240421054b8b498b1985098ba8491849084b04343814081a841 box12133_10_gram140_run0_eq (box12133_10_gram140_run32_eq)

def box12133_10_gram140 : Tree 12 := .close 35 0x72b1b731b231b721b3212130321072b621a551a4a2b1b7a1ba71213054b8b5985198ba85b243b7319580b5403240421054b8b498b1985098ba8491849084b04343814081a841
private theorem box12133_10_gram140_checked : box12133_10_gram140.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram138_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram140_run (by decide +kernel)

def box12133_10_gram138 : Tree 12 := .split 5 0xb58090b4b08440818031 4 8 (81645103894080) box12133_10_gram139 box12133_10_gram140
private theorem box12133_10_gram138_checked : box12133_10_gram138.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram134_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram138_run box12133_10_gram138_left_eq box12133_10_gram138_right_eq box12133_10_gram139_checked box12133_10_gram140_checked

def box12133_10_gram134 : Tree 12 := .split 1 0x42a1 1 8 (140631616471862) box12133_10_gram135 box12133_10_gram138
private theorem box12133_10_gram134_checked : box12133_10_gram134.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram128_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram134_run box12133_10_gram134_left_eq box12133_10_gram134_right_eq box12133_10_gram135_checked box12133_10_gram138_checked

def box12133_10_gram128 : Tree 12 := .split 2 0xba84b498 1 10 (47336463770565) box12133_10_gram129 box12133_10_gram134
theorem box12133_10_gram128_checked : box12133_10_gram128.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram84_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram128_run box12133_10_gram128_left_eq box12133_10_gram128_right_eq box12133_10_gram129_checked box12133_10_gram134_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
