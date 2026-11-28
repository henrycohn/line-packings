module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box07.Bounds

/-! # Gram checks for row 27034 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27034_7_gram73_run : box27034_7_gram3_right.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram3_right :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram3_right

private def box27034_7_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram3_right 0 0 0 6 (88298215859619) false).map Grid.toRows)
private def box27034_7_gram73_left : Option (Grid 12) := box27034_7_gram73_leftRows.map Grid.ofRows
private theorem box27034_7_gram73_left_eq : splitChild? row27034Orientation.signs box27034_7_gram3_right 0 0 0 6 (88298215859619) false = box27034_7_gram73_left := by decide +kernel

private def box27034_7_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram3_right 0 0 0 6 (88298215859619) true).map Grid.toRows)
private def box27034_7_gram73_right : Option (Grid 12) := box27034_7_gram73_rightRows.map Grid.ofRows
private theorem box27034_7_gram73_right_eq : splitChild? row27034Orientation.signs box27034_7_gram3_right 0 0 0 6 (88298215859619) true = box27034_7_gram73_right := by decide +kernel

private def box27034_7_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram73_left.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_7_gram74_run0 : Option (Grid 12) := box27034_7_gram74_run0Rows.map Grid.ofRows
private theorem box27034_7_gram74_run0_eq : (box27034_7_gram73_left.bind (run row27034Orientation.signs 1 0x6140)) = box27034_7_gram74_run0 := by decide +kernel

private theorem box27034_7_gram74_run : box27034_7_gram73_left.bind (run row27034Orientation.signs 1 0x6140) = box27034_7_gram74_run0 :=
  box27034_7_gram74_run0_eq

private def box27034_7_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram74_run0 0 0 0 11 (-29257607385174) false).map Grid.toRows)
private def box27034_7_gram74_left : Option (Grid 12) := box27034_7_gram74_leftRows.map Grid.ofRows
private theorem box27034_7_gram74_left_eq : splitChild? row27034Orientation.signs box27034_7_gram74_run0 0 0 0 11 (-29257607385174) false = box27034_7_gram74_left := by decide +kernel

private def box27034_7_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram74_run0 0 0 0 11 (-29257607385174) true).map Grid.toRows)
private def box27034_7_gram74_right : Option (Grid 12) := box27034_7_gram74_rightRows.map Grid.ofRows
private theorem box27034_7_gram74_right_eq : splitChild? row27034Orientation.signs box27034_7_gram74_run0 0 0 0 11 (-29257607385174) true = box27034_7_gram74_right := by decide +kernel

private def box27034_7_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram74_left.bind (run row27034Orientation.signs 7 0x213042306310321061b021b0b410))).map Grid.toRows)
private def box27034_7_gram75_run0 : Option (Grid 12) := box27034_7_gram75_run0Rows.map Grid.ofRows
private theorem box27034_7_gram75_run0_eq : (box27034_7_gram74_left.bind (run row27034Orientation.signs 7 0x213042306310321061b021b0b410)) = box27034_7_gram75_run0 := by decide +kernel

private theorem box27034_7_gram75_run : box27034_7_gram74_left.bind (run row27034Orientation.signs 7 0x213042306310321061b021b0b410) = box27034_7_gram75_run0 :=
  box27034_7_gram75_run0_eq

private def box27034_7_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram75_run0 0 0 4 6 (-67545793703079) false).map Grid.toRows)
private def box27034_7_gram75_left : Option (Grid 12) := box27034_7_gram75_leftRows.map Grid.ofRows
private theorem box27034_7_gram75_left_eq : splitChild? row27034Orientation.signs box27034_7_gram75_run0 0 0 4 6 (-67545793703079) false = box27034_7_gram75_left := by decide +kernel

private def box27034_7_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram75_run0 0 0 4 6 (-67545793703079) true).map Grid.toRows)
private def box27034_7_gram75_right : Option (Grid 12) := box27034_7_gram75_rightRows.map Grid.ofRows
private theorem box27034_7_gram75_right_eq : splitChild? row27034Orientation.signs box27034_7_gram75_run0 0 0 4 6 (-67545793703079) true = box27034_7_gram75_right := by decide +kernel

private def box27034_7_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram75_left.bind (run row27034Orientation.signs 4 0x6143634063106140))).map Grid.toRows)
private def box27034_7_gram76_run0 : Option (Grid 12) := box27034_7_gram76_run0Rows.map Grid.ofRows
private theorem box27034_7_gram76_run0_eq : (box27034_7_gram75_left.bind (run row27034Orientation.signs 4 0x6143634063106140)) = box27034_7_gram76_run0 := by decide +kernel

private theorem box27034_7_gram76_run : box27034_7_gram75_left.bind (run row27034Orientation.signs 4 0x6143634063106140) = box27034_7_gram76_run0 :=
  box27034_7_gram76_run0_eq

private def box27034_7_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram76_run0 0 0 0 6 (54722408666199) false).map Grid.toRows)
private def box27034_7_gram76_left : Option (Grid 12) := box27034_7_gram76_leftRows.map Grid.ofRows
private theorem box27034_7_gram76_left_eq : splitChild? row27034Orientation.signs box27034_7_gram76_run0 0 0 0 6 (54722408666199) false = box27034_7_gram76_left := by decide +kernel

private def box27034_7_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram76_run0 0 0 0 6 (54722408666199) true).map Grid.toRows)
private def box27034_7_gram76_right : Option (Grid 12) := box27034_7_gram76_rightRows.map Grid.ofRows
private theorem box27034_7_gram76_right_eq : splitChild? row27034Orientation.signs box27034_7_gram76_run0 0 0 0 6 (54722408666199) true = box27034_7_gram76_right := by decide +kernel

private def box27034_7_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram76_left.bind (run row27034Orientation.signs 16 0x4296927676424210429692314231213032109143213032109364216063406140))).map Grid.toRows)
private def box27034_7_gram77_run0 : Option (Grid 12) := box27034_7_gram77_run0Rows.map Grid.ofRows
private theorem box27034_7_gram77_run0_eq : (box27034_7_gram76_left.bind (run row27034Orientation.signs 16 0x4296927676424210429692314231213032109143213032109364216063406140)) = box27034_7_gram77_run0 := by decide +kernel

private theorem box27034_7_gram77_run : box27034_7_gram76_left.bind (run row27034Orientation.signs 16 0x4296927676424210429692314231213032109143213032109364216063406140) = box27034_7_gram77_run0 :=
  box27034_7_gram77_run0_eq

def box27034_7_gram77 : Tree 12 := .close 16 0x4296927676424210429692314231213032109143213032109364216063406140
private theorem box27034_7_gram77_checked : box27034_7_gram77.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram76_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram77_run (by decide +kernel)

private def box27034_7_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram76_right.bind (run row27034Orientation.signs 9 0x321021303210213032104260423121606140))).map Grid.toRows)
private def box27034_7_gram78_run0 : Option (Grid 12) := box27034_7_gram78_run0Rows.map Grid.ofRows
private theorem box27034_7_gram78_run0_eq : (box27034_7_gram76_right.bind (run row27034Orientation.signs 9 0x321021303210213032104260423121606140)) = box27034_7_gram78_run0 := by decide +kernel

private theorem box27034_7_gram78_run : box27034_7_gram76_right.bind (run row27034Orientation.signs 9 0x321021303210213032104260423121606140) = box27034_7_gram78_run0 :=
  box27034_7_gram78_run0_eq

private def box27034_7_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram78_run0 0 0 0 11 (-52857705163089) false).map Grid.toRows)
private def box27034_7_gram78_left : Option (Grid 12) := box27034_7_gram78_leftRows.map Grid.ofRows
private theorem box27034_7_gram78_left_eq : splitChild? row27034Orientation.signs box27034_7_gram78_run0 0 0 0 11 (-52857705163089) false = box27034_7_gram78_left := by decide +kernel

private def box27034_7_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram78_run0 0 0 0 11 (-52857705163089) true).map Grid.toRows)
private def box27034_7_gram78_right : Option (Grid 12) := box27034_7_gram78_rightRows.map Grid.ofRows
private theorem box27034_7_gram78_right_eq : splitChild? row27034Orientation.signs box27034_7_gram78_run0 0 0 0 11 (-52857705163089) true = box27034_7_gram78_right := by decide +kernel

private def box27034_7_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram78_left.bind (run row27034Orientation.signs 32 0x429692b4b964b483423184b0214042104296b48321438043b3403240213092b64296b96484b3b483b340324092b64296b964b483b34092b6b964b483b460b260b320))).map Grid.toRows)
private def box27034_7_gram79_run0 : Option (Grid 12) := box27034_7_gram79_run0Rows.map Grid.ofRows
private theorem box27034_7_gram79_run0_eq : (box27034_7_gram78_left.bind (run row27034Orientation.signs 32 0x429692b4b964b483423184b0214042104296b48321438043b3403240213092b64296b96484b3b483b340324092b64296b964b483b34092b6b964b483b460b260b320)) = box27034_7_gram79_run0 := by decide +kernel

private def box27034_7_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram79_run0.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_7_gram79_run32 : Option (Grid 12) := box27034_7_gram79_run32Rows.map Grid.ofRows
private theorem box27034_7_gram79_run32_eq : (box27034_7_gram79_run0.bind (run row27034Orientation.signs 1 0x4296)) = box27034_7_gram79_run32 := by decide +kernel

private theorem box27034_7_gram79_run : box27034_7_gram78_left.bind (run row27034Orientation.signs 33 0x429692b4b964b483423184b0214042104296b48321438043b3403240213092b64296b96484b3b483b340324092b64296b964b483b34092b6b964b483b460b260b320) = box27034_7_gram79_run32 :=
  run_from_eq row27034Orientation.signs 32 1 0x429692b4b964b483423184b0214042104296b48321438043b3403240213092b64296b96484b3b483b340324092b64296b964b483b34092b6b964b483b460b260b320 box27034_7_gram79_run0_eq (box27034_7_gram79_run32_eq)

def box27034_7_gram79 : Tree 12 := .close 33 0x429692b4b964b483423184b0214042104296b48321438043b3403240213092b64296b96484b3b483b340324092b64296b964b483b34092b6b964b483b460b260b320
private theorem box27034_7_gram79_checked : box27034_7_gram79.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram78_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram79_run (by decide +kernel)

private def box27034_7_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram78_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_7_gram80_run0 : Option (Grid 12) := box27034_7_gram80_run0Rows.map Grid.ofRows
private theorem box27034_7_gram80_run0_eq : (box27034_7_gram78_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_7_gram80_run0 := by decide +kernel

private theorem box27034_7_gram80_run : box27034_7_gram78_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_7_gram80_run0 :=
  box27034_7_gram80_run0_eq

private def box27034_7_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram80_run0 0 0 4 6 (-90745389818229) false).map Grid.toRows)
private def box27034_7_gram80_left : Option (Grid 12) := box27034_7_gram80_leftRows.map Grid.ofRows
private theorem box27034_7_gram80_left_eq : splitChild? row27034Orientation.signs box27034_7_gram80_run0 0 0 4 6 (-90745389818229) false = box27034_7_gram80_left := by decide +kernel

private def box27034_7_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram80_run0 0 0 4 6 (-90745389818229) true).map Grid.toRows)
private def box27034_7_gram80_right : Option (Grid 12) := box27034_7_gram80_rightRows.map Grid.ofRows
private theorem box27034_7_gram80_right_eq : splitChild? row27034Orientation.signs box27034_7_gram80_run0 0 0 4 6 (-90745389818229) true = box27034_7_gram80_right := by decide +kernel

private def box27034_7_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram80_left.bind (run row27034Orientation.signs 7 0xb0949064906292b690b6b964b460))).map Grid.toRows)
private def box27034_7_gram81_run0 : Option (Grid 12) := box27034_7_gram81_run0Rows.map Grid.ofRows
private theorem box27034_7_gram81_run0_eq : (box27034_7_gram80_left.bind (run row27034Orientation.signs 7 0xb0949064906292b690b6b964b460)) = box27034_7_gram81_run0 := by decide +kernel

private theorem box27034_7_gram81_run : box27034_7_gram80_left.bind (run row27034Orientation.signs 7 0xb0949064906292b690b6b964b460) = box27034_7_gram81_run0 :=
  box27034_7_gram81_run0_eq

def box27034_7_gram81 : Tree 12 := .close 7 0xb0949064906292b690b6b964b460
private theorem box27034_7_gram81_checked : box27034_7_gram81.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram80_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram81_run (by decide +kernel)

private def box27034_7_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram80_right.bind (run row27034Orientation.signs 9 0x2140213032104296926442b0b46021606140))).map Grid.toRows)
private def box27034_7_gram82_run0 : Option (Grid 12) := box27034_7_gram82_run0Rows.map Grid.ofRows
private theorem box27034_7_gram82_run0_eq : (box27034_7_gram80_right.bind (run row27034Orientation.signs 9 0x2140213032104296926442b0b46021606140)) = box27034_7_gram82_run0 := by decide +kernel

private theorem box27034_7_gram82_run : box27034_7_gram80_right.bind (run row27034Orientation.signs 9 0x2140213032104296926442b0b46021606140) = box27034_7_gram82_run0 :=
  box27034_7_gram82_run0_eq

def box27034_7_gram82 : Tree 12 := .close 9 0x2140213032104296926442b0b46021606140
private theorem box27034_7_gram82_checked : box27034_7_gram82.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram80_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram82_run (by decide +kernel)

def box27034_7_gram80 : Tree 12 := .split 1 0xb260 4 6 (-90745389818229) box27034_7_gram81 box27034_7_gram82
private theorem box27034_7_gram80_checked : box27034_7_gram80.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram78_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram80_run box27034_7_gram80_left_eq box27034_7_gram80_right_eq box27034_7_gram81_checked box27034_7_gram82_checked

def box27034_7_gram78 : Tree 12 := .split 9 0x321021303210213032104260423121606140 0 11 (-52857705163089) box27034_7_gram79 box27034_7_gram80
private theorem box27034_7_gram78_checked : box27034_7_gram78.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram76_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram78_run box27034_7_gram78_left_eq box27034_7_gram78_right_eq box27034_7_gram79_checked box27034_7_gram80_checked

def box27034_7_gram76 : Tree 12 := .split 4 0x6143634063106140 0 6 (54722408666199) box27034_7_gram77 box27034_7_gram78
private theorem box27034_7_gram76_checked : box27034_7_gram76.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram75_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram76_run box27034_7_gram76_left_eq box27034_7_gram76_right_eq box27034_7_gram77_checked box27034_7_gram78_checked

private def box27034_7_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram75_right.bind (run row27034Orientation.signs 19 0x9143934190313210914393412130321091439341904191439341914321606140936461436340))).map Grid.toRows)
private def box27034_7_gram83_run0 : Option (Grid 12) := box27034_7_gram83_run0Rows.map Grid.ofRows
private theorem box27034_7_gram83_run0_eq : (box27034_7_gram75_right.bind (run row27034Orientation.signs 19 0x9143934190313210914393412130321091439341904191439341914321606140936461436340)) = box27034_7_gram83_run0 := by decide +kernel

private theorem box27034_7_gram83_run : box27034_7_gram75_right.bind (run row27034Orientation.signs 19 0x9143934190313210914393412130321091439341904191439341914321606140936461436340) = box27034_7_gram83_run0 :=
  box27034_7_gram83_run0_eq

private def box27034_7_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram83_run0 0 0 0 6 (54722408666199) false).map Grid.toRows)
private def box27034_7_gram83_left : Option (Grid 12) := box27034_7_gram83_leftRows.map Grid.ofRows
private theorem box27034_7_gram83_left_eq : splitChild? row27034Orientation.signs box27034_7_gram83_run0 0 0 0 6 (54722408666199) false = box27034_7_gram83_left := by decide +kernel

private def box27034_7_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram83_run0 0 0 0 6 (54722408666199) true).map Grid.toRows)
private def box27034_7_gram83_right : Option (Grid 12) := box27034_7_gram83_rightRows.map Grid.ofRows
private theorem box27034_7_gram83_right_eq : splitChild? row27034Orientation.signs box27034_7_gram83_run0 0 0 0 6 (54722408666199) true = box27034_7_gram83_right := by decide +kernel

private def box27034_7_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram83_left.bind (run row27034Orientation.signs 5 0x31949162923121606120))).map Grid.toRows)
private def box27034_7_gram84_run0 : Option (Grid 12) := box27034_7_gram84_run0Rows.map Grid.ofRows
private theorem box27034_7_gram84_run0_eq : (box27034_7_gram83_left.bind (run row27034Orientation.signs 5 0x31949162923121606120)) = box27034_7_gram84_run0 := by decide +kernel

private theorem box27034_7_gram84_run : box27034_7_gram83_left.bind (run row27034Orientation.signs 5 0x31949162923121606120) = box27034_7_gram84_run0 :=
  box27034_7_gram84_run0_eq

def box27034_7_gram84 : Tree 12 := .close 5 0x31949162923121606120
private theorem box27034_7_gram84_checked : box27034_7_gram84.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram83_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram84_run (by decide +kernel)

private def box27034_7_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram83_right.bind (run row27034Orientation.signs 9 0x914091309310904390629341923121606140))).map Grid.toRows)
private def box27034_7_gram85_run0 : Option (Grid 12) := box27034_7_gram85_run0Rows.map Grid.ofRows
private theorem box27034_7_gram85_run0_eq : (box27034_7_gram83_right.bind (run row27034Orientation.signs 9 0x914091309310904390629341923121606140)) = box27034_7_gram85_run0 := by decide +kernel

private theorem box27034_7_gram85_run : box27034_7_gram83_right.bind (run row27034Orientation.signs 9 0x914091309310904390629341923121606140) = box27034_7_gram85_run0 :=
  box27034_7_gram85_run0_eq

def box27034_7_gram85 : Tree 12 := .close 9 0x914091309310904390629341923121606140
private theorem box27034_7_gram85_checked : box27034_7_gram85.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram83_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram85_run (by decide +kernel)

def box27034_7_gram83 : Tree 12 := .split 19 0x9143934190313210914393412130321091439341904191439341914321606140936461436340 0 6 (54722408666199) box27034_7_gram84 box27034_7_gram85
private theorem box27034_7_gram83_checked : box27034_7_gram83.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram75_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram83_run box27034_7_gram83_left_eq box27034_7_gram83_right_eq box27034_7_gram84_checked box27034_7_gram85_checked

def box27034_7_gram75 : Tree 12 := .split 7 0x213042306310321061b021b0b410 4 6 (-67545793703079) box27034_7_gram76 box27034_7_gram83
private theorem box27034_7_gram75_checked : box27034_7_gram75.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram74_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram75_run box27034_7_gram75_left_eq box27034_7_gram75_right_eq box27034_7_gram76_checked box27034_7_gram83_checked

private def box27034_7_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram74_right.bind (run row27034Orientation.signs 4 0x65b050b1b430b410))).map Grid.toRows)
private def box27034_7_gram86_run0 : Option (Grid 12) := box27034_7_gram86_run0Rows.map Grid.ofRows
private theorem box27034_7_gram86_run0_eq : (box27034_7_gram74_right.bind (run row27034Orientation.signs 4 0x65b050b1b430b410)) = box27034_7_gram86_run0 := by decide +kernel

private theorem box27034_7_gram86_run : box27034_7_gram74_right.bind (run row27034Orientation.signs 4 0x65b050b1b430b410) = box27034_7_gram86_run0 :=
  box27034_7_gram86_run0_eq

private def box27034_7_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram86_run0 0 0 4 6 (-67545793703079) false).map Grid.toRows)
private def box27034_7_gram86_left : Option (Grid 12) := box27034_7_gram86_leftRows.map Grid.ofRows
private theorem box27034_7_gram86_left_eq : splitChild? row27034Orientation.signs box27034_7_gram86_run0 0 0 4 6 (-67545793703079) false = box27034_7_gram86_left := by decide +kernel

private def box27034_7_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram86_run0 0 0 4 6 (-67545793703079) true).map Grid.toRows)
private def box27034_7_gram86_right : Option (Grid 12) := box27034_7_gram86_rightRows.map Grid.ofRows
private theorem box27034_7_gram86_right_eq : splitChild? row27034Orientation.signs box27034_7_gram86_run0 0 0 4 6 (-67545793703079) true = box27034_7_gram86_right := by decide +kernel

private def box27034_7_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram86_left.bind (run row27034Orientation.signs 30 0x906292b690b460b4b964b26464b042b0b260b45090b660b4b964504154b0b450504154b0b450504154b0546065b04230321050b121b0b140b496b460))).map Grid.toRows)
private def box27034_7_gram87_run0 : Option (Grid 12) := box27034_7_gram87_run0Rows.map Grid.ofRows
private theorem box27034_7_gram87_run0_eq : (box27034_7_gram86_left.bind (run row27034Orientation.signs 30 0x906292b690b460b4b964b26464b042b0b260b45090b660b4b964504154b0b450504154b0b450504154b0546065b04230321050b121b0b140b496b460)) = box27034_7_gram87_run0 := by decide +kernel

private theorem box27034_7_gram87_run : box27034_7_gram86_left.bind (run row27034Orientation.signs 30 0x906292b690b460b4b964b26464b042b0b260b45090b660b4b964504154b0b450504154b0b450504154b0546065b04230321050b121b0b140b496b460) = box27034_7_gram87_run0 :=
  box27034_7_gram87_run0_eq

def box27034_7_gram87 : Tree 12 := .close 30 0x906292b690b460b4b964b26464b042b0b260b45090b660b4b964504154b0b450504154b0b450504154b0546065b04230321050b121b0b140b496b460
private theorem box27034_7_gram87_checked : box27034_7_gram87.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram86_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram87_run (by decide +kernel)

private def box27034_7_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram86_right.bind (run row27034Orientation.signs 10 0xb05450b3b053504154b05460b3405041b4605460))).map Grid.toRows)
private def box27034_7_gram88_run0 : Option (Grid 12) := box27034_7_gram88_run0Rows.map Grid.ofRows
private theorem box27034_7_gram88_run0_eq : (box27034_7_gram86_right.bind (run row27034Orientation.signs 10 0xb05450b3b053504154b05460b3405041b4605460)) = box27034_7_gram88_run0 := by decide +kernel

private theorem box27034_7_gram88_run : box27034_7_gram86_right.bind (run row27034Orientation.signs 10 0xb05450b3b053504154b05460b3405041b4605460) = box27034_7_gram88_run0 :=
  box27034_7_gram88_run0_eq

def box27034_7_gram88 : Tree 12 := .close 10 0xb05450b3b053504154b05460b3405041b4605460
private theorem box27034_7_gram88_checked : box27034_7_gram88.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram86_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram88_run (by decide +kernel)

def box27034_7_gram86 : Tree 12 := .split 4 0x65b050b1b430b410 4 6 (-67545793703079) box27034_7_gram87 box27034_7_gram88
private theorem box27034_7_gram86_checked : box27034_7_gram86.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram74_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram86_run box27034_7_gram86_left_eq box27034_7_gram86_right_eq box27034_7_gram87_checked box27034_7_gram88_checked

def box27034_7_gram74 : Tree 12 := .split 1 0x6140 0 11 (-29257607385174) box27034_7_gram75 box27034_7_gram86
private theorem box27034_7_gram74_checked : box27034_7_gram74.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram73_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram74_run box27034_7_gram74_left_eq box27034_7_gram74_right_eq box27034_7_gram75_checked box27034_7_gram86_checked

private theorem box27034_7_gram89_run : box27034_7_gram73_right.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram73_right :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram73_right

private def box27034_7_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram73_right 0 0 0 11 (-29257607385174) false).map Grid.toRows)
private def box27034_7_gram89_left : Option (Grid 12) := box27034_7_gram89_leftRows.map Grid.ofRows
private theorem box27034_7_gram89_left_eq : splitChild? row27034Orientation.signs box27034_7_gram73_right 0 0 0 11 (-29257607385174) false = box27034_7_gram89_left := by decide +kernel

private def box27034_7_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram73_right 0 0 0 11 (-29257607385174) true).map Grid.toRows)
private def box27034_7_gram89_right : Option (Grid 12) := box27034_7_gram89_rightRows.map Grid.ofRows
private theorem box27034_7_gram89_right_eq : splitChild? row27034Orientation.signs box27034_7_gram73_right 0 0 0 11 (-29257607385174) true = box27034_7_gram89_right := by decide +kernel

private def box27034_7_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram89_left.bind (run row27034Orientation.signs 12 0x42302130321060b2b26021306310321060b261b021b0b210))).map Grid.toRows)
private def box27034_7_gram90_run0 : Option (Grid 12) := box27034_7_gram90_run0Rows.map Grid.ofRows
private theorem box27034_7_gram90_run0_eq : (box27034_7_gram89_left.bind (run row27034Orientation.signs 12 0x42302130321060b2b26021306310321060b261b021b0b210)) = box27034_7_gram90_run0 := by decide +kernel

private theorem box27034_7_gram90_run : box27034_7_gram89_left.bind (run row27034Orientation.signs 12 0x42302130321060b2b26021306310321060b261b021b0b210) = box27034_7_gram90_run0 :=
  box27034_7_gram90_run0_eq

private def box27034_7_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram90_run0 0 0 4 6 (-67545793703079) false).map Grid.toRows)
private def box27034_7_gram90_left : Option (Grid 12) := box27034_7_gram90_leftRows.map Grid.ofRows
private theorem box27034_7_gram90_left_eq : splitChild? row27034Orientation.signs box27034_7_gram90_run0 0 0 4 6 (-67545793703079) false = box27034_7_gram90_left := by decide +kernel

private def box27034_7_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram90_run0 0 0 4 6 (-67545793703079) true).map Grid.toRows)
private def box27034_7_gram90_right : Option (Grid 12) := box27034_7_gram90_rightRows.map Grid.ofRows
private theorem box27034_7_gram90_right_eq : splitChild? row27034Orientation.signs box27034_7_gram90_run0 0 0 4 6 (-67545793703079) true = box27034_7_gram90_right := by decide +kernel

private def box27034_7_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram90_left.bind (run row27034Orientation.signs 1 0xb460))).map Grid.toRows)
private def box27034_7_gram91_run0 : Option (Grid 12) := box27034_7_gram91_run0Rows.map Grid.ofRows
private theorem box27034_7_gram91_run0_eq : (box27034_7_gram90_left.bind (run row27034Orientation.signs 1 0xb460)) = box27034_7_gram91_run0 := by decide +kernel

private theorem box27034_7_gram91_run : box27034_7_gram90_left.bind (run row27034Orientation.signs 1 0xb460) = box27034_7_gram91_run0 :=
  box27034_7_gram91_run0_eq

private def box27034_7_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram91_run0 0 0 0 11 (-52857705163089) false).map Grid.toRows)
private def box27034_7_gram91_left : Option (Grid 12) := box27034_7_gram91_leftRows.map Grid.ofRows
private theorem box27034_7_gram91_left_eq : splitChild? row27034Orientation.signs box27034_7_gram91_run0 0 0 0 11 (-52857705163089) false = box27034_7_gram91_left := by decide +kernel

private def box27034_7_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram91_run0 0 0 0 11 (-52857705163089) true).map Grid.toRows)
private def box27034_7_gram91_right : Option (Grid 12) := box27034_7_gram91_rightRows.map Grid.ofRows
private theorem box27034_7_gram91_right_eq : splitChild? row27034Orientation.signs box27034_7_gram91_run0 0 0 0 11 (-52857705163089) true = box27034_7_gram91_right := by decide +kernel

private def box27034_7_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram91_left.bind (run row27034Orientation.signs 27 0x429692646420429692b6b964b483b2604260b340b48360b2b260b340b48360b2b260b340b48360b2b260b34060b2423121b0b460b410))).map Grid.toRows)
private def box27034_7_gram92_run0 : Option (Grid 12) := box27034_7_gram92_run0Rows.map Grid.ofRows
private theorem box27034_7_gram92_run0_eq : (box27034_7_gram91_left.bind (run row27034Orientation.signs 27 0x429692646420429692b6b964b483b2604260b340b48360b2b260b340b48360b2b260b340b48360b2b260b34060b2423121b0b460b410)) = box27034_7_gram92_run0 := by decide +kernel

private theorem box27034_7_gram92_run : box27034_7_gram91_left.bind (run row27034Orientation.signs 27 0x429692646420429692b6b964b483b2604260b340b48360b2b260b340b48360b2b260b340b48360b2b260b34060b2423121b0b460b410) = box27034_7_gram92_run0 :=
  box27034_7_gram92_run0_eq

def box27034_7_gram92 : Tree 12 := .close 27 0x429692646420429692b6b964b483b2604260b340b48360b2b260b340b48360b2b260b340b48360b2b260b34060b2423121b0b460b410
private theorem box27034_7_gram92_checked : box27034_7_gram92.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram91_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram92_run (by decide +kernel)

private def box27034_7_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram91_right.bind (run row27034Orientation.signs 4 0x60b242b0b260b410))).map Grid.toRows)
private def box27034_7_gram93_run0 : Option (Grid 12) := box27034_7_gram93_run0Rows.map Grid.ofRows
private theorem box27034_7_gram93_run0_eq : (box27034_7_gram91_right.bind (run row27034Orientation.signs 4 0x60b242b0b260b410)) = box27034_7_gram93_run0 := by decide +kernel

private theorem box27034_7_gram93_run : box27034_7_gram91_right.bind (run row27034Orientation.signs 4 0x60b242b0b260b410) = box27034_7_gram93_run0 :=
  box27034_7_gram93_run0_eq

private def box27034_7_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram93_run0 0 0 4 6 (-90745389818229) false).map Grid.toRows)
private def box27034_7_gram93_left : Option (Grid 12) := box27034_7_gram93_leftRows.map Grid.ofRows
private theorem box27034_7_gram93_left_eq : splitChild? row27034Orientation.signs box27034_7_gram93_run0 0 0 4 6 (-90745389818229) false = box27034_7_gram93_left := by decide +kernel

private def box27034_7_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram93_run0 0 0 4 6 (-90745389818229) true).map Grid.toRows)
private def box27034_7_gram93_right : Option (Grid 12) := box27034_7_gram93_rightRows.map Grid.ofRows
private theorem box27034_7_gram93_right_eq : splitChild? row27034Orientation.signs box27034_7_gram93_run0 0 0 4 6 (-90745389818229) true = box27034_7_gram93_right := by decide +kernel

private def box27034_7_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram93_left.bind (run row27034Orientation.signs 6 0x6420429692b6b964b4604260))).map Grid.toRows)
private def box27034_7_gram94_run0 : Option (Grid 12) := box27034_7_gram94_run0Rows.map Grid.ofRows
private theorem box27034_7_gram94_run0_eq : (box27034_7_gram93_left.bind (run row27034Orientation.signs 6 0x6420429692b6b964b4604260)) = box27034_7_gram94_run0 := by decide +kernel

private theorem box27034_7_gram94_run : box27034_7_gram93_left.bind (run row27034Orientation.signs 6 0x6420429692b6b964b4604260) = box27034_7_gram94_run0 :=
  box27034_7_gram94_run0_eq

def box27034_7_gram94 : Tree 12 := .close 6 0x6420429692b6b964b4604260
private theorem box27034_7_gram94_checked : box27034_7_gram94.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram93_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram94_run (by decide +kernel)

private def box27034_7_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram93_right.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_7_gram95_run0 : Option (Grid 12) := box27034_7_gram95_run0Rows.map Grid.ofRows
private theorem box27034_7_gram95_run0_eq : (box27034_7_gram93_right.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_7_gram95_run0 := by decide +kernel

private theorem box27034_7_gram95_run : box27034_7_gram93_right.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_7_gram95_run0 :=
  box27034_7_gram95_run0_eq

def box27034_7_gram95 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_7_gram95_checked : box27034_7_gram95.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram93_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram95_run (by decide +kernel)

def box27034_7_gram93 : Tree 12 := .split 4 0x60b242b0b260b410 4 6 (-90745389818229) box27034_7_gram94 box27034_7_gram95
private theorem box27034_7_gram93_checked : box27034_7_gram93.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram91_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram93_run box27034_7_gram93_left_eq box27034_7_gram93_right_eq box27034_7_gram94_checked box27034_7_gram95_checked

def box27034_7_gram91 : Tree 12 := .split 1 0xb460 0 11 (-52857705163089) box27034_7_gram92 box27034_7_gram93
private theorem box27034_7_gram91_checked : box27034_7_gram91.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram90_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram91_run box27034_7_gram91_left_eq box27034_7_gram91_right_eq box27034_7_gram92_checked box27034_7_gram93_checked

private theorem box27034_7_gram96_run : box27034_7_gram90_right.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram90_right :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram90_right

private def box27034_7_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram90_right 0 0 0 11 (-52857705163089) false).map Grid.toRows)
private def box27034_7_gram96_left : Option (Grid 12) := box27034_7_gram96_leftRows.map Grid.ofRows
private theorem box27034_7_gram96_left_eq : splitChild? row27034Orientation.signs box27034_7_gram90_right 0 0 0 11 (-52857705163089) false = box27034_7_gram96_left := by decide +kernel

private def box27034_7_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram90_right 0 0 0 11 (-52857705163089) true).map Grid.toRows)
private def box27034_7_gram96_right : Option (Grid 12) := box27034_7_gram96_rightRows.map Grid.ofRows
private theorem box27034_7_gram96_right_eq : splitChild? row27034Orientation.signs box27034_7_gram90_right 0 0 0 11 (-52857705163089) true = box27034_7_gram96_right := by decide +kernel

private def box27034_7_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram96_left.bind (run row27034Orientation.signs 32 0x30b8b38686b480b4b364b06484b3b4838643804184b0b460b340b483804360b284b0b260b340634084b3b4838043b460b34084b3b48360b2b460b260b340b48360b2b460b260b340b48360b2b260b320321060b2b2602130321060b221b0b260b410))).map Grid.toRows)
private def box27034_7_gram97_run0 : Option (Grid 12) := box27034_7_gram97_run0Rows.map Grid.ofRows
private theorem box27034_7_gram97_run0_eq : (box27034_7_gram96_left.bind (run row27034Orientation.signs 32 0x30b8b38686b480b4b364b06484b3b4838643804184b0b460b340b483804360b284b0b260b340634084b3b4838043b460b34084b3b48360b2b460b260b340b48360b2b460b260b340b48360b2b260b320321060b2b2602130321060b221b0b260b410)) = box27034_7_gram97_run0 := by decide +kernel

private def box27034_7_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram97_run0.bind (run row27034Orientation.signs 17 0x30b8b38686b480b4b364b06484b3b4838643804184b0b460b340b483804360b284b0))).map Grid.toRows)
private def box27034_7_gram97_run32 : Option (Grid 12) := box27034_7_gram97_run32Rows.map Grid.ofRows
private theorem box27034_7_gram97_run32_eq : (box27034_7_gram97_run0.bind (run row27034Orientation.signs 17 0x30b8b38686b480b4b364b06484b3b4838643804184b0b460b340b483804360b284b0)) = box27034_7_gram97_run32 := by decide +kernel

private theorem box27034_7_gram97_run : box27034_7_gram96_left.bind (run row27034Orientation.signs 49 0x30b8b38686b480b4b364b06484b3b4838643804184b0b460b340b483804360b284b0b260b340634084b3b4838043b460b34084b3b48360b2b460b260b340b48360b2b460b260b340b48360b2b260b320321060b2b2602130321060b221b0b260b410) = box27034_7_gram97_run32 :=
  run_from_eq row27034Orientation.signs 32 17 0x30b8b38686b480b4b364b06484b3b4838643804184b0b460b340b483804360b284b0b260b340634084b3b4838043b460b34084b3b48360b2b460b260b340b48360b2b460b260b340b48360b2b260b320321060b2b2602130321060b221b0b260b410 box27034_7_gram97_run0_eq (box27034_7_gram97_run32_eq)

def box27034_7_gram97 : Tree 12 := .close 49 0x30b8b38686b480b4b364b06484b3b4838643804184b0b460b340b483804360b284b0b260b340634084b3b4838043b460b34084b3b48360b2b460b260b340b48360b2b460b260b340b48360b2b260b320321060b2b2602130321060b221b0b260b410
private theorem box27034_7_gram97_checked : box27034_7_gram97.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram96_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram97_run (by decide +kernel)

private def box27034_7_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram96_right.bind (run row27034Orientation.signs 23 0x60b2b260213060b232b0b260b340b32060b232b0b460b260b34060b2b460b260b320321060b2423121b0b260b410))).map Grid.toRows)
private def box27034_7_gram98_run0 : Option (Grid 12) := box27034_7_gram98_run0Rows.map Grid.ofRows
private theorem box27034_7_gram98_run0_eq : (box27034_7_gram96_right.bind (run row27034Orientation.signs 23 0x60b2b260213060b232b0b260b340b32060b232b0b460b260b34060b2b460b260b320321060b2423121b0b260b410)) = box27034_7_gram98_run0 := by decide +kernel

private theorem box27034_7_gram98_run : box27034_7_gram96_right.bind (run row27034Orientation.signs 23 0x60b2b260213060b232b0b260b340b32060b232b0b460b260b34060b2b460b260b320321060b2423121b0b260b410) = box27034_7_gram98_run0 :=
  box27034_7_gram98_run0_eq

private def box27034_7_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram98_run0 0 0 4 6 (-44346197587930) false).map Grid.toRows)
private def box27034_7_gram98_left : Option (Grid 12) := box27034_7_gram98_leftRows.map Grid.ofRows
private theorem box27034_7_gram98_left_eq : splitChild? row27034Orientation.signs box27034_7_gram98_run0 0 0 4 6 (-44346197587930) false = box27034_7_gram98_left := by decide +kernel

private def box27034_7_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram98_run0 0 0 4 6 (-44346197587930) true).map Grid.toRows)
private def box27034_7_gram98_right : Option (Grid 12) := box27034_7_gram98_rightRows.map Grid.ofRows
private theorem box27034_7_gram98_right_eq : splitChild? row27034Orientation.signs box27034_7_gram98_run0 0 0 4 6 (-44346197587930) true = box27034_7_gram98_right := by decide +kernel

private def box27034_7_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram98_left.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_7_gram99_run0 : Option (Grid 12) := box27034_7_gram99_run0Rows.map Grid.ofRows
private theorem box27034_7_gram99_run0_eq : (box27034_7_gram98_left.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_7_gram99_run0 := by decide +kernel

private theorem box27034_7_gram99_run : box27034_7_gram98_left.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_7_gram99_run0 :=
  box27034_7_gram99_run0_eq

def box27034_7_gram99 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_7_gram99_checked : box27034_7_gram99.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram98_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram99_run (by decide +kernel)

private def box27034_7_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram98_right.bind (run row27034Orientation.signs 17 0x93419340914390439362906293413240321042969264916490644260216063406140))).map Grid.toRows)
private def box27034_7_gram100_run0 : Option (Grid 12) := box27034_7_gram100_run0Rows.map Grid.ofRows
private theorem box27034_7_gram100_run0_eq : (box27034_7_gram98_right.bind (run row27034Orientation.signs 17 0x93419340914390439362906293413240321042969264916490644260216063406140)) = box27034_7_gram100_run0 := by decide +kernel

private theorem box27034_7_gram100_run : box27034_7_gram98_right.bind (run row27034Orientation.signs 17 0x93419340914390439362906293413240321042969264916490644260216063406140) = box27034_7_gram100_run0 :=
  box27034_7_gram100_run0_eq

def box27034_7_gram100 : Tree 12 := .close 17 0x93419340914390439362906293413240321042969264916490644260216063406140
private theorem box27034_7_gram100_checked : box27034_7_gram100.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram98_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram100_run (by decide +kernel)

def box27034_7_gram98 : Tree 12 := .split 23 0x60b2b260213060b232b0b260b340b32060b232b0b460b260b34060b2b460b260b320321060b2423121b0b260b410 4 6 (-44346197587930) box27034_7_gram99 box27034_7_gram100
private theorem box27034_7_gram98_checked : box27034_7_gram98.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram96_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram98_run box27034_7_gram98_left_eq box27034_7_gram98_right_eq box27034_7_gram99_checked box27034_7_gram100_checked

def box27034_7_gram96 : Tree 12 := .split 0 0x0 0 11 (-52857705163089) box27034_7_gram97 box27034_7_gram98
private theorem box27034_7_gram96_checked : box27034_7_gram96.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram90_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram96_run box27034_7_gram96_left_eq box27034_7_gram96_right_eq box27034_7_gram97_checked box27034_7_gram98_checked

def box27034_7_gram90 : Tree 12 := .split 12 0x42302130321060b2b26021306310321060b261b021b0b210 4 6 (-67545793703079) box27034_7_gram91 box27034_7_gram96
private theorem box27034_7_gram90_checked : box27034_7_gram90.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram89_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram90_run box27034_7_gram90_left_eq box27034_7_gram90_right_eq box27034_7_gram91_checked box27034_7_gram96_checked

private def box27034_7_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram89_right.bind (run row27034Orientation.signs 3 0x60b261b0b410))).map Grid.toRows)
private def box27034_7_gram101_run0 : Option (Grid 12) := box27034_7_gram101_run0Rows.map Grid.ofRows
private theorem box27034_7_gram101_run0_eq : (box27034_7_gram89_right.bind (run row27034Orientation.signs 3 0x60b261b0b410)) = box27034_7_gram101_run0 := by decide +kernel

private theorem box27034_7_gram101_run : box27034_7_gram89_right.bind (run row27034Orientation.signs 3 0x60b261b0b410) = box27034_7_gram101_run0 :=
  box27034_7_gram101_run0_eq

private def box27034_7_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram101_run0 0 0 4 6 (-67545793703079) false).map Grid.toRows)
private def box27034_7_gram101_left : Option (Grid 12) := box27034_7_gram101_leftRows.map Grid.ofRows
private theorem box27034_7_gram101_left_eq : splitChild? row27034Orientation.signs box27034_7_gram101_run0 0 0 4 6 (-67545793703079) false = box27034_7_gram101_left := by decide +kernel

private def box27034_7_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram101_run0 0 0 4 6 (-67545793703079) true).map Grid.toRows)
private def box27034_7_gram101_right : Option (Grid 12) := box27034_7_gram101_rightRows.map Grid.ofRows
private theorem box27034_7_gram101_right_eq : splitChild? row27034Orientation.signs box27034_7_gram101_run0 0 0 4 6 (-67545793703079) true = box27034_7_gram101_right := by decide +kernel

private def box27034_7_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram101_left.bind (run row27034Orientation.signs 2 0x42966140))).map Grid.toRows)
private def box27034_7_gram102_run0 : Option (Grid 12) := box27034_7_gram102_run0Rows.map Grid.ofRows
private theorem box27034_7_gram102_run0_eq : (box27034_7_gram101_left.bind (run row27034Orientation.signs 2 0x42966140)) = box27034_7_gram102_run0 := by decide +kernel

private theorem box27034_7_gram102_run : box27034_7_gram101_left.bind (run row27034Orientation.signs 2 0x42966140) = box27034_7_gram102_run0 :=
  box27034_7_gram102_run0_eq

private def box27034_7_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram102_run0 0 0 0 6 (121212893170728) false).map Grid.toRows)
private def box27034_7_gram102_left : Option (Grid 12) := box27034_7_gram102_leftRows.map Grid.ofRows
private theorem box27034_7_gram102_left_eq : splitChild? row27034Orientation.signs box27034_7_gram102_run0 0 0 0 6 (121212893170728) false = box27034_7_gram102_left := by decide +kernel

private def box27034_7_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram102_run0 0 0 0 6 (121212893170728) true).map Grid.toRows)
private def box27034_7_gram102_right : Option (Grid 12) := box27034_7_gram102_rightRows.map Grid.ofRows
private theorem box27034_7_gram102_right_eq : splitChild? row27034Orientation.signs box27034_7_gram102_run0 0 0 0 6 (121212893170728) true = box27034_7_gram102_right := by decide +kernel

private def box27034_7_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram102_left.bind (run row27034Orientation.signs 4 0x9364b46063406310))).map Grid.toRows)
private def box27034_7_gram103_run0 : Option (Grid 12) := box27034_7_gram103_run0Rows.map Grid.ofRows
private theorem box27034_7_gram103_run0_eq : (box27034_7_gram102_left.bind (run row27034Orientation.signs 4 0x9364b46063406310)) = box27034_7_gram103_run0 := by decide +kernel

private theorem box27034_7_gram103_run : box27034_7_gram102_left.bind (run row27034Orientation.signs 4 0x9364b46063406310) = box27034_7_gram103_run0 :=
  box27034_7_gram103_run0_eq

private def box27034_7_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram103_run0 0 0 0 11 (-5657509607259) false).map Grid.toRows)
private def box27034_7_gram103_left : Option (Grid 12) := box27034_7_gram103_leftRows.map Grid.ofRows
private theorem box27034_7_gram103_left_eq : splitChild? row27034Orientation.signs box27034_7_gram103_run0 0 0 0 11 (-5657509607259) false = box27034_7_gram103_left := by decide +kernel

private def box27034_7_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram103_run0 0 0 0 11 (-5657509607259) true).map Grid.toRows)
private def box27034_7_gram103_right : Option (Grid 12) := box27034_7_gram103_rightRows.map Grid.ofRows
private theorem box27034_7_gram103_right_eq : splitChild? row27034Orientation.signs box27034_7_gram103_run0 0 0 0 11 (-5657509607259) true = box27034_7_gram103_right := by decide +kernel

private def box27034_7_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram103_left.bind (run row27034Orientation.signs 22 0x6420429692b3b96363406420429692b3b96332b0b350504154b0504154b050b142b0b460b260b340b140b130))).map Grid.toRows)
private def box27034_7_gram104_run0 : Option (Grid 12) := box27034_7_gram104_run0Rows.map Grid.ofRows
private theorem box27034_7_gram104_run0_eq : (box27034_7_gram103_left.bind (run row27034Orientation.signs 22 0x6420429692b3b96363406420429692b3b96332b0b350504154b0504154b050b142b0b460b260b340b140b130)) = box27034_7_gram104_run0 := by decide +kernel

private theorem box27034_7_gram104_run : box27034_7_gram103_left.bind (run row27034Orientation.signs 22 0x6420429692b3b96363406420429692b3b96332b0b350504154b0504154b050b142b0b460b260b340b140b130) = box27034_7_gram104_run0 :=
  box27034_7_gram104_run0_eq

def box27034_7_gram104 : Tree 12 := .close 22 0x6420429692b3b96363406420429692b3b96332b0b350504154b0504154b050b142b0b460b260b340b140b130
private theorem box27034_7_gram104_checked : box27034_7_gram104.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram103_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram104_run (by decide +kernel)

private def box27034_7_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram103_right.bind (run row27034Orientation.signs 8 0x6420429692b3b96342b032b0b260b340))).map Grid.toRows)
private def box27034_7_gram105_run0 : Option (Grid 12) := box27034_7_gram105_run0Rows.map Grid.ofRows
private theorem box27034_7_gram105_run0_eq : (box27034_7_gram103_right.bind (run row27034Orientation.signs 8 0x6420429692b3b96342b032b0b260b340)) = box27034_7_gram105_run0 := by decide +kernel

private theorem box27034_7_gram105_run : box27034_7_gram103_right.bind (run row27034Orientation.signs 8 0x6420429692b3b96342b032b0b260b340) = box27034_7_gram105_run0 :=
  box27034_7_gram105_run0_eq

def box27034_7_gram105 : Tree 12 := .close 8 0x6420429692b3b96342b032b0b260b340
private theorem box27034_7_gram105_checked : box27034_7_gram105.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram103_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram105_run (by decide +kernel)

def box27034_7_gram103 : Tree 12 := .split 4 0x9364b46063406310 0 11 (-5657509607259) box27034_7_gram104 box27034_7_gram105
private theorem box27034_7_gram103_checked : box27034_7_gram103.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram102_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram103_run box27034_7_gram103_left_eq box27034_7_gram103_right_eq box27034_7_gram104_checked box27034_7_gram105_checked

private def box27034_7_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram102_right.bind (run row27034Orientation.signs 12 0x42b04210b26021606140614360b2b2606340631061b0b460))).map Grid.toRows)
private def box27034_7_gram106_run0 : Option (Grid 12) := box27034_7_gram106_run0Rows.map Grid.ofRows
private theorem box27034_7_gram106_run0_eq : (box27034_7_gram102_right.bind (run row27034Orientation.signs 12 0x42b04210b26021606140614360b2b2606340631061b0b460)) = box27034_7_gram106_run0 := by decide +kernel

private theorem box27034_7_gram106_run : box27034_7_gram102_right.bind (run row27034Orientation.signs 12 0x42b04210b26021606140614360b2b2606340631061b0b460) = box27034_7_gram106_run0 :=
  box27034_7_gram106_run0_eq

private def box27034_7_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram106_run0 0 0 0 11 (-5657509607259) false).map Grid.toRows)
private def box27034_7_gram106_left : Option (Grid 12) := box27034_7_gram106_leftRows.map Grid.ofRows
private theorem box27034_7_gram106_left_eq : splitChild? row27034Orientation.signs box27034_7_gram106_run0 0 0 0 11 (-5657509607259) false = box27034_7_gram106_left := by decide +kernel

private def box27034_7_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram106_run0 0 0 0 11 (-5657509607259) true).map Grid.toRows)
private def box27034_7_gram106_right : Option (Grid 12) := box27034_7_gram106_rightRows.map Grid.ofRows
private theorem box27034_7_gram106_right_eq : splitChild? row27034Orientation.signs box27034_7_gram106_run0 0 0 0 11 (-5657509607259) true = box27034_7_gram106_right := by decide +kernel

private def box27034_7_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram106_left.bind (run row27034Orientation.signs 5 0x642042969264426060b2))).map Grid.toRows)
private def box27034_7_gram107_run0 : Option (Grid 12) := box27034_7_gram107_run0Rows.map Grid.ofRows
private theorem box27034_7_gram107_run0_eq : (box27034_7_gram106_left.bind (run row27034Orientation.signs 5 0x642042969264426060b2)) = box27034_7_gram107_run0 := by decide +kernel

private theorem box27034_7_gram107_run : box27034_7_gram106_left.bind (run row27034Orientation.signs 5 0x642042969264426060b2) = box27034_7_gram107_run0 :=
  box27034_7_gram107_run0_eq

def box27034_7_gram107 : Tree 12 := .close 5 0x642042969264426060b2
private theorem box27034_7_gram107_checked : box27034_7_gram107.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram106_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram107_run (by decide +kernel)

private def box27034_7_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram106_right.bind (run row27034Orientation.signs 15 0x6420429692b3b96332b0b340b4204296936492644296926442b0b460b260))).map Grid.toRows)
private def box27034_7_gram108_run0 : Option (Grid 12) := box27034_7_gram108_run0Rows.map Grid.ofRows
private theorem box27034_7_gram108_run0_eq : (box27034_7_gram106_right.bind (run row27034Orientation.signs 15 0x6420429692b3b96332b0b340b4204296936492644296926442b0b460b260)) = box27034_7_gram108_run0 := by decide +kernel

private theorem box27034_7_gram108_run : box27034_7_gram106_right.bind (run row27034Orientation.signs 15 0x6420429692b3b96332b0b340b4204296936492644296926442b0b460b260) = box27034_7_gram108_run0 :=
  box27034_7_gram108_run0_eq

def box27034_7_gram108 : Tree 12 := .close 15 0x6420429692b3b96332b0b340b4204296936492644296926442b0b460b260
private theorem box27034_7_gram108_checked : box27034_7_gram108.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram106_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram108_run (by decide +kernel)

def box27034_7_gram106 : Tree 12 := .split 12 0x42b04210b26021606140614360b2b2606340631061b0b460 0 11 (-5657509607259) box27034_7_gram107 box27034_7_gram108
private theorem box27034_7_gram106_checked : box27034_7_gram106.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram102_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram106_run box27034_7_gram106_left_eq box27034_7_gram106_right_eq box27034_7_gram107_checked box27034_7_gram108_checked

def box27034_7_gram102 : Tree 12 := .split 2 0x42966140 0 6 (121212893170728) box27034_7_gram103 box27034_7_gram106
private theorem box27034_7_gram102_checked : box27034_7_gram102.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram101_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram102_run box27034_7_gram102_left_eq box27034_7_gram102_right_eq box27034_7_gram103_checked box27034_7_gram106_checked

private def box27034_7_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram101_right.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_7_gram109_run0 : Option (Grid 12) := box27034_7_gram109_run0Rows.map Grid.ofRows
private theorem box27034_7_gram109_run0_eq : (box27034_7_gram101_right.bind (run row27034Orientation.signs 1 0x4296)) = box27034_7_gram109_run0 := by decide +kernel

private theorem box27034_7_gram109_run : box27034_7_gram101_right.bind (run row27034Orientation.signs 1 0x4296) = box27034_7_gram109_run0 :=
  box27034_7_gram109_run0_eq

private def box27034_7_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram109_run0 0 0 0 6 (121212893170728) false).map Grid.toRows)
private def box27034_7_gram109_left : Option (Grid 12) := box27034_7_gram109_leftRows.map Grid.ofRows
private theorem box27034_7_gram109_left_eq : splitChild? row27034Orientation.signs box27034_7_gram109_run0 0 0 0 6 (121212893170728) false = box27034_7_gram109_left := by decide +kernel

private def box27034_7_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram109_run0 0 0 0 6 (121212893170728) true).map Grid.toRows)
private def box27034_7_gram109_right : Option (Grid 12) := box27034_7_gram109_rightRows.map Grid.ofRows
private theorem box27034_7_gram109_right_eq : splitChild? row27034Orientation.signs box27034_7_gram109_run0 0 0 0 6 (121212893170728) true = box27034_7_gram109_right := by decide +kernel

private def box27034_7_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram109_left.bind (run row27034Orientation.signs 32 0x90649043903164b0b4509350954095649064954193415341504154b0b450654091439062b4519341504154b054606540b140926454639143506165b0b46042604230b41032105061b160216061409364614363406310))).map Grid.toRows)
private def box27034_7_gram110_run0 : Option (Grid 12) := box27034_7_gram110_run0Rows.map Grid.ofRows
private theorem box27034_7_gram110_run0_eq : (box27034_7_gram109_left.bind (run row27034Orientation.signs 32 0x90649043903164b0b4509350954095649064954193415341504154b0b450654091439062b4519341504154b054606540b140926454639143506165b0b46042604230b41032105061b160216061409364614363406310)) = box27034_7_gram110_run0 := by decide +kernel

private def box27034_7_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram110_run0.bind (run row27034Orientation.signs 11 0x90649043903164b0b450935095409564906495419341))).map Grid.toRows)
private def box27034_7_gram110_run32 : Option (Grid 12) := box27034_7_gram110_run32Rows.map Grid.ofRows
private theorem box27034_7_gram110_run32_eq : (box27034_7_gram110_run0.bind (run row27034Orientation.signs 11 0x90649043903164b0b450935095409564906495419341)) = box27034_7_gram110_run32 := by decide +kernel

private theorem box27034_7_gram110_run : box27034_7_gram109_left.bind (run row27034Orientation.signs 43 0x90649043903164b0b4509350954095649064954193415341504154b0b450654091439062b4519341504154b054606540b140926454639143506165b0b46042604230b41032105061b160216061409364614363406310) = box27034_7_gram110_run32 :=
  run_from_eq row27034Orientation.signs 32 11 0x90649043903164b0b4509350954095649064954193415341504154b0b450654091439062b4519341504154b054606540b140926454639143506165b0b46042604230b41032105061b160216061409364614363406310 box27034_7_gram110_run0_eq (box27034_7_gram110_run32_eq)

def box27034_7_gram110 : Tree 12 := .close 43 0x90649043903164b0b4509350954095649064954193415341504154b0b450654091439062b4519341504154b054606540b140926454639143506165b0b46042604230b41032105061b160216061409364614363406310
private theorem box27034_7_gram110_checked : box27034_7_gram110.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram109_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram110_run (by decide +kernel)

private def box27034_7_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram109_right.bind (run row27034Orientation.signs 9 0x42102160614061436340631060b261b0b260))).map Grid.toRows)
private def box27034_7_gram111_run0 : Option (Grid 12) := box27034_7_gram111_run0Rows.map Grid.ofRows
private theorem box27034_7_gram111_run0_eq : (box27034_7_gram109_right.bind (run row27034Orientation.signs 9 0x42102160614061436340631060b261b0b260)) = box27034_7_gram111_run0 := by decide +kernel

private theorem box27034_7_gram111_run : box27034_7_gram109_right.bind (run row27034Orientation.signs 9 0x42102160614061436340631060b261b0b260) = box27034_7_gram111_run0 :=
  box27034_7_gram111_run0_eq

private def box27034_7_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram111_run0 0 0 0 11 (-5657509607259) false).map Grid.toRows)
private def box27034_7_gram111_left : Option (Grid 12) := box27034_7_gram111_leftRows.map Grid.ofRows
private theorem box27034_7_gram111_left_eq : splitChild? row27034Orientation.signs box27034_7_gram111_run0 0 0 0 11 (-5657509607259) false = box27034_7_gram111_left := by decide +kernel

private def box27034_7_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram111_run0 0 0 0 11 (-5657509607259) true).map Grid.toRows)
private def box27034_7_gram111_right : Option (Grid 12) := box27034_7_gram111_rightRows.map Grid.ofRows
private theorem box27034_7_gram111_right_eq : splitChild? row27034Orientation.signs box27034_7_gram111_run0 0 0 0 11 (-5657509607259) true = box27034_7_gram111_right := by decide +kernel

private def box27034_7_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram111_left.bind (run row27034Orientation.signs 32 0x93419340931090b3b96390539143936295419341504195b054b032b0b960b350b3409143936290629341504154b032b0b460b340634092649164546360b25061b460b2604260614060b242b0b460b260b410))).map Grid.toRows)
private def box27034_7_gram112_run0 : Option (Grid 12) := box27034_7_gram112_run0Rows.map Grid.ofRows
private theorem box27034_7_gram112_run0_eq : (box27034_7_gram111_left.bind (run row27034Orientation.signs 32 0x93419340931090b3b96390539143936295419341504195b054b032b0b960b350b3409143936290629341504154b032b0b460b340634092649164546360b25061b460b2604260614060b242b0b460b260b410)) = box27034_7_gram112_run0 := by decide +kernel

private def box27034_7_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram112_run0.bind (run row27034Orientation.signs 9 0x93419340931090b3b9639053914393629541))).map Grid.toRows)
private def box27034_7_gram112_run32 : Option (Grid 12) := box27034_7_gram112_run32Rows.map Grid.ofRows
private theorem box27034_7_gram112_run32_eq : (box27034_7_gram112_run0.bind (run row27034Orientation.signs 9 0x93419340931090b3b9639053914393629541)) = box27034_7_gram112_run32 := by decide +kernel

private theorem box27034_7_gram112_run : box27034_7_gram111_left.bind (run row27034Orientation.signs 41 0x93419340931090b3b96390539143936295419341504195b054b032b0b960b350b3409143936290629341504154b032b0b460b340634092649164546360b25061b460b2604260614060b242b0b460b260b410) = box27034_7_gram112_run32 :=
  run_from_eq row27034Orientation.signs 32 9 0x93419340931090b3b96390539143936295419341504195b054b032b0b960b350b3409143936290629341504154b032b0b460b340634092649164546360b25061b460b2604260614060b242b0b460b260b410 box27034_7_gram112_run0_eq (box27034_7_gram112_run32_eq)

def box27034_7_gram112 : Tree 12 := .close 41 0x93419340931090b3b96390539143936295419341504195b054b032b0b960b350b3409143936290629341504154b032b0b460b340634092649164546360b25061b460b2604260614060b242b0b460b260b410
private theorem box27034_7_gram112_checked : box27034_7_gram112.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram111_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram112_run (by decide +kernel)

private def box27034_7_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram111_right.bind (run row27034Orientation.signs 20 0x409690b4b964906264b0b4509264504154b042b0b450504154b0b460b260b410546350b1b160b430))).map Grid.toRows)
private def box27034_7_gram113_run0 : Option (Grid 12) := box27034_7_gram113_run0Rows.map Grid.ofRows
private theorem box27034_7_gram113_run0_eq : (box27034_7_gram111_right.bind (run row27034Orientation.signs 20 0x409690b4b964906264b0b4509264504154b042b0b450504154b0b460b260b410546350b1b160b430)) = box27034_7_gram113_run0 := by decide +kernel

private theorem box27034_7_gram113_run : box27034_7_gram111_right.bind (run row27034Orientation.signs 20 0x409690b4b964906264b0b4509264504154b042b0b450504154b0b460b260b410546350b1b160b430) = box27034_7_gram113_run0 :=
  box27034_7_gram113_run0_eq

def box27034_7_gram113 : Tree 12 := .close 20 0x409690b4b964906264b0b4509264504154b042b0b450504154b0b460b260b410546350b1b160b430
private theorem box27034_7_gram113_checked : box27034_7_gram113.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram111_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram113_run (by decide +kernel)

def box27034_7_gram111 : Tree 12 := .split 9 0x42102160614061436340631060b261b0b260 0 11 (-5657509607259) box27034_7_gram112 box27034_7_gram113
private theorem box27034_7_gram111_checked : box27034_7_gram111.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram109_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram111_run box27034_7_gram111_left_eq box27034_7_gram111_right_eq box27034_7_gram112_checked box27034_7_gram113_checked

def box27034_7_gram109 : Tree 12 := .split 1 0x4296 0 6 (121212893170728) box27034_7_gram110 box27034_7_gram111
private theorem box27034_7_gram109_checked : box27034_7_gram109.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram101_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram109_run box27034_7_gram109_left_eq box27034_7_gram109_right_eq box27034_7_gram110_checked box27034_7_gram111_checked

def box27034_7_gram101 : Tree 12 := .split 3 0x60b261b0b410 4 6 (-67545793703079) box27034_7_gram102 box27034_7_gram109
private theorem box27034_7_gram101_checked : box27034_7_gram101.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram89_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram101_run box27034_7_gram101_left_eq box27034_7_gram101_right_eq box27034_7_gram102_checked box27034_7_gram109_checked

def box27034_7_gram89 : Tree 12 := .split 0 0x0 0 11 (-29257607385174) box27034_7_gram90 box27034_7_gram101
private theorem box27034_7_gram89_checked : box27034_7_gram89.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram73_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram89_run box27034_7_gram89_left_eq box27034_7_gram89_right_eq box27034_7_gram90_checked box27034_7_gram101_checked

def box27034_7_gram73 : Tree 12 := .split 0 0x0 0 6 (88298215859619) box27034_7_gram74 box27034_7_gram89
theorem box27034_7_gram73_checked : box27034_7_gram73.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram73_run box27034_7_gram73_left_eq box27034_7_gram73_right_eq box27034_7_gram74_checked box27034_7_gram89_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
