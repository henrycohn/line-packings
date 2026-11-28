module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box08.Bounds

/-! # Gram checks for row 27034 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27034_8_gram77_run : box27034_8_gram3_right.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram3_right :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram3_right

private def box27034_8_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram3_right 0 0 0 6 (89076809107362) false).map Grid.toRows)
private def box27034_8_gram77_left : Option (Grid 12) := box27034_8_gram77_leftRows.map Grid.ofRows
private theorem box27034_8_gram77_left_eq : splitChild? row27034Orientation.signs box27034_8_gram3_right 0 0 0 6 (89076809107362) false = box27034_8_gram77_left := by decide +kernel

private def box27034_8_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram3_right 0 0 0 6 (89076809107362) true).map Grid.toRows)
private def box27034_8_gram77_right : Option (Grid 12) := box27034_8_gram77_rightRows.map Grid.ofRows
private theorem box27034_8_gram77_right_eq : splitChild? row27034Orientation.signs box27034_8_gram3_right 0 0 0 6 (89076809107362) true = box27034_8_gram77_right := by decide +kernel

private theorem box27034_8_gram78_run : box27034_8_gram77_left.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram77_left :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram77_left

private def box27034_8_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram77_left 0 0 0 11 (-28377220054541) false).map Grid.toRows)
private def box27034_8_gram78_left : Option (Grid 12) := box27034_8_gram78_leftRows.map Grid.ofRows
private theorem box27034_8_gram78_left_eq : splitChild? row27034Orientation.signs box27034_8_gram77_left 0 0 0 11 (-28377220054541) false = box27034_8_gram78_left := by decide +kernel

private def box27034_8_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram77_left 0 0 0 11 (-28377220054541) true).map Grid.toRows)
private def box27034_8_gram78_right : Option (Grid 12) := box27034_8_gram78_rightRows.map Grid.ofRows
private theorem box27034_8_gram78_right_eq : splitChild? row27034Orientation.signs box27034_8_gram77_left 0 0 0 11 (-28377220054541) true = box27034_8_gram78_right := by decide +kernel

private def box27034_8_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram78_left.bind (run row27034Orientation.signs 4 0x6320321021b0b410))).map Grid.toRows)
private def box27034_8_gram79_run0 : Option (Grid 12) := box27034_8_gram79_run0Rows.map Grid.ofRows
private theorem box27034_8_gram79_run0_eq : (box27034_8_gram78_left.bind (run row27034Orientation.signs 4 0x6320321021b0b410)) = box27034_8_gram79_run0 := by decide +kernel

private theorem box27034_8_gram79_run : box27034_8_gram78_left.bind (run row27034Orientation.signs 4 0x6320321021b0b410) = box27034_8_gram79_run0 :=
  box27034_8_gram79_run0_eq

private def box27034_8_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram79_run0 0 0 4 6 (-68451477373796) false).map Grid.toRows)
private def box27034_8_gram79_left : Option (Grid 12) := box27034_8_gram79_leftRows.map Grid.ofRows
private theorem box27034_8_gram79_left_eq : splitChild? row27034Orientation.signs box27034_8_gram79_run0 0 0 4 6 (-68451477373796) false = box27034_8_gram79_left := by decide +kernel

private def box27034_8_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram79_run0 0 0 4 6 (-68451477373796) true).map Grid.toRows)
private def box27034_8_gram79_right : Option (Grid 12) := box27034_8_gram79_rightRows.map Grid.ofRows
private theorem box27034_8_gram79_right_eq : splitChild? row27034Orientation.signs box27034_8_gram79_run0 0 0 4 6 (-68451477373796) true = box27034_8_gram79_right := by decide +kernel

private def box27034_8_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram79_left.bind (run row27034Orientation.signs 5 0x61436310614363406140))).map Grid.toRows)
private def box27034_8_gram80_run0 : Option (Grid 12) := box27034_8_gram80_run0Rows.map Grid.ofRows
private theorem box27034_8_gram80_run0_eq : (box27034_8_gram79_left.bind (run row27034Orientation.signs 5 0x61436310614363406140)) = box27034_8_gram80_run0 := by decide +kernel

private theorem box27034_8_gram80_run : box27034_8_gram79_left.bind (run row27034Orientation.signs 5 0x61436310614363406140) = box27034_8_gram80_run0 :=
  box27034_8_gram80_run0_eq

private def box27034_8_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram80_run0 0 0 0 6 (55653921752727) false).map Grid.toRows)
private def box27034_8_gram80_left : Option (Grid 12) := box27034_8_gram80_leftRows.map Grid.ofRows
private theorem box27034_8_gram80_left_eq : splitChild? row27034Orientation.signs box27034_8_gram80_run0 0 0 0 6 (55653921752727) false = box27034_8_gram80_left := by decide +kernel

private def box27034_8_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram80_run0 0 0 0 6 (55653921752727) true).map Grid.toRows)
private def box27034_8_gram80_right : Option (Grid 12) := box27034_8_gram80_rightRows.map Grid.ofRows
private theorem box27034_8_gram80_right_eq : splitChild? row27034Orientation.signs box27034_8_gram80_run0 0 0 0 6 (55653921752727) true = box27034_8_gram80_right := by decide +kernel

private def box27034_8_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram80_left.bind (run row27034Orientation.signs 18 0x429692767642423121403210429692314231213032109143213032109364216063406140))).map Grid.toRows)
private def box27034_8_gram81_run0 : Option (Grid 12) := box27034_8_gram81_run0Rows.map Grid.ofRows
private theorem box27034_8_gram81_run0_eq : (box27034_8_gram80_left.bind (run row27034Orientation.signs 18 0x429692767642423121403210429692314231213032109143213032109364216063406140)) = box27034_8_gram81_run0 := by decide +kernel

private theorem box27034_8_gram81_run : box27034_8_gram80_left.bind (run row27034Orientation.signs 18 0x429692767642423121403210429692314231213032109143213032109364216063406140) = box27034_8_gram81_run0 :=
  box27034_8_gram81_run0_eq

def box27034_8_gram81 : Tree 12 := .close 18 0x429692767642423121403210429692314231213032109143213032109364216063406140
private theorem box27034_8_gram81_checked : box27034_8_gram81.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram80_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram81_run (by decide +kernel)

private def box27034_8_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram80_right.bind (run row27034Orientation.signs 7 0x3210213032102130321021606140))).map Grid.toRows)
private def box27034_8_gram82_run0 : Option (Grid 12) := box27034_8_gram82_run0Rows.map Grid.ofRows
private theorem box27034_8_gram82_run0_eq : (box27034_8_gram80_right.bind (run row27034Orientation.signs 7 0x3210213032102130321021606140)) = box27034_8_gram82_run0 := by decide +kernel

private theorem box27034_8_gram82_run : box27034_8_gram80_right.bind (run row27034Orientation.signs 7 0x3210213032102130321021606140) = box27034_8_gram82_run0 :=
  box27034_8_gram82_run0_eq

private def box27034_8_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram82_run0 0 0 0 11 (-51926222690086) false).map Grid.toRows)
private def box27034_8_gram82_left : Option (Grid 12) := box27034_8_gram82_leftRows.map Grid.ofRows
private theorem box27034_8_gram82_left_eq : splitChild? row27034Orientation.signs box27034_8_gram82_run0 0 0 0 11 (-51926222690086) false = box27034_8_gram82_left := by decide +kernel

private def box27034_8_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram82_run0 0 0 0 11 (-51926222690086) true).map Grid.toRows)
private def box27034_8_gram82_right : Option (Grid 12) := box27034_8_gram82_rightRows.map Grid.ofRows
private theorem box27034_8_gram82_right_eq : splitChild? row27034Orientation.signs box27034_8_gram82_run0 0 0 0 11 (-51926222690086) true = box27034_8_gram82_right := by decide +kernel

private def box27034_8_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram82_left.bind (run row27034Orientation.signs 22 0xb083804384b080b4b48384b0b340b4838043b34084b3b483b340b483b340b483b340b483b340b483b460b320))).map Grid.toRows)
private def box27034_8_gram83_run0 : Option (Grid 12) := box27034_8_gram83_run0Rows.map Grid.ofRows
private theorem box27034_8_gram83_run0_eq : (box27034_8_gram82_left.bind (run row27034Orientation.signs 22 0xb083804384b080b4b48384b0b340b4838043b34084b3b483b340b483b340b483b340b483b340b483b460b320)) = box27034_8_gram83_run0 := by decide +kernel

private theorem box27034_8_gram83_run : box27034_8_gram82_left.bind (run row27034Orientation.signs 22 0xb083804384b080b4b48384b0b340b4838043b34084b3b483b340b483b340b483b340b483b340b483b460b320) = box27034_8_gram83_run0 :=
  box27034_8_gram83_run0_eq

def box27034_8_gram83 : Tree 12 := .close 22 0xb083804384b080b4b48384b0b340b4838043b34084b3b483b340b483b340b483b340b483b340b483b460b320
private theorem box27034_8_gram83_checked : box27034_8_gram83.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram82_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram83_run (by decide +kernel)

private def box27034_8_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram82_right.bind (run row27034Orientation.signs 3 0x42b0b460b260))).map Grid.toRows)
private def box27034_8_gram84_run0 : Option (Grid 12) := box27034_8_gram84_run0Rows.map Grid.ofRows
private theorem box27034_8_gram84_run0_eq : (box27034_8_gram82_right.bind (run row27034Orientation.signs 3 0x42b0b460b260)) = box27034_8_gram84_run0 := by decide +kernel

private theorem box27034_8_gram84_run : box27034_8_gram82_right.bind (run row27034Orientation.signs 3 0x42b0b460b260) = box27034_8_gram84_run0 :=
  box27034_8_gram84_run0_eq

private def box27034_8_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram84_run0 0 0 4 6 (-91561698861648) false).map Grid.toRows)
private def box27034_8_gram84_left : Option (Grid 12) := box27034_8_gram84_leftRows.map Grid.ofRows
private theorem box27034_8_gram84_left_eq : splitChild? row27034Orientation.signs box27034_8_gram84_run0 0 0 4 6 (-91561698861648) false = box27034_8_gram84_left := by decide +kernel

private def box27034_8_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram84_run0 0 0 4 6 (-91561698861648) true).map Grid.toRows)
private def box27034_8_gram84_right : Option (Grid 12) := box27034_8_gram84_rightRows.map Grid.ofRows
private theorem box27034_8_gram84_right_eq : splitChild? row27034Orientation.signs box27034_8_gram84_run0 0 0 4 6 (-91561698861648) true = box27034_8_gram84_right := by decide +kernel

private def box27034_8_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram84_left.bind (run row27034Orientation.signs 7 0xb0949064906292b690b6b964b460))).map Grid.toRows)
private def box27034_8_gram85_run0 : Option (Grid 12) := box27034_8_gram85_run0Rows.map Grid.ofRows
private theorem box27034_8_gram85_run0_eq : (box27034_8_gram84_left.bind (run row27034Orientation.signs 7 0xb0949064906292b690b6b964b460)) = box27034_8_gram85_run0 := by decide +kernel

private theorem box27034_8_gram85_run : box27034_8_gram84_left.bind (run row27034Orientation.signs 7 0xb0949064906292b690b6b964b460) = box27034_8_gram85_run0 :=
  box27034_8_gram85_run0_eq

def box27034_8_gram85 : Tree 12 := .close 7 0xb0949064906292b690b6b964b460
private theorem box27034_8_gram85_checked : box27034_8_gram85.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram84_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram85_run (by decide +kernel)

private def box27034_8_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram84_right.bind (run row27034Orientation.signs 10 0x2140213032104296926442b0b460426021606140))).map Grid.toRows)
private def box27034_8_gram86_run0 : Option (Grid 12) := box27034_8_gram86_run0Rows.map Grid.ofRows
private theorem box27034_8_gram86_run0_eq : (box27034_8_gram84_right.bind (run row27034Orientation.signs 10 0x2140213032104296926442b0b460426021606140)) = box27034_8_gram86_run0 := by decide +kernel

private theorem box27034_8_gram86_run : box27034_8_gram84_right.bind (run row27034Orientation.signs 10 0x2140213032104296926442b0b460426021606140) = box27034_8_gram86_run0 :=
  box27034_8_gram86_run0_eq

def box27034_8_gram86 : Tree 12 := .close 10 0x2140213032104296926442b0b460426021606140
private theorem box27034_8_gram86_checked : box27034_8_gram86.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram84_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram86_run (by decide +kernel)

def box27034_8_gram84 : Tree 12 := .split 3 0x42b0b460b260 4 6 (-91561698861648) box27034_8_gram85 box27034_8_gram86
private theorem box27034_8_gram84_checked : box27034_8_gram84.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram82_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram84_run box27034_8_gram84_left_eq box27034_8_gram84_right_eq box27034_8_gram85_checked box27034_8_gram86_checked

def box27034_8_gram82 : Tree 12 := .split 7 0x3210213032102130321021606140 0 11 (-51926222690086) box27034_8_gram83 box27034_8_gram84
private theorem box27034_8_gram82_checked : box27034_8_gram82.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram80_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram82_run box27034_8_gram82_left_eq box27034_8_gram82_right_eq box27034_8_gram83_checked box27034_8_gram84_checked

def box27034_8_gram80 : Tree 12 := .split 5 0x61436310614363406140 0 6 (55653921752727) box27034_8_gram81 box27034_8_gram82
private theorem box27034_8_gram80_checked : box27034_8_gram80.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram79_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram80_run box27034_8_gram80_left_eq box27034_8_gram80_right_eq box27034_8_gram81_checked box27034_8_gram82_checked

private def box27034_8_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram79_right.bind (run row27034Orientation.signs 16 0x9031213032109143934191439341904191439341914321606140936461436340))).map Grid.toRows)
private def box27034_8_gram87_run0 : Option (Grid 12) := box27034_8_gram87_run0Rows.map Grid.ofRows
private theorem box27034_8_gram87_run0_eq : (box27034_8_gram79_right.bind (run row27034Orientation.signs 16 0x9031213032109143934191439341904191439341914321606140936461436340)) = box27034_8_gram87_run0 := by decide +kernel

private theorem box27034_8_gram87_run : box27034_8_gram79_right.bind (run row27034Orientation.signs 16 0x9031213032109143934191439341904191439341914321606140936461436340) = box27034_8_gram87_run0 :=
  box27034_8_gram87_run0_eq

private def box27034_8_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram87_run0 0 0 0 6 (55653921752727) false).map Grid.toRows)
private def box27034_8_gram87_left : Option (Grid 12) := box27034_8_gram87_leftRows.map Grid.ofRows
private theorem box27034_8_gram87_left_eq : splitChild? row27034Orientation.signs box27034_8_gram87_run0 0 0 0 6 (55653921752727) false = box27034_8_gram87_left := by decide +kernel

private def box27034_8_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram87_run0 0 0 0 6 (55653921752727) true).map Grid.toRows)
private def box27034_8_gram87_right : Option (Grid 12) := box27034_8_gram87_rightRows.map Grid.ofRows
private theorem box27034_8_gram87_right_eq : splitChild? row27034Orientation.signs box27034_8_gram87_run0 0 0 0 6 (55653921752727) true = box27034_8_gram87_right := by decide +kernel

private def box27034_8_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram87_left.bind (run row27034Orientation.signs 7 0x3194936491629231216063406120))).map Grid.toRows)
private def box27034_8_gram88_run0 : Option (Grid 12) := box27034_8_gram88_run0Rows.map Grid.ofRows
private theorem box27034_8_gram88_run0_eq : (box27034_8_gram87_left.bind (run row27034Orientation.signs 7 0x3194936491629231216063406120)) = box27034_8_gram88_run0 := by decide +kernel

private theorem box27034_8_gram88_run : box27034_8_gram87_left.bind (run row27034Orientation.signs 7 0x3194936491629231216063406120) = box27034_8_gram88_run0 :=
  box27034_8_gram88_run0_eq

def box27034_8_gram88 : Tree 12 := .close 7 0x3194936491629231216063406120
private theorem box27034_8_gram88_checked : box27034_8_gram88.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram87_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram88_run (by decide +kernel)

private def box27034_8_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram87_right.bind (run row27034Orientation.signs 8 0x93419340914090439062923121606140))).map Grid.toRows)
private def box27034_8_gram89_run0 : Option (Grid 12) := box27034_8_gram89_run0Rows.map Grid.ofRows
private theorem box27034_8_gram89_run0_eq : (box27034_8_gram87_right.bind (run row27034Orientation.signs 8 0x93419340914090439062923121606140)) = box27034_8_gram89_run0 := by decide +kernel

private theorem box27034_8_gram89_run : box27034_8_gram87_right.bind (run row27034Orientation.signs 8 0x93419340914090439062923121606140) = box27034_8_gram89_run0 :=
  box27034_8_gram89_run0_eq

def box27034_8_gram89 : Tree 12 := .close 8 0x93419340914090439062923121606140
private theorem box27034_8_gram89_checked : box27034_8_gram89.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram87_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram89_run (by decide +kernel)

def box27034_8_gram87 : Tree 12 := .split 16 0x9031213032109143934191439341904191439341914321606140936461436340 0 6 (55653921752727) box27034_8_gram88 box27034_8_gram89
private theorem box27034_8_gram87_checked : box27034_8_gram87.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram79_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram87_run box27034_8_gram87_left_eq box27034_8_gram87_right_eq box27034_8_gram88_checked box27034_8_gram89_checked

def box27034_8_gram79 : Tree 12 := .split 4 0x6320321021b0b410 4 6 (-68451477373796) box27034_8_gram80 box27034_8_gram87
private theorem box27034_8_gram79_checked : box27034_8_gram79.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram78_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram79_run box27034_8_gram79_left_eq box27034_8_gram79_right_eq box27034_8_gram80_checked box27034_8_gram87_checked

private def box27034_8_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram78_right.bind (run row27034Orientation.signs 5 0x65b050b1b430b130b410))).map Grid.toRows)
private def box27034_8_gram90_run0 : Option (Grid 12) := box27034_8_gram90_run0Rows.map Grid.ofRows
private theorem box27034_8_gram90_run0_eq : (box27034_8_gram78_right.bind (run row27034Orientation.signs 5 0x65b050b1b430b130b410)) = box27034_8_gram90_run0 := by decide +kernel

private theorem box27034_8_gram90_run : box27034_8_gram78_right.bind (run row27034Orientation.signs 5 0x65b050b1b430b130b410) = box27034_8_gram90_run0 :=
  box27034_8_gram90_run0_eq

private def box27034_8_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram90_run0 0 0 4 6 (-68451477373796) false).map Grid.toRows)
private def box27034_8_gram90_left : Option (Grid 12) := box27034_8_gram90_leftRows.map Grid.ofRows
private theorem box27034_8_gram90_left_eq : splitChild? row27034Orientation.signs box27034_8_gram90_run0 0 0 4 6 (-68451477373796) false = box27034_8_gram90_left := by decide +kernel

private def box27034_8_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram90_run0 0 0 4 6 (-68451477373796) true).map Grid.toRows)
private def box27034_8_gram90_right : Option (Grid 12) := box27034_8_gram90_rightRows.map Grid.ofRows
private theorem box27034_8_gram90_right_eq : splitChild? row27034Orientation.signs box27034_8_gram90_run0 0 0 4 6 (-68451477373796) true = box27034_8_gram90_right := by decide +kernel

private def box27034_8_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram90_left.bind (run row27034Orientation.signs 24 0x60949062926090b460b4b96464b0b45090b6b964504154b0b450504154b0b450504154b0546065b050b1b140b496b460))).map Grid.toRows)
private def box27034_8_gram91_run0 : Option (Grid 12) := box27034_8_gram91_run0Rows.map Grid.ofRows
private theorem box27034_8_gram91_run0_eq : (box27034_8_gram90_left.bind (run row27034Orientation.signs 24 0x60949062926090b460b4b96464b0b45090b6b964504154b0b450504154b0b450504154b0546065b050b1b140b496b460)) = box27034_8_gram91_run0 := by decide +kernel

private theorem box27034_8_gram91_run : box27034_8_gram90_left.bind (run row27034Orientation.signs 24 0x60949062926090b460b4b96464b0b45090b6b964504154b0b450504154b0b450504154b0546065b050b1b140b496b460) = box27034_8_gram91_run0 :=
  box27034_8_gram91_run0_eq

def box27034_8_gram91 : Tree 12 := .close 24 0x60949062926090b460b4b96464b0b45090b6b964504154b0b450504154b0b450504154b0546065b050b1b140b496b460
private theorem box27034_8_gram91_checked : box27034_8_gram91.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram90_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram91_run (by decide +kernel)

private def box27034_8_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram90_right.bind (run row27034Orientation.signs 8 0x40b5504154b054605041b46054606540))).map Grid.toRows)
private def box27034_8_gram92_run0 : Option (Grid 12) := box27034_8_gram92_run0Rows.map Grid.ofRows
private theorem box27034_8_gram92_run0_eq : (box27034_8_gram90_right.bind (run row27034Orientation.signs 8 0x40b5504154b054605041b46054606540)) = box27034_8_gram92_run0 := by decide +kernel

private theorem box27034_8_gram92_run : box27034_8_gram90_right.bind (run row27034Orientation.signs 8 0x40b5504154b054605041b46054606540) = box27034_8_gram92_run0 :=
  box27034_8_gram92_run0_eq

def box27034_8_gram92 : Tree 12 := .close 8 0x40b5504154b054605041b46054606540
private theorem box27034_8_gram92_checked : box27034_8_gram92.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram90_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram92_run (by decide +kernel)

def box27034_8_gram90 : Tree 12 := .split 5 0x65b050b1b430b130b410 4 6 (-68451477373796) box27034_8_gram91 box27034_8_gram92
private theorem box27034_8_gram90_checked : box27034_8_gram90.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram78_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram90_run box27034_8_gram90_left_eq box27034_8_gram90_right_eq box27034_8_gram91_checked box27034_8_gram92_checked

def box27034_8_gram78 : Tree 12 := .split 0 0x0 0 11 (-28377220054541) box27034_8_gram79 box27034_8_gram90
private theorem box27034_8_gram78_checked : box27034_8_gram78.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram77_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram78_run box27034_8_gram78_left_eq box27034_8_gram78_right_eq box27034_8_gram79_checked box27034_8_gram90_checked

private theorem box27034_8_gram93_run : box27034_8_gram77_right.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram77_right :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram77_right

private def box27034_8_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram77_right 0 0 0 11 (-28377220054541) false).map Grid.toRows)
private def box27034_8_gram93_left : Option (Grid 12) := box27034_8_gram93_leftRows.map Grid.ofRows
private theorem box27034_8_gram93_left_eq : splitChild? row27034Orientation.signs box27034_8_gram77_right 0 0 0 11 (-28377220054541) false = box27034_8_gram93_left := by decide +kernel

private def box27034_8_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram77_right 0 0 0 11 (-28377220054541) true).map Grid.toRows)
private def box27034_8_gram93_right : Option (Grid 12) := box27034_8_gram93_rightRows.map Grid.ofRows
private theorem box27034_8_gram93_right_eq : splitChild? row27034Orientation.signs box27034_8_gram77_right 0 0 0 11 (-28377220054541) true = box27034_8_gram93_right := by decide +kernel

private def box27034_8_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram93_left.bind (run row27034Orientation.signs 14 0x60b24231b260423021306310321060b2b2602130321060b261b021b0))).map Grid.toRows)
private def box27034_8_gram94_run0 : Option (Grid 12) := box27034_8_gram94_run0Rows.map Grid.ofRows
private theorem box27034_8_gram94_run0_eq : (box27034_8_gram93_left.bind (run row27034Orientation.signs 14 0x60b24231b260423021306310321060b2b2602130321060b261b021b0)) = box27034_8_gram94_run0 := by decide +kernel

private theorem box27034_8_gram94_run : box27034_8_gram93_left.bind (run row27034Orientation.signs 14 0x60b24231b260423021306310321060b2b2602130321060b261b021b0) = box27034_8_gram94_run0 :=
  box27034_8_gram94_run0_eq

private def box27034_8_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram94_run0 0 0 4 6 (-68451477373796) false).map Grid.toRows)
private def box27034_8_gram94_left : Option (Grid 12) := box27034_8_gram94_leftRows.map Grid.ofRows
private theorem box27034_8_gram94_left_eq : splitChild? row27034Orientation.signs box27034_8_gram94_run0 0 0 4 6 (-68451477373796) false = box27034_8_gram94_left := by decide +kernel

private def box27034_8_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram94_run0 0 0 4 6 (-68451477373796) true).map Grid.toRows)
private def box27034_8_gram94_right : Option (Grid 12) := box27034_8_gram94_rightRows.map Grid.ofRows
private theorem box27034_8_gram94_right_eq : splitChild? row27034Orientation.signs box27034_8_gram94_run0 0 0 4 6 (-68451477373796) true = box27034_8_gram94_right := by decide +kernel

private theorem box27034_8_gram95_run : box27034_8_gram94_left.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram94_left :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram94_left

private def box27034_8_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram94_left 0 0 0 11 (-51926222690086) false).map Grid.toRows)
private def box27034_8_gram95_left : Option (Grid 12) := box27034_8_gram95_leftRows.map Grid.ofRows
private theorem box27034_8_gram95_left_eq : splitChild? row27034Orientation.signs box27034_8_gram94_left 0 0 0 11 (-51926222690086) false = box27034_8_gram95_left := by decide +kernel

private def box27034_8_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram94_left 0 0 0 11 (-51926222690086) true).map Grid.toRows)
private def box27034_8_gram95_right : Option (Grid 12) := box27034_8_gram95_rightRows.map Grid.ofRows
private theorem box27034_8_gram95_right_eq : splitChild? row27034Orientation.signs box27034_8_gram94_left 0 0 0 11 (-51926222690086) true = box27034_8_gram95_right := by decide +kernel

private def box27034_8_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram95_left.bind (run row27034Orientation.signs 32 0xb094b9649064906260424260642092b64296b964b483b340642092b64296b964b483b2604260b34092b6b964b48360b2b260b340b48360b2b260b340b48360b2b260b340b48360b2b260b34060b2b460b260b410))).map Grid.toRows)
private def box27034_8_gram96_run0 : Option (Grid 12) := box27034_8_gram96_run0Rows.map Grid.ofRows
private theorem box27034_8_gram96_run0_eq : (box27034_8_gram95_left.bind (run row27034Orientation.signs 32 0xb094b9649064906260424260642092b64296b964b483b340642092b64296b964b483b2604260b34092b6b964b48360b2b260b340b48360b2b260b340b48360b2b260b340b48360b2b260b34060b2b460b260b410)) = box27034_8_gram96_run0 := by decide +kernel

private def box27034_8_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram96_run0.bind (run row27034Orientation.signs 10 0xb094b9649064906260424260642092b64296b964))).map Grid.toRows)
private def box27034_8_gram96_run32 : Option (Grid 12) := box27034_8_gram96_run32Rows.map Grid.ofRows
private theorem box27034_8_gram96_run32_eq : (box27034_8_gram96_run0.bind (run row27034Orientation.signs 10 0xb094b9649064906260424260642092b64296b964)) = box27034_8_gram96_run32 := by decide +kernel

private theorem box27034_8_gram96_run : box27034_8_gram95_left.bind (run row27034Orientation.signs 42 0xb094b9649064906260424260642092b64296b964b483b340642092b64296b964b483b2604260b34092b6b964b48360b2b260b340b48360b2b260b340b48360b2b260b340b48360b2b260b34060b2b460b260b410) = box27034_8_gram96_run32 :=
  run_from_eq row27034Orientation.signs 32 10 0xb094b9649064906260424260642092b64296b964b483b340642092b64296b964b483b2604260b34092b6b964b48360b2b260b340b48360b2b260b340b48360b2b260b340b48360b2b260b34060b2b460b260b410 box27034_8_gram96_run0_eq (box27034_8_gram96_run32_eq)

def box27034_8_gram96 : Tree 12 := .close 42 0xb094b9649064906260424260642092b64296b964b483b340642092b64296b964b483b2604260b34092b6b964b48360b2b260b340b48360b2b260b340b48360b2b260b340b48360b2b260b34060b2b460b260b410
private theorem box27034_8_gram96_checked : box27034_8_gram96.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram95_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram96_run (by decide +kernel)

private def box27034_8_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram95_right.bind (run row27034Orientation.signs 4 0xb26060b2b260b410))).map Grid.toRows)
private def box27034_8_gram97_run0 : Option (Grid 12) := box27034_8_gram97_run0Rows.map Grid.ofRows
private theorem box27034_8_gram97_run0_eq : (box27034_8_gram95_right.bind (run row27034Orientation.signs 4 0xb26060b2b260b410)) = box27034_8_gram97_run0 := by decide +kernel

private theorem box27034_8_gram97_run : box27034_8_gram95_right.bind (run row27034Orientation.signs 4 0xb26060b2b260b410) = box27034_8_gram97_run0 :=
  box27034_8_gram97_run0_eq

private def box27034_8_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram97_run0 0 0 4 6 (-91561698861648) false).map Grid.toRows)
private def box27034_8_gram97_left : Option (Grid 12) := box27034_8_gram97_leftRows.map Grid.ofRows
private theorem box27034_8_gram97_left_eq : splitChild? row27034Orientation.signs box27034_8_gram97_run0 0 0 4 6 (-91561698861648) false = box27034_8_gram97_left := by decide +kernel

private def box27034_8_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram97_run0 0 0 4 6 (-91561698861648) true).map Grid.toRows)
private def box27034_8_gram97_right : Option (Grid 12) := box27034_8_gram97_rightRows.map Grid.ofRows
private theorem box27034_8_gram97_right_eq : splitChild? row27034Orientation.signs box27034_8_gram97_run0 0 0 4 6 (-91561698861648) true = box27034_8_gram97_right := by decide +kernel

private def box27034_8_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram97_left.bind (run row27034Orientation.signs 6 0x6420429692b6b964b4604260))).map Grid.toRows)
private def box27034_8_gram98_run0 : Option (Grid 12) := box27034_8_gram98_run0Rows.map Grid.ofRows
private theorem box27034_8_gram98_run0_eq : (box27034_8_gram97_left.bind (run row27034Orientation.signs 6 0x6420429692b6b964b4604260)) = box27034_8_gram98_run0 := by decide +kernel

private theorem box27034_8_gram98_run : box27034_8_gram97_left.bind (run row27034Orientation.signs 6 0x6420429692b6b964b4604260) = box27034_8_gram98_run0 :=
  box27034_8_gram98_run0_eq

def box27034_8_gram98 : Tree 12 := .close 6 0x6420429692b6b964b4604260
private theorem box27034_8_gram98_checked : box27034_8_gram98.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram97_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram98_run (by decide +kernel)

private def box27034_8_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram97_right.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_8_gram99_run0 : Option (Grid 12) := box27034_8_gram99_run0Rows.map Grid.ofRows
private theorem box27034_8_gram99_run0_eq : (box27034_8_gram97_right.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_8_gram99_run0 := by decide +kernel

private theorem box27034_8_gram99_run : box27034_8_gram97_right.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_8_gram99_run0 :=
  box27034_8_gram99_run0_eq

def box27034_8_gram99 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_8_gram99_checked : box27034_8_gram99.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram97_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram99_run (by decide +kernel)

def box27034_8_gram97 : Tree 12 := .split 4 0xb26060b2b260b410 4 6 (-91561698861648) box27034_8_gram98 box27034_8_gram99
private theorem box27034_8_gram97_checked : box27034_8_gram97.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram95_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram97_run box27034_8_gram97_left_eq box27034_8_gram97_right_eq box27034_8_gram98_checked box27034_8_gram99_checked

def box27034_8_gram95 : Tree 12 := .split 0 0x0 0 11 (-51926222690086) box27034_8_gram96 box27034_8_gram97
private theorem box27034_8_gram95_checked : box27034_8_gram95.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram94_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram95_run box27034_8_gram95_left_eq box27034_8_gram95_right_eq box27034_8_gram96_checked box27034_8_gram97_checked

private theorem box27034_8_gram100_run : box27034_8_gram94_right.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram94_right :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram94_right

private def box27034_8_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram94_right 0 0 0 11 (-51926222690086) false).map Grid.toRows)
private def box27034_8_gram100_left : Option (Grid 12) := box27034_8_gram100_leftRows.map Grid.ofRows
private theorem box27034_8_gram100_left_eq : splitChild? row27034Orientation.signs box27034_8_gram94_right 0 0 0 11 (-51926222690086) false = box27034_8_gram100_left := by decide +kernel

private def box27034_8_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram94_right 0 0 0 11 (-51926222690086) true).map Grid.toRows)
private def box27034_8_gram100_right : Option (Grid 12) := box27034_8_gram100_rightRows.map Grid.ofRows
private theorem box27034_8_gram100_right_eq : splitChild? row27034Orientation.signs box27034_8_gram94_right 0 0 0 11 (-51926222690086) true = box27034_8_gram100_right := by decide +kernel

private def box27034_8_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram100_left.bind (run row27034Orientation.signs 32 0xb083804384b080b484b3b48384b0b460b340b4838043b34084b3b48360b2b460b260b340b48360b2b260b340b483b340b483b340b483b340b483b32032102130321060b221b0b410b210))).map Grid.toRows)
private def box27034_8_gram101_run0 : Option (Grid 12) := box27034_8_gram101_run0Rows.map Grid.ofRows
private theorem box27034_8_gram101_run0_eq : (box27034_8_gram100_left.bind (run row27034Orientation.signs 32 0xb083804384b080b484b3b48384b0b460b340b4838043b34084b3b48360b2b460b260b340b48360b2b260b340b483b340b483b340b483b340b483b32032102130321060b221b0b410b210)) = box27034_8_gram101_run0 := by decide +kernel

private def box27034_8_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram101_run0.bind (run row27034Orientation.signs 5 0xb083804384b080b484b3))).map Grid.toRows)
private def box27034_8_gram101_run32 : Option (Grid 12) := box27034_8_gram101_run32Rows.map Grid.ofRows
private theorem box27034_8_gram101_run32_eq : (box27034_8_gram101_run0.bind (run row27034Orientation.signs 5 0xb083804384b080b484b3)) = box27034_8_gram101_run32 := by decide +kernel

private theorem box27034_8_gram101_run : box27034_8_gram100_left.bind (run row27034Orientation.signs 37 0xb083804384b080b484b3b48384b0b460b340b4838043b34084b3b48360b2b460b260b340b48360b2b260b340b483b340b483b340b483b340b483b32032102130321060b221b0b410b210) = box27034_8_gram101_run32 :=
  run_from_eq row27034Orientation.signs 32 5 0xb083804384b080b484b3b48384b0b460b340b4838043b34084b3b48360b2b460b260b340b48360b2b260b340b483b340b483b340b483b340b483b32032102130321060b221b0b410b210 box27034_8_gram101_run0_eq (box27034_8_gram101_run32_eq)

def box27034_8_gram101 : Tree 12 := .close 37 0xb083804384b080b484b3b48384b0b460b340b4838043b34084b3b48360b2b460b260b340b48360b2b260b340b483b340b483b340b483b340b483b32032102130321060b221b0b410b210
private theorem box27034_8_gram101_checked : box27034_8_gram101.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram100_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram101_run (by decide +kernel)

private def box27034_8_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram100_right.bind (run row27034Orientation.signs 2 0x60b2b260))).map Grid.toRows)
private def box27034_8_gram102_run0 : Option (Grid 12) := box27034_8_gram102_run0Rows.map Grid.ofRows
private theorem box27034_8_gram102_run0_eq : (box27034_8_gram100_right.bind (run row27034Orientation.signs 2 0x60b2b260)) = box27034_8_gram102_run0 := by decide +kernel

private theorem box27034_8_gram102_run : box27034_8_gram100_right.bind (run row27034Orientation.signs 2 0x60b2b260) = box27034_8_gram102_run0 :=
  box27034_8_gram102_run0_eq

private def box27034_8_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram102_run0 0 0 4 6 (-45341255885944) false).map Grid.toRows)
private def box27034_8_gram102_left : Option (Grid 12) := box27034_8_gram102_leftRows.map Grid.ofRows
private theorem box27034_8_gram102_left_eq : splitChild? row27034Orientation.signs box27034_8_gram102_run0 0 0 4 6 (-45341255885944) false = box27034_8_gram102_left := by decide +kernel

private def box27034_8_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram102_run0 0 0 4 6 (-45341255885944) true).map Grid.toRows)
private def box27034_8_gram102_right : Option (Grid 12) := box27034_8_gram102_rightRows.map Grid.ofRows
private theorem box27034_8_gram102_right_eq : splitChild? row27034Orientation.signs box27034_8_gram102_run0 0 0 4 6 (-45341255885944) true = box27034_8_gram102_right := by decide +kernel

private def box27034_8_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram102_left.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_8_gram103_run0 : Option (Grid 12) := box27034_8_gram103_run0Rows.map Grid.ofRows
private theorem box27034_8_gram103_run0_eq : (box27034_8_gram102_left.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_8_gram103_run0 := by decide +kernel

private theorem box27034_8_gram103_run : box27034_8_gram102_left.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_8_gram103_run0 :=
  box27034_8_gram103_run0_eq

def box27034_8_gram103 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_8_gram103_checked : box27034_8_gram103.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram102_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram103_run (by decide +kernel)

private def box27034_8_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram102_right.bind (run row27034Orientation.signs 16 0x9130931091439043934190319143906293419364926491649064426063406140))).map Grid.toRows)
private def box27034_8_gram104_run0 : Option (Grid 12) := box27034_8_gram104_run0Rows.map Grid.ofRows
private theorem box27034_8_gram104_run0_eq : (box27034_8_gram102_right.bind (run row27034Orientation.signs 16 0x9130931091439043934190319143906293419364926491649064426063406140)) = box27034_8_gram104_run0 := by decide +kernel

private theorem box27034_8_gram104_run : box27034_8_gram102_right.bind (run row27034Orientation.signs 16 0x9130931091439043934190319143906293419364926491649064426063406140) = box27034_8_gram104_run0 :=
  box27034_8_gram104_run0_eq

def box27034_8_gram104 : Tree 12 := .close 16 0x9130931091439043934190319143906293419364926491649064426063406140
private theorem box27034_8_gram104_checked : box27034_8_gram104.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram102_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram104_run (by decide +kernel)

def box27034_8_gram102 : Tree 12 := .split 2 0x60b2b260 4 6 (-45341255885944) box27034_8_gram103 box27034_8_gram104
private theorem box27034_8_gram102_checked : box27034_8_gram102.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram100_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram102_run box27034_8_gram102_left_eq box27034_8_gram102_right_eq box27034_8_gram103_checked box27034_8_gram104_checked

def box27034_8_gram100 : Tree 12 := .split 0 0x0 0 11 (-51926222690086) box27034_8_gram101 box27034_8_gram102
private theorem box27034_8_gram100_checked : box27034_8_gram100.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram94_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram100_run box27034_8_gram100_left_eq box27034_8_gram100_right_eq box27034_8_gram101_checked box27034_8_gram102_checked

def box27034_8_gram94 : Tree 12 := .split 14 0x60b24231b260423021306310321060b2b2602130321060b261b021b0 4 6 (-68451477373796) box27034_8_gram95 box27034_8_gram100
private theorem box27034_8_gram94_checked : box27034_8_gram94.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram93_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram94_run box27034_8_gram94_left_eq box27034_8_gram94_right_eq box27034_8_gram95_checked box27034_8_gram100_checked

private def box27034_8_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram93_right.bind (run row27034Orientation.signs 5 0x60b261b0b430b130b410))).map Grid.toRows)
private def box27034_8_gram105_run0 : Option (Grid 12) := box27034_8_gram105_run0Rows.map Grid.ofRows
private theorem box27034_8_gram105_run0_eq : (box27034_8_gram93_right.bind (run row27034Orientation.signs 5 0x60b261b0b430b130b410)) = box27034_8_gram105_run0 := by decide +kernel

private theorem box27034_8_gram105_run : box27034_8_gram93_right.bind (run row27034Orientation.signs 5 0x60b261b0b430b130b410) = box27034_8_gram105_run0 :=
  box27034_8_gram105_run0_eq

private def box27034_8_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram105_run0 0 0 4 6 (-68451477373796) false).map Grid.toRows)
private def box27034_8_gram105_left : Option (Grid 12) := box27034_8_gram105_leftRows.map Grid.ofRows
private theorem box27034_8_gram105_left_eq : splitChild? row27034Orientation.signs box27034_8_gram105_run0 0 0 4 6 (-68451477373796) false = box27034_8_gram105_left := by decide +kernel

private def box27034_8_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram105_run0 0 0 4 6 (-68451477373796) true).map Grid.toRows)
private def box27034_8_gram105_right : Option (Grid 12) := box27034_8_gram105_rightRows.map Grid.ofRows
private theorem box27034_8_gram105_right_eq : splitChild? row27034Orientation.signs box27034_8_gram105_run0 0 0 4 6 (-68451477373796) true = box27034_8_gram105_right := by decide +kernel

private def box27034_8_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram105_left.bind (run row27034Orientation.signs 2 0x42966140))).map Grid.toRows)
private def box27034_8_gram106_run0 : Option (Grid 12) := box27034_8_gram106_run0Rows.map Grid.ofRows
private theorem box27034_8_gram106_run0_eq : (box27034_8_gram105_left.bind (run row27034Orientation.signs 2 0x42966140)) = box27034_8_gram106_run0 := by decide +kernel

private theorem box27034_8_gram106_run : box27034_8_gram105_left.bind (run row27034Orientation.signs 2 0x42966140) = box27034_8_gram106_run0 :=
  box27034_8_gram106_run0_eq

private def box27034_8_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram106_run0 0 0 0 6 (121855506533762) false).map Grid.toRows)
private def box27034_8_gram106_left : Option (Grid 12) := box27034_8_gram106_leftRows.map Grid.ofRows
private theorem box27034_8_gram106_left_eq : splitChild? row27034Orientation.signs box27034_8_gram106_run0 0 0 0 6 (121855506533762) false = box27034_8_gram106_left := by decide +kernel

private def box27034_8_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram106_run0 0 0 0 6 (121855506533762) true).map Grid.toRows)
private def box27034_8_gram106_right : Option (Grid 12) := box27034_8_gram106_rightRows.map Grid.ofRows
private theorem box27034_8_gram106_right_eq : splitChild? row27034Orientation.signs box27034_8_gram106_run0 0 0 0 6 (121855506533762) true = box27034_8_gram106_right := by decide +kernel

private def box27034_8_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram106_left.bind (run row27034Orientation.signs 4 0x9364b46063406310))).map Grid.toRows)
private def box27034_8_gram107_run0 : Option (Grid 12) := box27034_8_gram107_run0Rows.map Grid.ofRows
private theorem box27034_8_gram107_run0_eq : (box27034_8_gram106_left.bind (run row27034Orientation.signs 4 0x9364b46063406310)) = box27034_8_gram107_run0 := by decide +kernel

private theorem box27034_8_gram107_run : box27034_8_gram106_left.bind (run row27034Orientation.signs 4 0x9364b46063406310) = box27034_8_gram107_run0 :=
  box27034_8_gram107_run0_eq

private def box27034_8_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram107_run0 0 0 0 11 (-4828217418996) false).map Grid.toRows)
private def box27034_8_gram107_left : Option (Grid 12) := box27034_8_gram107_leftRows.map Grid.ofRows
private theorem box27034_8_gram107_left_eq : splitChild? row27034Orientation.signs box27034_8_gram107_run0 0 0 0 11 (-4828217418996) false = box27034_8_gram107_left := by decide +kernel

private def box27034_8_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram107_run0 0 0 0 11 (-4828217418996) true).map Grid.toRows)
private def box27034_8_gram107_right : Option (Grid 12) := box27034_8_gram107_rightRows.map Grid.ofRows
private theorem box27034_8_gram107_right_eq : splitChild? row27034Orientation.signs box27034_8_gram107_run0 0 0 0 11 (-4828217418996) true = box27034_8_gram107_right := by decide +kernel

private def box27034_8_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram107_left.bind (run row27034Orientation.signs 21 0x6420429692b342b0b96432b0b450b350504154b0504154b0504154b0504154b050b1b460b260b340b140))).map Grid.toRows)
private def box27034_8_gram108_run0 : Option (Grid 12) := box27034_8_gram108_run0Rows.map Grid.ofRows
private theorem box27034_8_gram108_run0_eq : (box27034_8_gram107_left.bind (run row27034Orientation.signs 21 0x6420429692b342b0b96432b0b450b350504154b0504154b0504154b0504154b050b1b460b260b340b140)) = box27034_8_gram108_run0 := by decide +kernel

private theorem box27034_8_gram108_run : box27034_8_gram107_left.bind (run row27034Orientation.signs 21 0x6420429692b342b0b96432b0b450b350504154b0504154b0504154b0504154b050b1b460b260b340b140) = box27034_8_gram108_run0 :=
  box27034_8_gram108_run0_eq

def box27034_8_gram108 : Tree 12 := .close 21 0x6420429692b342b0b96432b0b450b350504154b0504154b0504154b0504154b050b1b460b260b340b140
private theorem box27034_8_gram108_checked : box27034_8_gram108.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram107_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram108_run (by decide +kernel)

private def box27034_8_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram107_right.bind (run row27034Orientation.signs 8 0x6420429692b3b96342b032b0b260b340))).map Grid.toRows)
private def box27034_8_gram109_run0 : Option (Grid 12) := box27034_8_gram109_run0Rows.map Grid.ofRows
private theorem box27034_8_gram109_run0_eq : (box27034_8_gram107_right.bind (run row27034Orientation.signs 8 0x6420429692b3b96342b032b0b260b340)) = box27034_8_gram109_run0 := by decide +kernel

private theorem box27034_8_gram109_run : box27034_8_gram107_right.bind (run row27034Orientation.signs 8 0x6420429692b3b96342b032b0b260b340) = box27034_8_gram109_run0 :=
  box27034_8_gram109_run0_eq

def box27034_8_gram109 : Tree 12 := .close 8 0x6420429692b3b96342b032b0b260b340
private theorem box27034_8_gram109_checked : box27034_8_gram109.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram107_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram109_run (by decide +kernel)

def box27034_8_gram107 : Tree 12 := .split 4 0x9364b46063406310 0 11 (-4828217418996) box27034_8_gram108 box27034_8_gram109
private theorem box27034_8_gram107_checked : box27034_8_gram107.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram106_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram107_run box27034_8_gram107_left_eq box27034_8_gram107_right_eq box27034_8_gram108_checked box27034_8_gram109_checked

private def box27034_8_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram106_right.bind (run row27034Orientation.signs 13 0x42b0b460b2604210936421606140614360b2b2606340631061b0))).map Grid.toRows)
private def box27034_8_gram110_run0 : Option (Grid 12) := box27034_8_gram110_run0Rows.map Grid.ofRows
private theorem box27034_8_gram110_run0_eq : (box27034_8_gram106_right.bind (run row27034Orientation.signs 13 0x42b0b460b2604210936421606140614360b2b2606340631061b0)) = box27034_8_gram110_run0 := by decide +kernel

private theorem box27034_8_gram110_run : box27034_8_gram106_right.bind (run row27034Orientation.signs 13 0x42b0b460b2604210936421606140614360b2b2606340631061b0) = box27034_8_gram110_run0 :=
  box27034_8_gram110_run0_eq

private def box27034_8_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram110_run0 0 0 0 11 (-4828217418996) false).map Grid.toRows)
private def box27034_8_gram110_left : Option (Grid 12) := box27034_8_gram110_leftRows.map Grid.ofRows
private theorem box27034_8_gram110_left_eq : splitChild? row27034Orientation.signs box27034_8_gram110_run0 0 0 0 11 (-4828217418996) false = box27034_8_gram110_left := by decide +kernel

private def box27034_8_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram110_run0 0 0 0 11 (-4828217418996) true).map Grid.toRows)
private def box27034_8_gram110_right : Option (Grid 12) := box27034_8_gram110_rightRows.map Grid.ofRows
private theorem box27034_8_gram110_right_eq : splitChild? row27034Orientation.signs box27034_8_gram110_run0 0 0 0 11 (-4828217418996) true = box27034_8_gram110_right := by decide +kernel

private def box27034_8_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram110_left.bind (run row27034Orientation.signs 25 0xb094b964906490626042923132b0b2602160b3406140b4206420429693649264916360b2b460b26042606340614060b2b260))).map Grid.toRows)
private def box27034_8_gram111_run0 : Option (Grid 12) := box27034_8_gram111_run0Rows.map Grid.ofRows
private theorem box27034_8_gram111_run0_eq : (box27034_8_gram110_left.bind (run row27034Orientation.signs 25 0xb094b964906490626042923132b0b2602160b3406140b4206420429693649264916360b2b460b26042606340614060b2b260)) = box27034_8_gram111_run0 := by decide +kernel

private theorem box27034_8_gram111_run : box27034_8_gram110_left.bind (run row27034Orientation.signs 25 0xb094b964906490626042923132b0b2602160b3406140b4206420429693649264916360b2b460b26042606340614060b2b260) = box27034_8_gram111_run0 :=
  box27034_8_gram111_run0_eq

def box27034_8_gram111 : Tree 12 := .close 25 0xb094b964906490626042923132b0b2602160b3406140b4206420429693649264916360b2b460b26042606340614060b2b260
private theorem box27034_8_gram111_checked : box27034_8_gram111.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram110_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram111_run (by decide +kernel)

private def box27034_8_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram110_right.bind (run row27034Orientation.signs 21 0x6420429692b3b96332b0b340b4204296926442b0b2604296926460b2429692644296926442b0b460b260))).map Grid.toRows)
private def box27034_8_gram112_run0 : Option (Grid 12) := box27034_8_gram112_run0Rows.map Grid.ofRows
private theorem box27034_8_gram112_run0_eq : (box27034_8_gram110_right.bind (run row27034Orientation.signs 21 0x6420429692b3b96332b0b340b4204296926442b0b2604296926460b2429692644296926442b0b460b260)) = box27034_8_gram112_run0 := by decide +kernel

private theorem box27034_8_gram112_run : box27034_8_gram110_right.bind (run row27034Orientation.signs 21 0x6420429692b3b96332b0b340b4204296926442b0b2604296926460b2429692644296926442b0b460b260) = box27034_8_gram112_run0 :=
  box27034_8_gram112_run0_eq

def box27034_8_gram112 : Tree 12 := .close 21 0x6420429692b3b96332b0b340b4204296926442b0b2604296926460b2429692644296926442b0b460b260
private theorem box27034_8_gram112_checked : box27034_8_gram112.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram110_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram112_run (by decide +kernel)

def box27034_8_gram110 : Tree 12 := .split 13 0x42b0b460b2604210936421606140614360b2b2606340631061b0 0 11 (-4828217418996) box27034_8_gram111 box27034_8_gram112
private theorem box27034_8_gram110_checked : box27034_8_gram110.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram106_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram110_run box27034_8_gram110_left_eq box27034_8_gram110_right_eq box27034_8_gram111_checked box27034_8_gram112_checked

def box27034_8_gram106 : Tree 12 := .split 2 0x42966140 0 6 (121855506533762) box27034_8_gram107 box27034_8_gram110
private theorem box27034_8_gram106_checked : box27034_8_gram106.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram105_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram106_run box27034_8_gram106_left_eq box27034_8_gram106_right_eq box27034_8_gram107_checked box27034_8_gram110_checked

private def box27034_8_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram105_right.bind (run row27034Orientation.signs 2 0x42969064))).map Grid.toRows)
private def box27034_8_gram113_run0 : Option (Grid 12) := box27034_8_gram113_run0Rows.map Grid.ofRows
private theorem box27034_8_gram113_run0_eq : (box27034_8_gram105_right.bind (run row27034Orientation.signs 2 0x42969064)) = box27034_8_gram113_run0 := by decide +kernel

private theorem box27034_8_gram113_run : box27034_8_gram105_right.bind (run row27034Orientation.signs 2 0x42969064) = box27034_8_gram113_run0 :=
  box27034_8_gram113_run0_eq

private def box27034_8_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram113_run0 0 0 0 6 (121855506533762) false).map Grid.toRows)
private def box27034_8_gram113_left : Option (Grid 12) := box27034_8_gram113_leftRows.map Grid.ofRows
private theorem box27034_8_gram113_left_eq : splitChild? row27034Orientation.signs box27034_8_gram113_run0 0 0 0 6 (121855506533762) false = box27034_8_gram113_left := by decide +kernel

private def box27034_8_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram113_run0 0 0 0 6 (121855506533762) true).map Grid.toRows)
private def box27034_8_gram113_right : Option (Grid 12) := box27034_8_gram113_rightRows.map Grid.ofRows
private theorem box27034_8_gram113_right_eq : splitChild? row27034Orientation.signs box27034_8_gram113_run0 0 0 0 6 (121855506533762) true = box27034_8_gram113_right := by decide +kernel

private def box27034_8_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram113_left.bind (run row27034Orientation.signs 32 0x549154b0b460b4509540914064204296b06490549053954193415341504164b054b093b09560b450b350654091439341504154b093b0b964914390625061b451934165b054606540b340b1409264546391435061934165b0b46042604230b410321091435061b160216061409364614363406310))).map Grid.toRows)
private def box27034_8_gram114_run0 : Option (Grid 12) := box27034_8_gram114_run0Rows.map Grid.ofRows
private theorem box27034_8_gram114_run0_eq : (box27034_8_gram113_left.bind (run row27034Orientation.signs 32 0x549154b0b460b4509540914064204296b06490549053954193415341504164b054b093b09560b450b350654091439341504154b093b0b964914390625061b451934165b054606540b340b1409264546391435061934165b0b46042604230b410321091435061b160216061409364614363406310)) = box27034_8_gram114_run0 := by decide +kernel

private def box27034_8_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram114_run0.bind (run row27034Orientation.signs 26 0x549154b0b460b4509540914064204296b06490549053954193415341504164b054b093b09560b450b350654091439341504154b0))).map Grid.toRows)
private def box27034_8_gram114_run32 : Option (Grid 12) := box27034_8_gram114_run32Rows.map Grid.ofRows
private theorem box27034_8_gram114_run32_eq : (box27034_8_gram114_run0.bind (run row27034Orientation.signs 26 0x549154b0b460b4509540914064204296b06490549053954193415341504164b054b093b09560b450b350654091439341504154b0)) = box27034_8_gram114_run32 := by decide +kernel

private theorem box27034_8_gram114_run : box27034_8_gram113_left.bind (run row27034Orientation.signs 58 0x549154b0b460b4509540914064204296b06490549053954193415341504164b054b093b09560b450b350654091439341504154b093b0b964914390625061b451934165b054606540b340b1409264546391435061934165b0b46042604230b410321091435061b160216061409364614363406310) = box27034_8_gram114_run32 :=
  run_from_eq row27034Orientation.signs 32 26 0x549154b0b460b4509540914064204296b06490549053954193415341504164b054b093b09560b450b350654091439341504154b093b0b964914390625061b451934165b054606540b340b1409264546391435061934165b0b46042604230b410321091435061b160216061409364614363406310 box27034_8_gram114_run0_eq (box27034_8_gram114_run32_eq)

def box27034_8_gram114 : Tree 12 := .close 58 0x549154b0b460b4509540914064204296b06490549053954193415341504164b054b093b09560b450b350654091439341504154b093b0b964914390625061b451934165b054606540b340b1409264546391435061934165b0b46042604230b410321091435061b160216061409364614363406310
private theorem box27034_8_gram114_checked : box27034_8_gram114.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram113_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram114_run (by decide +kernel)

private def box27034_8_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram113_right.bind (run row27034Orientation.signs 10 0x4210216063406140614360b2631061b0b2606340))).map Grid.toRows)
private def box27034_8_gram115_run0 : Option (Grid 12) := box27034_8_gram115_run0Rows.map Grid.ofRows
private theorem box27034_8_gram115_run0_eq : (box27034_8_gram113_right.bind (run row27034Orientation.signs 10 0x4210216063406140614360b2631061b0b2606340)) = box27034_8_gram115_run0 := by decide +kernel

private theorem box27034_8_gram115_run : box27034_8_gram113_right.bind (run row27034Orientation.signs 10 0x4210216063406140614360b2631061b0b2606340) = box27034_8_gram115_run0 :=
  box27034_8_gram115_run0_eq

private def box27034_8_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram115_run0 0 0 0 11 (-4828217418996) false).map Grid.toRows)
private def box27034_8_gram115_left : Option (Grid 12) := box27034_8_gram115_leftRows.map Grid.ofRows
private theorem box27034_8_gram115_left_eq : splitChild? row27034Orientation.signs box27034_8_gram115_run0 0 0 0 11 (-4828217418996) false = box27034_8_gram115_left := by decide +kernel

private def box27034_8_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram115_run0 0 0 0 11 (-4828217418996) true).map Grid.toRows)
private def box27034_8_gram115_right : Option (Grid 12) := box27034_8_gram115_rightRows.map Grid.ofRows
private theorem box27034_8_gram115_right_eq : splitChild? row27034Orientation.signs box27034_8_gram115_run0 0 0 0 11 (-4828217418996) true = box27034_8_gram115_right := by decide +kernel

private def box27034_8_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram115_left.bind (run row27034Orientation.signs 32 0x9043906293419031931090539143936295419341504195b054b0b96092649143936290629341504154b032b0b460b2604260b340634092649164546360b25061b460b2604260614060b242b0b460b260b410))).map Grid.toRows)
private def box27034_8_gram116_run0 : Option (Grid 12) := box27034_8_gram116_run0Rows.map Grid.ofRows
private theorem box27034_8_gram116_run0_eq : (box27034_8_gram115_left.bind (run row27034Orientation.signs 32 0x9043906293419031931090539143936295419341504195b054b0b96092649143936290629341504154b032b0b460b2604260b340634092649164546360b25061b460b2604260614060b242b0b460b260b410)) = box27034_8_gram116_run0 := by decide +kernel

private def box27034_8_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram116_run0.bind (run row27034Orientation.signs 9 0x904390629341903193109053914393629541))).map Grid.toRows)
private def box27034_8_gram116_run32 : Option (Grid 12) := box27034_8_gram116_run32Rows.map Grid.ofRows
private theorem box27034_8_gram116_run32_eq : (box27034_8_gram116_run0.bind (run row27034Orientation.signs 9 0x904390629341903193109053914393629541)) = box27034_8_gram116_run32 := by decide +kernel

private theorem box27034_8_gram116_run : box27034_8_gram115_left.bind (run row27034Orientation.signs 41 0x9043906293419031931090539143936295419341504195b054b0b96092649143936290629341504154b032b0b460b2604260b340634092649164546360b25061b460b2604260614060b242b0b460b260b410) = box27034_8_gram116_run32 :=
  run_from_eq row27034Orientation.signs 32 9 0x9043906293419031931090539143936295419341504195b054b0b96092649143936290629341504154b032b0b460b2604260b340634092649164546360b25061b460b2604260614060b242b0b460b260b410 box27034_8_gram116_run0_eq (box27034_8_gram116_run32_eq)

def box27034_8_gram116 : Tree 12 := .close 41 0x9043906293419031931090539143936295419341504195b054b0b96092649143936290629341504154b032b0b460b2604260b340634092649164546360b25061b460b2604260614060b242b0b460b260b410
private theorem box27034_8_gram116_checked : box27034_8_gram116.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram115_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram116_run (by decide +kernel)

private def box27034_8_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram115_right.bind (run row27034Orientation.signs 18 0x429664b042b0b4509264504154b042b0b450504154b0b460b260b410546350b1b160b430))).map Grid.toRows)
private def box27034_8_gram117_run0 : Option (Grid 12) := box27034_8_gram117_run0Rows.map Grid.ofRows
private theorem box27034_8_gram117_run0_eq : (box27034_8_gram115_right.bind (run row27034Orientation.signs 18 0x429664b042b0b4509264504154b042b0b450504154b0b460b260b410546350b1b160b430)) = box27034_8_gram117_run0 := by decide +kernel

private theorem box27034_8_gram117_run : box27034_8_gram115_right.bind (run row27034Orientation.signs 18 0x429664b042b0b4509264504154b042b0b450504154b0b460b260b410546350b1b160b430) = box27034_8_gram117_run0 :=
  box27034_8_gram117_run0_eq

def box27034_8_gram117 : Tree 12 := .close 18 0x429664b042b0b4509264504154b042b0b450504154b0b460b260b410546350b1b160b430
private theorem box27034_8_gram117_checked : box27034_8_gram117.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram115_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram117_run (by decide +kernel)

def box27034_8_gram115 : Tree 12 := .split 10 0x4210216063406140614360b2631061b0b2606340 0 11 (-4828217418996) box27034_8_gram116 box27034_8_gram117
private theorem box27034_8_gram115_checked : box27034_8_gram115.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram113_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram115_run box27034_8_gram115_left_eq box27034_8_gram115_right_eq box27034_8_gram116_checked box27034_8_gram117_checked

def box27034_8_gram113 : Tree 12 := .split 2 0x42969064 0 6 (121855506533762) box27034_8_gram114 box27034_8_gram115
private theorem box27034_8_gram113_checked : box27034_8_gram113.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram105_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram113_run box27034_8_gram113_left_eq box27034_8_gram113_right_eq box27034_8_gram114_checked box27034_8_gram115_checked

def box27034_8_gram105 : Tree 12 := .split 5 0x60b261b0b430b130b410 4 6 (-68451477373796) box27034_8_gram106 box27034_8_gram113
private theorem box27034_8_gram105_checked : box27034_8_gram105.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram93_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram105_run box27034_8_gram105_left_eq box27034_8_gram105_right_eq box27034_8_gram106_checked box27034_8_gram113_checked

def box27034_8_gram93 : Tree 12 := .split 0 0x0 0 11 (-28377220054541) box27034_8_gram94 box27034_8_gram105
private theorem box27034_8_gram93_checked : box27034_8_gram93.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram77_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram93_run box27034_8_gram93_left_eq box27034_8_gram93_right_eq box27034_8_gram94_checked box27034_8_gram105_checked

def box27034_8_gram77 : Tree 12 := .split 0 0x0 0 6 (89076809107362) box27034_8_gram78 box27034_8_gram93
theorem box27034_8_gram77_checked : box27034_8_gram77.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram77_run box27034_8_gram77_left_eq box27034_8_gram77_right_eq box27034_8_gram78_checked box27034_8_gram93_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
