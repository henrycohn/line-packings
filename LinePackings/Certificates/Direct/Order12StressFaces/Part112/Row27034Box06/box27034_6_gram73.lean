module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box06.Bounds

/-! # Gram checks for row 27034 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27034_6_gram73_run : box27034_6_gram5_right.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram5_right :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram5_right

private def box27034_6_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram5_right 0 0 0 6 (87516929347612) false).map Grid.toRows)
private def box27034_6_gram73_left : Option (Grid 12) := box27034_6_gram73_leftRows.map Grid.ofRows
private theorem box27034_6_gram73_left_eq : splitChild? row27034Orientation.signs box27034_6_gram5_right 0 0 0 6 (87516929347612) false = box27034_6_gram73_left := by decide +kernel

private def box27034_6_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram5_right 0 0 0 6 (87516929347612) true).map Grid.toRows)
private def box27034_6_gram73_right : Option (Grid 12) := box27034_6_gram73_rightRows.map Grid.ofRows
private theorem box27034_6_gram73_right_eq : splitChild? row27034Orientation.signs box27034_6_gram5_right 0 0 0 6 (87516929347612) true = box27034_6_gram73_right := by decide +kernel

private def box27034_6_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram73_left.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_6_gram74_run0 : Option (Grid 12) := box27034_6_gram74_run0Rows.map Grid.ofRows
private theorem box27034_6_gram74_run0_eq : (box27034_6_gram73_left.bind (run row27034Orientation.signs 1 0x6140)) = box27034_6_gram74_run0 := by decide +kernel

private theorem box27034_6_gram74_run : box27034_6_gram73_left.bind (run row27034Orientation.signs 1 0x6140) = box27034_6_gram74_run0 :=
  box27034_6_gram74_run0_eq

private def box27034_6_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram74_run0 0 0 0 11 (-30132248973082) false).map Grid.toRows)
private def box27034_6_gram74_left : Option (Grid 12) := box27034_6_gram74_leftRows.map Grid.ofRows
private theorem box27034_6_gram74_left_eq : splitChild? row27034Orientation.signs box27034_6_gram74_run0 0 0 0 11 (-30132248973082) false = box27034_6_gram74_left := by decide +kernel

private def box27034_6_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram74_run0 0 0 0 11 (-30132248973082) true).map Grid.toRows)
private def box27034_6_gram74_right : Option (Grid 12) := box27034_6_gram74_rightRows.map Grid.ofRows
private theorem box27034_6_gram74_right_eq : splitChild? row27034Orientation.signs box27034_6_gram74_run0 0 0 0 11 (-30132248973082) true = box27034_6_gram74_right := by decide +kernel

private def box27034_6_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram74_left.bind (run row27034Orientation.signs 4 0x2130631061b0b410))).map Grid.toRows)
private def box27034_6_gram75_run0 : Option (Grid 12) := box27034_6_gram75_run0Rows.map Grid.ofRows
private theorem box27034_6_gram75_run0_eq : (box27034_6_gram74_left.bind (run row27034Orientation.signs 4 0x2130631061b0b410)) = box27034_6_gram75_run0 := by decide +kernel

private theorem box27034_6_gram75_run : box27034_6_gram74_left.bind (run row27034Orientation.signs 4 0x2130631061b0b410) = box27034_6_gram75_run0 :=
  box27034_6_gram75_run0_eq

private def box27034_6_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram75_run0 0 0 4 6 (-66641564686245) false).map Grid.toRows)
private def box27034_6_gram75_left : Option (Grid 12) := box27034_6_gram75_leftRows.map Grid.ofRows
private theorem box27034_6_gram75_left_eq : splitChild? row27034Orientation.signs box27034_6_gram75_run0 0 0 4 6 (-66641564686245) false = box27034_6_gram75_left := by decide +kernel

private def box27034_6_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram75_run0 0 0 4 6 (-66641564686245) true).map Grid.toRows)
private def box27034_6_gram75_right : Option (Grid 12) := box27034_6_gram75_rightRows.map Grid.ofRows
private theorem box27034_6_gram75_right_eq : splitChild? row27034Orientation.signs box27034_6_gram75_run0 0 0 4 6 (-66641564686245) true = box27034_6_gram75_right := by decide +kernel

private def box27034_6_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram75_left.bind (run row27034Orientation.signs 3 0x631061436340))).map Grid.toRows)
private def box27034_6_gram76_run0 : Option (Grid 12) := box27034_6_gram76_run0Rows.map Grid.ofRows
private theorem box27034_6_gram76_run0_eq : (box27034_6_gram75_left.bind (run row27034Orientation.signs 3 0x631061436340)) = box27034_6_gram76_run0 := by decide +kernel

private theorem box27034_6_gram76_run : box27034_6_gram75_left.bind (run row27034Orientation.signs 3 0x631061436340) = box27034_6_gram76_run0 :=
  box27034_6_gram76_run0_eq

private def box27034_6_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram76_run0 0 0 0 6 (53790518716795) false).map Grid.toRows)
private def box27034_6_gram76_left : Option (Grid 12) := box27034_6_gram76_leftRows.map Grid.ofRows
private theorem box27034_6_gram76_left_eq : splitChild? row27034Orientation.signs box27034_6_gram76_run0 0 0 0 6 (53790518716795) false = box27034_6_gram76_left := by decide +kernel

private def box27034_6_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram76_run0 0 0 0 6 (53790518716795) true).map Grid.toRows)
private def box27034_6_gram76_right : Option (Grid 12) := box27034_6_gram76_rightRows.map Grid.ofRows
private theorem box27034_6_gram76_right_eq : splitChild? row27034Orientation.signs box27034_6_gram76_run0 0 0 0 6 (53790518716795) true = box27034_6_gram76_right := by decide +kernel

private def box27034_6_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram76_left.bind (run row27034Orientation.signs 16 0x4021214021303210429692314231213032109143213032109364216063406140))).map Grid.toRows)
private def box27034_6_gram77_run0 : Option (Grid 12) := box27034_6_gram77_run0Rows.map Grid.ofRows
private theorem box27034_6_gram77_run0_eq : (box27034_6_gram76_left.bind (run row27034Orientation.signs 16 0x4021214021303210429692314231213032109143213032109364216063406140)) = box27034_6_gram77_run0 := by decide +kernel

private theorem box27034_6_gram77_run : box27034_6_gram76_left.bind (run row27034Orientation.signs 16 0x4021214021303210429692314231213032109143213032109364216063406140) = box27034_6_gram77_run0 :=
  box27034_6_gram77_run0_eq

def box27034_6_gram77 : Tree 12 := .close 16 0x4021214021303210429692314231213032109143213032109364216063406140
private theorem box27034_6_gram77_checked : box27034_6_gram77.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram76_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram77_run (by decide +kernel)

private def box27034_6_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram76_right.bind (run row27034Orientation.signs 7 0x3210213032102130321021606140))).map Grid.toRows)
private def box27034_6_gram78_run0 : Option (Grid 12) := box27034_6_gram78_run0Rows.map Grid.ofRows
private theorem box27034_6_gram78_run0_eq : (box27034_6_gram76_right.bind (run row27034Orientation.signs 7 0x3210213032102130321021606140)) = box27034_6_gram78_run0 := by decide +kernel

private theorem box27034_6_gram78_run : box27034_6_gram76_right.bind (run row27034Orientation.signs 7 0x3210213032102130321021606140) = box27034_6_gram78_run0 :=
  box27034_6_gram78_run0_eq

private def box27034_6_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram78_run0 0 0 0 11 (-53782867319095) false).map Grid.toRows)
private def box27034_6_gram78_left : Option (Grid 12) := box27034_6_gram78_leftRows.map Grid.ofRows
private theorem box27034_6_gram78_left_eq : splitChild? row27034Orientation.signs box27034_6_gram78_run0 0 0 0 11 (-53782867319095) false = box27034_6_gram78_left := by decide +kernel

private def box27034_6_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram78_run0 0 0 0 11 (-53782867319095) true).map Grid.toRows)
private def box27034_6_gram78_right : Option (Grid 12) := box27034_6_gram78_rightRows.map Grid.ofRows
private theorem box27034_6_gram78_right_eq : splitChild? row27034Orientation.signs box27034_6_gram78_run0 0 0 0 11 (-53782867319095) true = box27034_6_gram78_right := by decide +kernel

private def box27034_6_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram78_left.bind (run row27034Orientation.signs 15 0xb083804384b080b484b3b48384b0b340b4838043b34084b3b483b460b320))).map Grid.toRows)
private def box27034_6_gram79_run0 : Option (Grid 12) := box27034_6_gram79_run0Rows.map Grid.ofRows
private theorem box27034_6_gram79_run0_eq : (box27034_6_gram78_left.bind (run row27034Orientation.signs 15 0xb083804384b080b484b3b48384b0b340b4838043b34084b3b483b460b320)) = box27034_6_gram79_run0 := by decide +kernel

private theorem box27034_6_gram79_run : box27034_6_gram78_left.bind (run row27034Orientation.signs 15 0xb083804384b080b484b3b48384b0b340b4838043b34084b3b483b460b320) = box27034_6_gram79_run0 :=
  box27034_6_gram79_run0_eq

def box27034_6_gram79 : Tree 12 := .close 15 0xb083804384b080b484b3b48384b0b340b4838043b34084b3b483b460b320
private theorem box27034_6_gram79_checked : box27034_6_gram79.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram78_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram79_run (by decide +kernel)

private def box27034_6_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram78_right.bind (run row27034Orientation.signs 3 0x42b0b460b260))).map Grid.toRows)
private def box27034_6_gram80_run0 : Option (Grid 12) := box27034_6_gram80_run0Rows.map Grid.ofRows
private theorem box27034_6_gram80_run0_eq : (box27034_6_gram78_right.bind (run row27034Orientation.signs 3 0x42b0b460b260)) = box27034_6_gram80_run0 := by decide +kernel

private theorem box27034_6_gram80_run : box27034_6_gram78_right.bind (run row27034Orientation.signs 3 0x42b0b460b260) = box27034_6_gram80_run0 :=
  box27034_6_gram80_run0_eq

private def box27034_6_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram80_run0 0 0 4 6 (-89930292986378) false).map Grid.toRows)
private def box27034_6_gram80_left : Option (Grid 12) := box27034_6_gram80_leftRows.map Grid.ofRows
private theorem box27034_6_gram80_left_eq : splitChild? row27034Orientation.signs box27034_6_gram80_run0 0 0 4 6 (-89930292986378) false = box27034_6_gram80_left := by decide +kernel

private def box27034_6_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram80_run0 0 0 4 6 (-89930292986378) true).map Grid.toRows)
private def box27034_6_gram80_right : Option (Grid 12) := box27034_6_gram80_rightRows.map Grid.ofRows
private theorem box27034_6_gram80_right_eq : splitChild? row27034Orientation.signs box27034_6_gram80_run0 0 0 4 6 (-89930292986378) true = box27034_6_gram80_right := by decide +kernel

private def box27034_6_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram80_left.bind (run row27034Orientation.signs 7 0xb0949064906292b690b6b964b460))).map Grid.toRows)
private def box27034_6_gram81_run0 : Option (Grid 12) := box27034_6_gram81_run0Rows.map Grid.ofRows
private theorem box27034_6_gram81_run0_eq : (box27034_6_gram80_left.bind (run row27034Orientation.signs 7 0xb0949064906292b690b6b964b460)) = box27034_6_gram81_run0 := by decide +kernel

private theorem box27034_6_gram81_run : box27034_6_gram80_left.bind (run row27034Orientation.signs 7 0xb0949064906292b690b6b964b460) = box27034_6_gram81_run0 :=
  box27034_6_gram81_run0_eq

def box27034_6_gram81 : Tree 12 := .close 7 0xb0949064906292b690b6b964b460
private theorem box27034_6_gram81_checked : box27034_6_gram81.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram80_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram81_run (by decide +kernel)

private def box27034_6_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram80_right.bind (run row27034Orientation.signs 4 0x2140429692644260))).map Grid.toRows)
private def box27034_6_gram82_run0 : Option (Grid 12) := box27034_6_gram82_run0Rows.map Grid.ofRows
private theorem box27034_6_gram82_run0_eq : (box27034_6_gram80_right.bind (run row27034Orientation.signs 4 0x2140429692644260)) = box27034_6_gram82_run0 := by decide +kernel

private theorem box27034_6_gram82_run : box27034_6_gram80_right.bind (run row27034Orientation.signs 4 0x2140429692644260) = box27034_6_gram82_run0 :=
  box27034_6_gram82_run0_eq

def box27034_6_gram82 : Tree 12 := .close 4 0x2140429692644260
private theorem box27034_6_gram82_checked : box27034_6_gram82.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram80_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram82_run (by decide +kernel)

def box27034_6_gram80 : Tree 12 := .split 3 0x42b0b460b260 4 6 (-89930292986378) box27034_6_gram81 box27034_6_gram82
private theorem box27034_6_gram80_checked : box27034_6_gram80.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram78_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram80_run box27034_6_gram80_left_eq box27034_6_gram80_right_eq box27034_6_gram81_checked box27034_6_gram82_checked

def box27034_6_gram78 : Tree 12 := .split 7 0x3210213032102130321021606140 0 11 (-53782867319095) box27034_6_gram79 box27034_6_gram80
private theorem box27034_6_gram78_checked : box27034_6_gram78.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram76_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram78_run box27034_6_gram78_left_eq box27034_6_gram78_right_eq box27034_6_gram79_checked box27034_6_gram80_checked

def box27034_6_gram76 : Tree 12 := .split 3 0x631061436340 0 6 (53790518716795) box27034_6_gram77 box27034_6_gram78
private theorem box27034_6_gram76_checked : box27034_6_gram76.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram75_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram76_run box27034_6_gram76_left_eq box27034_6_gram76_right_eq box27034_6_gram77_checked box27034_6_gram78_checked

private def box27034_6_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram75_right.bind (run row27034Orientation.signs 28 0x9143934121303210914393419143934121303210914393419031213032109143934191439341904191439341914321606140936461436340))).map Grid.toRows)
private def box27034_6_gram83_run0 : Option (Grid 12) := box27034_6_gram83_run0Rows.map Grid.ofRows
private theorem box27034_6_gram83_run0_eq : (box27034_6_gram75_right.bind (run row27034Orientation.signs 28 0x9143934121303210914393419143934121303210914393419031213032109143934191439341904191439341914321606140936461436340)) = box27034_6_gram83_run0 := by decide +kernel

private theorem box27034_6_gram83_run : box27034_6_gram75_right.bind (run row27034Orientation.signs 28 0x9143934121303210914393419143934121303210914393419031213032109143934191439341904191439341914321606140936461436340) = box27034_6_gram83_run0 :=
  box27034_6_gram83_run0_eq

private def box27034_6_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram83_run0 0 0 0 6 (53790518716795) false).map Grid.toRows)
private def box27034_6_gram83_left : Option (Grid 12) := box27034_6_gram83_leftRows.map Grid.ofRows
private theorem box27034_6_gram83_left_eq : splitChild? row27034Orientation.signs box27034_6_gram83_run0 0 0 0 6 (53790518716795) false = box27034_6_gram83_left := by decide +kernel

private def box27034_6_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram83_run0 0 0 0 6 (53790518716795) true).map Grid.toRows)
private def box27034_6_gram83_right : Option (Grid 12) := box27034_6_gram83_rightRows.map Grid.ofRows
private theorem box27034_6_gram83_right_eq : splitChild? row27034Orientation.signs box27034_6_gram83_run0 0 0 0 6 (53790518716795) true = box27034_6_gram83_right := by decide +kernel

private def box27034_6_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram83_left.bind (run row27034Orientation.signs 6 0x106260416021216061406120))).map Grid.toRows)
private def box27034_6_gram84_run0 : Option (Grid 12) := box27034_6_gram84_run0Rows.map Grid.ofRows
private theorem box27034_6_gram84_run0_eq : (box27034_6_gram83_left.bind (run row27034Orientation.signs 6 0x106260416021216061406120)) = box27034_6_gram84_run0 := by decide +kernel

private theorem box27034_6_gram84_run : box27034_6_gram83_left.bind (run row27034Orientation.signs 6 0x106260416021216061406120) = box27034_6_gram84_run0 :=
  box27034_6_gram84_run0_eq

def box27034_6_gram84 : Tree 12 := .close 6 0x106260416021216061406120
private theorem box27034_6_gram84_checked : box27034_6_gram84.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram83_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram84_run (by decide +kernel)

private def box27034_6_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram83_right.bind (run row27034Orientation.signs 7 0x9130931091439043906293419231))).map Grid.toRows)
private def box27034_6_gram85_run0 : Option (Grid 12) := box27034_6_gram85_run0Rows.map Grid.ofRows
private theorem box27034_6_gram85_run0_eq : (box27034_6_gram83_right.bind (run row27034Orientation.signs 7 0x9130931091439043906293419231)) = box27034_6_gram85_run0 := by decide +kernel

private theorem box27034_6_gram85_run : box27034_6_gram83_right.bind (run row27034Orientation.signs 7 0x9130931091439043906293419231) = box27034_6_gram85_run0 :=
  box27034_6_gram85_run0_eq

def box27034_6_gram85 : Tree 12 := .close 7 0x9130931091439043906293419231
private theorem box27034_6_gram85_checked : box27034_6_gram85.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram83_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram85_run (by decide +kernel)

def box27034_6_gram83 : Tree 12 := .split 28 0x9143934121303210914393419143934121303210914393419031213032109143934191439341904191439341914321606140936461436340 0 6 (53790518716795) box27034_6_gram84 box27034_6_gram85
private theorem box27034_6_gram83_checked : box27034_6_gram83.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram75_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram83_run box27034_6_gram83_left_eq box27034_6_gram83_right_eq box27034_6_gram84_checked box27034_6_gram85_checked

def box27034_6_gram75 : Tree 12 := .split 4 0x2130631061b0b410 4 6 (-66641564686245) box27034_6_gram76 box27034_6_gram83
private theorem box27034_6_gram75_checked : box27034_6_gram75.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram74_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram75_run box27034_6_gram75_left_eq box27034_6_gram75_right_eq box27034_6_gram76_checked box27034_6_gram83_checked

private def box27034_6_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram74_right.bind (run row27034Orientation.signs 4 0x65b050b1b430b410))).map Grid.toRows)
private def box27034_6_gram86_run0 : Option (Grid 12) := box27034_6_gram86_run0Rows.map Grid.ofRows
private theorem box27034_6_gram86_run0_eq : (box27034_6_gram74_right.bind (run row27034Orientation.signs 4 0x65b050b1b430b410)) = box27034_6_gram86_run0 := by decide +kernel

private theorem box27034_6_gram86_run : box27034_6_gram74_right.bind (run row27034Orientation.signs 4 0x65b050b1b430b410) = box27034_6_gram86_run0 :=
  box27034_6_gram86_run0_eq

private def box27034_6_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram86_run0 0 0 4 6 (-66641564686245) false).map Grid.toRows)
private def box27034_6_gram86_left : Option (Grid 12) := box27034_6_gram86_leftRows.map Grid.ofRows
private theorem box27034_6_gram86_left_eq : splitChild? row27034Orientation.signs box27034_6_gram86_run0 0 0 4 6 (-66641564686245) false = box27034_6_gram86_left := by decide +kernel

private def box27034_6_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram86_run0 0 0 4 6 (-66641564686245) true).map Grid.toRows)
private def box27034_6_gram86_right : Option (Grid 12) := box27034_6_gram86_rightRows.map Grid.ofRows
private theorem box27034_6_gram86_right_eq : splitChild? row27034Orientation.signs box27034_6_gram86_run0 0 0 4 6 (-66641564686245) true = box27034_6_gram86_right := by decide +kernel

private def box27034_6_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram86_left.bind (run row27034Orientation.signs 32 0x6420429660b492b364b042b0b2604260b450b3503250b34060b4b96493645261504165b064b054b05260b4506540504154b0b451504154b05460614021303210614365b06340631050b161b021b0b140b496b460))).map Grid.toRows)
private def box27034_6_gram87_run0 : Option (Grid 12) := box27034_6_gram87_run0Rows.map Grid.ofRows
private theorem box27034_6_gram87_run0_eq : (box27034_6_gram86_left.bind (run row27034Orientation.signs 32 0x6420429660b492b364b042b0b2604260b450b3503250b34060b4b96493645261504165b064b054b05260b4506540504154b0b451504154b05460614021303210614365b06340631050b161b021b0b140b496b460)) = box27034_6_gram87_run0 := by decide +kernel

private def box27034_6_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram87_run0.bind (run row27034Orientation.signs 10 0x6420429660b492b364b042b0b2604260b450b350))).map Grid.toRows)
private def box27034_6_gram87_run32 : Option (Grid 12) := box27034_6_gram87_run32Rows.map Grid.ofRows
private theorem box27034_6_gram87_run32_eq : (box27034_6_gram87_run0.bind (run row27034Orientation.signs 10 0x6420429660b492b364b042b0b2604260b450b350)) = box27034_6_gram87_run32 := by decide +kernel

private theorem box27034_6_gram87_run : box27034_6_gram86_left.bind (run row27034Orientation.signs 42 0x6420429660b492b364b042b0b2604260b450b3503250b34060b4b96493645261504165b064b054b05260b4506540504154b0b451504154b05460614021303210614365b06340631050b161b021b0b140b496b460) = box27034_6_gram87_run32 :=
  run_from_eq row27034Orientation.signs 32 10 0x6420429660b492b364b042b0b2604260b450b3503250b34060b4b96493645261504165b064b054b05260b4506540504154b0b451504154b05460614021303210614365b06340631050b161b021b0b140b496b460 box27034_6_gram87_run0_eq (box27034_6_gram87_run32_eq)

def box27034_6_gram87 : Tree 12 := .close 42 0x6420429660b492b364b042b0b2604260b450b3503250b34060b4b96493645261504165b064b054b05260b4506540504154b0b451504154b05460614021303210614365b06340631050b161b021b0b140b496b460
private theorem box27034_6_gram87_checked : box27034_6_gram87.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram86_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram87_run (by decide +kernel)

private def box27034_6_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram86_right.bind (run row27034Orientation.signs 10 0xb05450b3b053504154b05460b3405041b4605460))).map Grid.toRows)
private def box27034_6_gram88_run0 : Option (Grid 12) := box27034_6_gram88_run0Rows.map Grid.ofRows
private theorem box27034_6_gram88_run0_eq : (box27034_6_gram86_right.bind (run row27034Orientation.signs 10 0xb05450b3b053504154b05460b3405041b4605460)) = box27034_6_gram88_run0 := by decide +kernel

private theorem box27034_6_gram88_run : box27034_6_gram86_right.bind (run row27034Orientation.signs 10 0xb05450b3b053504154b05460b3405041b4605460) = box27034_6_gram88_run0 :=
  box27034_6_gram88_run0_eq

def box27034_6_gram88 : Tree 12 := .close 10 0xb05450b3b053504154b05460b3405041b4605460
private theorem box27034_6_gram88_checked : box27034_6_gram88.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram86_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram88_run (by decide +kernel)

def box27034_6_gram86 : Tree 12 := .split 4 0x65b050b1b430b410 4 6 (-66641564686245) box27034_6_gram87 box27034_6_gram88
private theorem box27034_6_gram86_checked : box27034_6_gram86.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram74_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram86_run box27034_6_gram86_left_eq box27034_6_gram86_right_eq box27034_6_gram87_checked box27034_6_gram88_checked

def box27034_6_gram74 : Tree 12 := .split 1 0x6140 0 11 (-30132248973082) box27034_6_gram75 box27034_6_gram86
private theorem box27034_6_gram74_checked : box27034_6_gram74.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram73_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram74_run box27034_6_gram74_left_eq box27034_6_gram74_right_eq box27034_6_gram75_checked box27034_6_gram86_checked

private theorem box27034_6_gram89_run : box27034_6_gram73_right.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram73_right :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram73_right

private def box27034_6_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram73_right 0 0 0 11 (-30132248973082) false).map Grid.toRows)
private def box27034_6_gram89_left : Option (Grid 12) := box27034_6_gram89_leftRows.map Grid.ofRows
private theorem box27034_6_gram89_left_eq : splitChild? row27034Orientation.signs box27034_6_gram73_right 0 0 0 11 (-30132248973082) false = box27034_6_gram89_left := by decide +kernel

private def box27034_6_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram73_right 0 0 0 11 (-30132248973082) true).map Grid.toRows)
private def box27034_6_gram89_right : Option (Grid 12) := box27034_6_gram89_rightRows.map Grid.ofRows
private theorem box27034_6_gram89_right_eq : splitChild? row27034Orientation.signs box27034_6_gram73_right 0 0 0 11 (-30132248973082) true = box27034_6_gram89_right := by decide +kernel

private def box27034_6_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram89_left.bind (run row27034Orientation.signs 15 0x4230321060b2b26021306310321060b2b26061402130321060b261b021b0))).map Grid.toRows)
private def box27034_6_gram90_run0 : Option (Grid 12) := box27034_6_gram90_run0Rows.map Grid.ofRows
private theorem box27034_6_gram90_run0_eq : (box27034_6_gram89_left.bind (run row27034Orientation.signs 15 0x4230321060b2b26021306310321060b2b26061402130321060b261b021b0)) = box27034_6_gram90_run0 := by decide +kernel

private theorem box27034_6_gram90_run : box27034_6_gram89_left.bind (run row27034Orientation.signs 15 0x4230321060b2b26021306310321060b2b26061402130321060b261b021b0) = box27034_6_gram90_run0 :=
  box27034_6_gram90_run0_eq

private def box27034_6_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram90_run0 0 0 4 6 (-66641564686245) false).map Grid.toRows)
private def box27034_6_gram90_left : Option (Grid 12) := box27034_6_gram90_leftRows.map Grid.ofRows
private theorem box27034_6_gram90_left_eq : splitChild? row27034Orientation.signs box27034_6_gram90_run0 0 0 4 6 (-66641564686245) false = box27034_6_gram90_left := by decide +kernel

private def box27034_6_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram90_run0 0 0 4 6 (-66641564686245) true).map Grid.toRows)
private def box27034_6_gram90_right : Option (Grid 12) := box27034_6_gram90_rightRows.map Grid.ofRows
private theorem box27034_6_gram90_right_eq : splitChild? row27034Orientation.signs box27034_6_gram90_run0 0 0 4 6 (-66641564686245) true = box27034_6_gram90_right := by decide +kernel

private def box27034_6_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram90_left.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_6_gram91_run0 : Option (Grid 12) := box27034_6_gram91_run0Rows.map Grid.ofRows
private theorem box27034_6_gram91_run0_eq : (box27034_6_gram90_left.bind (run row27034Orientation.signs 1 0x4296)) = box27034_6_gram91_run0 := by decide +kernel

private theorem box27034_6_gram91_run : box27034_6_gram90_left.bind (run row27034Orientation.signs 1 0x4296) = box27034_6_gram91_run0 :=
  box27034_6_gram91_run0_eq

private def box27034_6_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram91_run0 0 0 0 11 (-53782867319095) false).map Grid.toRows)
private def box27034_6_gram91_left : Option (Grid 12) := box27034_6_gram91_leftRows.map Grid.ofRows
private theorem box27034_6_gram91_left_eq : splitChild? row27034Orientation.signs box27034_6_gram91_run0 0 0 0 11 (-53782867319095) false = box27034_6_gram91_left := by decide +kernel

private def box27034_6_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram91_run0 0 0 0 11 (-53782867319095) true).map Grid.toRows)
private def box27034_6_gram91_right : Option (Grid 12) := box27034_6_gram91_rightRows.map Grid.ofRows
private theorem box27034_6_gram91_right_eq : splitChild? row27034Orientation.signs box27034_6_gram91_run0 0 0 0 11 (-53782867319095) true = box27034_6_gram91_right := by decide +kernel

private def box27034_6_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram91_left.bind (run row27034Orientation.signs 24 0x64204296926464204296426092b6b964b483b260b340b48360b2b260b340b48360b2b260b34060b2423121b0b460b410))).map Grid.toRows)
private def box27034_6_gram92_run0 : Option (Grid 12) := box27034_6_gram92_run0Rows.map Grid.ofRows
private theorem box27034_6_gram92_run0_eq : (box27034_6_gram91_left.bind (run row27034Orientation.signs 24 0x64204296926464204296426092b6b964b483b260b340b48360b2b260b340b48360b2b260b34060b2423121b0b460b410)) = box27034_6_gram92_run0 := by decide +kernel

private theorem box27034_6_gram92_run : box27034_6_gram91_left.bind (run row27034Orientation.signs 24 0x64204296926464204296426092b6b964b483b260b340b48360b2b260b340b48360b2b260b34060b2423121b0b460b410) = box27034_6_gram92_run0 :=
  box27034_6_gram92_run0_eq

def box27034_6_gram92 : Tree 12 := .close 24 0x64204296926464204296426092b6b964b483b260b340b48360b2b260b340b48360b2b260b34060b2423121b0b460b410
private theorem box27034_6_gram92_checked : box27034_6_gram92.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram91_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram92_run (by decide +kernel)

private def box27034_6_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram91_right.bind (run row27034Orientation.signs 7 0x60b2b26060b242b0b460b260b410))).map Grid.toRows)
private def box27034_6_gram93_run0 : Option (Grid 12) := box27034_6_gram93_run0Rows.map Grid.ofRows
private theorem box27034_6_gram93_run0_eq : (box27034_6_gram91_right.bind (run row27034Orientation.signs 7 0x60b2b26060b242b0b460b260b410)) = box27034_6_gram93_run0 := by decide +kernel

private theorem box27034_6_gram93_run : box27034_6_gram91_right.bind (run row27034Orientation.signs 7 0x60b2b26060b242b0b460b260b410) = box27034_6_gram93_run0 :=
  box27034_6_gram93_run0_eq

private def box27034_6_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram93_run0 0 0 4 6 (-89930292986378) false).map Grid.toRows)
private def box27034_6_gram93_left : Option (Grid 12) := box27034_6_gram93_leftRows.map Grid.ofRows
private theorem box27034_6_gram93_left_eq : splitChild? row27034Orientation.signs box27034_6_gram93_run0 0 0 4 6 (-89930292986378) false = box27034_6_gram93_left := by decide +kernel

private def box27034_6_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram93_run0 0 0 4 6 (-89930292986378) true).map Grid.toRows)
private def box27034_6_gram93_right : Option (Grid 12) := box27034_6_gram93_rightRows.map Grid.ofRows
private theorem box27034_6_gram93_right_eq : splitChild? row27034Orientation.signs box27034_6_gram93_run0 0 0 4 6 (-89930292986378) true = box27034_6_gram93_right := by decide +kernel

private def box27034_6_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram93_left.bind (run row27034Orientation.signs 10 0x3094936490649062604263406420429692644260))).map Grid.toRows)
private def box27034_6_gram94_run0 : Option (Grid 12) := box27034_6_gram94_run0Rows.map Grid.ofRows
private theorem box27034_6_gram94_run0_eq : (box27034_6_gram93_left.bind (run row27034Orientation.signs 10 0x3094936490649062604263406420429692644260)) = box27034_6_gram94_run0 := by decide +kernel

private theorem box27034_6_gram94_run : box27034_6_gram93_left.bind (run row27034Orientation.signs 10 0x3094936490649062604263406420429692644260) = box27034_6_gram94_run0 :=
  box27034_6_gram94_run0_eq

def box27034_6_gram94 : Tree 12 := .close 10 0x3094936490649062604263406420429692644260
private theorem box27034_6_gram94_checked : box27034_6_gram94.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram93_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram94_run (by decide +kernel)

private def box27034_6_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram93_right.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_6_gram95_run0 : Option (Grid 12) := box27034_6_gram95_run0Rows.map Grid.ofRows
private theorem box27034_6_gram95_run0_eq : (box27034_6_gram93_right.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_6_gram95_run0 := by decide +kernel

private theorem box27034_6_gram95_run : box27034_6_gram93_right.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_6_gram95_run0 :=
  box27034_6_gram95_run0_eq

def box27034_6_gram95 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_6_gram95_checked : box27034_6_gram95.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram93_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram95_run (by decide +kernel)

def box27034_6_gram93 : Tree 12 := .split 7 0x60b2b26060b242b0b460b260b410 4 6 (-89930292986378) box27034_6_gram94 box27034_6_gram95
private theorem box27034_6_gram93_checked : box27034_6_gram93.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram91_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram93_run box27034_6_gram93_left_eq box27034_6_gram93_right_eq box27034_6_gram94_checked box27034_6_gram95_checked

def box27034_6_gram91 : Tree 12 := .split 1 0x4296 0 11 (-53782867319095) box27034_6_gram92 box27034_6_gram93
private theorem box27034_6_gram91_checked : box27034_6_gram91.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram90_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram91_run box27034_6_gram91_left_eq box27034_6_gram91_right_eq box27034_6_gram92_checked box27034_6_gram93_checked

private theorem box27034_6_gram96_run : box27034_6_gram90_right.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram90_right :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram90_right

private def box27034_6_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram90_right 0 0 0 11 (-53782867319095) false).map Grid.toRows)
private def box27034_6_gram96_left : Option (Grid 12) := box27034_6_gram96_leftRows.map Grid.ofRows
private theorem box27034_6_gram96_left_eq : splitChild? row27034Orientation.signs box27034_6_gram90_right 0 0 0 11 (-53782867319095) false = box27034_6_gram96_left := by decide +kernel

private def box27034_6_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram90_right 0 0 0 11 (-53782867319095) true).map Grid.toRows)
private def box27034_6_gram96_right : Option (Grid 12) := box27034_6_gram96_rightRows.map Grid.ofRows
private theorem box27034_6_gram96_right_eq : splitChild? row27034Orientation.signs box27034_6_gram90_right 0 0 0 11 (-53782867319095) true = box27034_6_gram96_right := by decide +kernel

private def box27034_6_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram96_left.bind (run row27034Orientation.signs 32 0xb083804384b080b484b3b483804384b0b460b34084b3b483804360b2b460b260b340b48360b2b34084b3b483b460b260b340b48360b2b260b320321060b221b0b410))).map Grid.toRows)
private def box27034_6_gram97_run0 : Option (Grid 12) := box27034_6_gram97_run0Rows.map Grid.ofRows
private theorem box27034_6_gram97_run0_eq : (box27034_6_gram96_left.bind (run row27034Orientation.signs 32 0xb083804384b080b484b3b483804384b0b460b34084b3b483804360b2b460b260b340b48360b2b34084b3b483b460b260b340b48360b2b260b320321060b221b0b410)) = box27034_6_gram97_run0 := by decide +kernel

private def box27034_6_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram97_run0.bind (run row27034Orientation.signs 1 0xb083))).map Grid.toRows)
private def box27034_6_gram97_run32 : Option (Grid 12) := box27034_6_gram97_run32Rows.map Grid.ofRows
private theorem box27034_6_gram97_run32_eq : (box27034_6_gram97_run0.bind (run row27034Orientation.signs 1 0xb083)) = box27034_6_gram97_run32 := by decide +kernel

private theorem box27034_6_gram97_run : box27034_6_gram96_left.bind (run row27034Orientation.signs 33 0xb083804384b080b484b3b483804384b0b460b34084b3b483804360b2b460b260b340b48360b2b34084b3b483b460b260b340b48360b2b260b320321060b221b0b410) = box27034_6_gram97_run32 :=
  run_from_eq row27034Orientation.signs 32 1 0xb083804384b080b484b3b483804384b0b460b34084b3b483804360b2b460b260b340b48360b2b34084b3b483b460b260b340b48360b2b260b320321060b221b0b410 box27034_6_gram97_run0_eq (box27034_6_gram97_run32_eq)

def box27034_6_gram97 : Tree 12 := .close 33 0xb083804384b080b484b3b483804384b0b460b34084b3b483804360b2b460b260b340b48360b2b34084b3b483b460b260b340b48360b2b260b320321060b221b0b410
private theorem box27034_6_gram97_checked : box27034_6_gram97.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram96_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram97_run (by decide +kernel)

private def box27034_6_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram96_right.bind (run row27034Orientation.signs 8 0x60b24231b2602130321060b221b0b260))).map Grid.toRows)
private def box27034_6_gram98_run0 : Option (Grid 12) := box27034_6_gram98_run0Rows.map Grid.ofRows
private theorem box27034_6_gram98_run0_eq : (box27034_6_gram96_right.bind (run row27034Orientation.signs 8 0x60b24231b2602130321060b221b0b260)) = box27034_6_gram98_run0 := by decide +kernel

private theorem box27034_6_gram98_run : box27034_6_gram96_right.bind (run row27034Orientation.signs 8 0x60b24231b2602130321060b221b0b260) = box27034_6_gram98_run0 :=
  box27034_6_gram98_run0_eq

private def box27034_6_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram98_run0 0 0 4 6 (-43352836386112) false).map Grid.toRows)
private def box27034_6_gram98_left : Option (Grid 12) := box27034_6_gram98_leftRows.map Grid.ofRows
private theorem box27034_6_gram98_left_eq : splitChild? row27034Orientation.signs box27034_6_gram98_run0 0 0 4 6 (-43352836386112) false = box27034_6_gram98_left := by decide +kernel

private def box27034_6_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram98_run0 0 0 4 6 (-43352836386112) true).map Grid.toRows)
private def box27034_6_gram98_right : Option (Grid 12) := box27034_6_gram98_rightRows.map Grid.ofRows
private theorem box27034_6_gram98_right_eq : splitChild? row27034Orientation.signs box27034_6_gram98_run0 0 0 4 6 (-43352836386112) true = box27034_6_gram98_right := by decide +kernel

private def box27034_6_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram98_left.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_6_gram99_run0 : Option (Grid 12) := box27034_6_gram99_run0Rows.map Grid.ofRows
private theorem box27034_6_gram99_run0_eq : (box27034_6_gram98_left.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_6_gram99_run0 := by decide +kernel

private theorem box27034_6_gram99_run : box27034_6_gram98_left.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_6_gram99_run0 :=
  box27034_6_gram99_run0_eq

def box27034_6_gram99 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_6_gram99_checked : box27034_6_gram99.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram98_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram99_run (by decide +kernel)

private def box27034_6_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram98_right.bind (run row27034Orientation.signs 10 0x3194936232403210429692644260216063406140))).map Grid.toRows)
private def box27034_6_gram100_run0 : Option (Grid 12) := box27034_6_gram100_run0Rows.map Grid.ofRows
private theorem box27034_6_gram100_run0_eq : (box27034_6_gram98_right.bind (run row27034Orientation.signs 10 0x3194936232403210429692644260216063406140)) = box27034_6_gram100_run0 := by decide +kernel

private theorem box27034_6_gram100_run : box27034_6_gram98_right.bind (run row27034Orientation.signs 10 0x3194936232403210429692644260216063406140) = box27034_6_gram100_run0 :=
  box27034_6_gram100_run0_eq

def box27034_6_gram100 : Tree 12 := .close 10 0x3194936232403210429692644260216063406140
private theorem box27034_6_gram100_checked : box27034_6_gram100.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram98_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram100_run (by decide +kernel)

def box27034_6_gram98 : Tree 12 := .split 8 0x60b24231b2602130321060b221b0b260 4 6 (-43352836386112) box27034_6_gram99 box27034_6_gram100
private theorem box27034_6_gram98_checked : box27034_6_gram98.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram96_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram98_run box27034_6_gram98_left_eq box27034_6_gram98_right_eq box27034_6_gram99_checked box27034_6_gram100_checked

def box27034_6_gram96 : Tree 12 := .split 0 0x0 0 11 (-53782867319095) box27034_6_gram97 box27034_6_gram98
private theorem box27034_6_gram96_checked : box27034_6_gram96.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram90_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram96_run box27034_6_gram96_left_eq box27034_6_gram96_right_eq box27034_6_gram97_checked box27034_6_gram98_checked

def box27034_6_gram90 : Tree 12 := .split 15 0x4230321060b2b26021306310321060b2b26061402130321060b261b021b0 4 6 (-66641564686245) box27034_6_gram91 box27034_6_gram96
private theorem box27034_6_gram90_checked : box27034_6_gram90.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram89_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram90_run box27034_6_gram90_left_eq box27034_6_gram90_right_eq box27034_6_gram91_checked box27034_6_gram96_checked

private def box27034_6_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram89_right.bind (run row27034Orientation.signs 4 0x60b261b0b430b410))).map Grid.toRows)
private def box27034_6_gram101_run0 : Option (Grid 12) := box27034_6_gram101_run0Rows.map Grid.ofRows
private theorem box27034_6_gram101_run0_eq : (box27034_6_gram89_right.bind (run row27034Orientation.signs 4 0x60b261b0b430b410)) = box27034_6_gram101_run0 := by decide +kernel

private theorem box27034_6_gram101_run : box27034_6_gram89_right.bind (run row27034Orientation.signs 4 0x60b261b0b430b410) = box27034_6_gram101_run0 :=
  box27034_6_gram101_run0_eq

private def box27034_6_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram101_run0 0 0 4 6 (-66641564686245) false).map Grid.toRows)
private def box27034_6_gram101_left : Option (Grid 12) := box27034_6_gram101_leftRows.map Grid.ofRows
private theorem box27034_6_gram101_left_eq : splitChild? row27034Orientation.signs box27034_6_gram101_run0 0 0 4 6 (-66641564686245) false = box27034_6_gram101_left := by decide +kernel

private def box27034_6_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram101_run0 0 0 4 6 (-66641564686245) true).map Grid.toRows)
private def box27034_6_gram101_right : Option (Grid 12) := box27034_6_gram101_rightRows.map Grid.ofRows
private theorem box27034_6_gram101_right_eq : splitChild? row27034Orientation.signs box27034_6_gram101_run0 0 0 4 6 (-66641564686245) true = box27034_6_gram101_right := by decide +kernel

private def box27034_6_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram101_left.bind (run row27034Orientation.signs 3 0xb49642966140))).map Grid.toRows)
private def box27034_6_gram102_run0 : Option (Grid 12) := box27034_6_gram102_run0Rows.map Grid.ofRows
private theorem box27034_6_gram102_run0_eq : (box27034_6_gram101_left.bind (run row27034Orientation.signs 3 0xb49642966140)) = box27034_6_gram102_run0 := by decide +kernel

private theorem box27034_6_gram102_run : box27034_6_gram101_left.bind (run row27034Orientation.signs 3 0xb49642966140) = box27034_6_gram102_run0 :=
  box27034_6_gram102_run0_eq

private def box27034_6_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram102_run0 0 0 0 6 (120569521794626) false).map Grid.toRows)
private def box27034_6_gram102_left : Option (Grid 12) := box27034_6_gram102_leftRows.map Grid.ofRows
private theorem box27034_6_gram102_left_eq : splitChild? row27034Orientation.signs box27034_6_gram102_run0 0 0 0 6 (120569521794626) false = box27034_6_gram102_left := by decide +kernel

private def box27034_6_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram102_run0 0 0 0 6 (120569521794626) true).map Grid.toRows)
private def box27034_6_gram102_right : Option (Grid 12) := box27034_6_gram102_rightRows.map Grid.ofRows
private theorem box27034_6_gram102_right_eq : splitChild? row27034Orientation.signs box27034_6_gram102_run0 0 0 0 6 (120569521794626) true = box27034_6_gram102_right := by decide +kernel

private def box27034_6_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram102_left.bind (run row27034Orientation.signs 7 0x4260936442b0b460b26063406310))).map Grid.toRows)
private def box27034_6_gram103_run0 : Option (Grid 12) := box27034_6_gram103_run0Rows.map Grid.ofRows
private theorem box27034_6_gram103_run0_eq : (box27034_6_gram102_left.bind (run row27034Orientation.signs 7 0x4260936442b0b460b26063406310)) = box27034_6_gram103_run0 := by decide +kernel

private theorem box27034_6_gram103_run : box27034_6_gram102_left.bind (run row27034Orientation.signs 7 0x4260936442b0b460b26063406310) = box27034_6_gram103_run0 :=
  box27034_6_gram103_run0_eq

private def box27034_6_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram103_run0 0 0 0 11 (-6481630627070) false).map Grid.toRows)
private def box27034_6_gram103_left : Option (Grid 12) := box27034_6_gram103_leftRows.map Grid.ofRows
private theorem box27034_6_gram103_left_eq : splitChild? row27034Orientation.signs box27034_6_gram103_run0 0 0 0 11 (-6481630627070) false = box27034_6_gram103_left := by decide +kernel

private def box27034_6_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram103_run0 0 0 0 11 (-6481630627070) true).map Grid.toRows)
private def box27034_6_gram103_right : Option (Grid 12) := box27034_6_gram103_rightRows.map Grid.ofRows
private theorem box27034_6_gram103_right_eq : splitChild? row27034Orientation.signs box27034_6_gram103_run0 0 0 0 11 (-6481630627070) true = box27034_6_gram103_right := by decide +kernel

private def box27034_6_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram103_left.bind (run row27034Orientation.signs 13 0x429692b3b9634260634032406420429692b3b96332b0b260b340))).map Grid.toRows)
private def box27034_6_gram104_run0 : Option (Grid 12) := box27034_6_gram104_run0Rows.map Grid.ofRows
private theorem box27034_6_gram104_run0_eq : (box27034_6_gram103_left.bind (run row27034Orientation.signs 13 0x429692b3b9634260634032406420429692b3b96332b0b260b340)) = box27034_6_gram104_run0 := by decide +kernel

private theorem box27034_6_gram104_run : box27034_6_gram103_left.bind (run row27034Orientation.signs 13 0x429692b3b9634260634032406420429692b3b96332b0b260b340) = box27034_6_gram104_run0 :=
  box27034_6_gram104_run0_eq

def box27034_6_gram104 : Tree 12 := .close 13 0x429692b3b9634260634032406420429692b3b96332b0b260b340
private theorem box27034_6_gram104_checked : box27034_6_gram104.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram103_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram104_run (by decide +kernel)

private def box27034_6_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram103_right.bind (run row27034Orientation.signs 6 0x6420429692b3b96332b0b340))).map Grid.toRows)
private def box27034_6_gram105_run0 : Option (Grid 12) := box27034_6_gram105_run0Rows.map Grid.ofRows
private theorem box27034_6_gram105_run0_eq : (box27034_6_gram103_right.bind (run row27034Orientation.signs 6 0x6420429692b3b96332b0b340)) = box27034_6_gram105_run0 := by decide +kernel

private theorem box27034_6_gram105_run : box27034_6_gram103_right.bind (run row27034Orientation.signs 6 0x6420429692b3b96332b0b340) = box27034_6_gram105_run0 :=
  box27034_6_gram105_run0_eq

def box27034_6_gram105 : Tree 12 := .close 6 0x6420429692b3b96332b0b340
private theorem box27034_6_gram105_checked : box27034_6_gram105.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram103_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram105_run (by decide +kernel)

def box27034_6_gram103 : Tree 12 := .split 7 0x4260936442b0b460b26063406310 0 11 (-6481630627070) box27034_6_gram104 box27034_6_gram105
private theorem box27034_6_gram103_checked : box27034_6_gram103.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram102_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram103_run box27034_6_gram103_left_eq box27034_6_gram103_right_eq box27034_6_gram104_checked box27034_6_gram105_checked

private def box27034_6_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram102_right.bind (run row27034Orientation.signs 13 0x42b04210b26021606140614360b2b2606340631060b261b0b260))).map Grid.toRows)
private def box27034_6_gram106_run0 : Option (Grid 12) := box27034_6_gram106_run0Rows.map Grid.ofRows
private theorem box27034_6_gram106_run0_eq : (box27034_6_gram102_right.bind (run row27034Orientation.signs 13 0x42b04210b26021606140614360b2b2606340631060b261b0b260)) = box27034_6_gram106_run0 := by decide +kernel

private theorem box27034_6_gram106_run : box27034_6_gram102_right.bind (run row27034Orientation.signs 13 0x42b04210b26021606140614360b2b2606340631060b261b0b260) = box27034_6_gram106_run0 :=
  box27034_6_gram106_run0_eq

private def box27034_6_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram106_run0 0 0 0 11 (-6481630627070) false).map Grid.toRows)
private def box27034_6_gram106_left : Option (Grid 12) := box27034_6_gram106_leftRows.map Grid.ofRows
private theorem box27034_6_gram106_left_eq : splitChild? row27034Orientation.signs box27034_6_gram106_run0 0 0 0 11 (-6481630627070) false = box27034_6_gram106_left := by decide +kernel

private def box27034_6_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram106_run0 0 0 0 11 (-6481630627070) true).map Grid.toRows)
private def box27034_6_gram106_right : Option (Grid 12) := box27034_6_gram106_rightRows.map Grid.ofRows
private theorem box27034_6_gram106_right_eq : splitChild? row27034Orientation.signs box27034_6_gram106_run0 0 0 0 11 (-6481630627070) true = box27034_6_gram106_right := by decide +kernel

private def box27034_6_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram106_left.bind (run row27034Orientation.signs 5 0x642042969264426060b2))).map Grid.toRows)
private def box27034_6_gram107_run0 : Option (Grid 12) := box27034_6_gram107_run0Rows.map Grid.ofRows
private theorem box27034_6_gram107_run0_eq : (box27034_6_gram106_left.bind (run row27034Orientation.signs 5 0x642042969264426060b2)) = box27034_6_gram107_run0 := by decide +kernel

private theorem box27034_6_gram107_run : box27034_6_gram106_left.bind (run row27034Orientation.signs 5 0x642042969264426060b2) = box27034_6_gram107_run0 :=
  box27034_6_gram107_run0_eq

def box27034_6_gram107 : Tree 12 := .close 5 0x642042969264426060b2
private theorem box27034_6_gram107_checked : box27034_6_gram107.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram106_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram107_run (by decide +kernel)

private def box27034_6_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram106_right.bind (run row27034Orientation.signs 8 0x6420429692644296926442b0b460b260))).map Grid.toRows)
private def box27034_6_gram108_run0 : Option (Grid 12) := box27034_6_gram108_run0Rows.map Grid.ofRows
private theorem box27034_6_gram108_run0_eq : (box27034_6_gram106_right.bind (run row27034Orientation.signs 8 0x6420429692644296926442b0b460b260)) = box27034_6_gram108_run0 := by decide +kernel

private theorem box27034_6_gram108_run : box27034_6_gram106_right.bind (run row27034Orientation.signs 8 0x6420429692644296926442b0b460b260) = box27034_6_gram108_run0 :=
  box27034_6_gram108_run0_eq

def box27034_6_gram108 : Tree 12 := .close 8 0x6420429692644296926442b0b460b260
private theorem box27034_6_gram108_checked : box27034_6_gram108.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram106_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram108_run (by decide +kernel)

def box27034_6_gram106 : Tree 12 := .split 13 0x42b04210b26021606140614360b2b2606340631060b261b0b260 0 11 (-6481630627070) box27034_6_gram107 box27034_6_gram108
private theorem box27034_6_gram106_checked : box27034_6_gram106.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram102_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram106_run box27034_6_gram106_left_eq box27034_6_gram106_right_eq box27034_6_gram107_checked box27034_6_gram108_checked

def box27034_6_gram102 : Tree 12 := .split 3 0xb49642966140 0 6 (120569521794626) box27034_6_gram103 box27034_6_gram106
private theorem box27034_6_gram102_checked : box27034_6_gram102.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram101_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram102_run box27034_6_gram102_left_eq box27034_6_gram102_right_eq box27034_6_gram103_checked box27034_6_gram106_checked

private def box27034_6_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram101_right.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_6_gram109_run0 : Option (Grid 12) := box27034_6_gram109_run0Rows.map Grid.ofRows
private theorem box27034_6_gram109_run0_eq : (box27034_6_gram101_right.bind (run row27034Orientation.signs 1 0x4296)) = box27034_6_gram109_run0 := by decide +kernel

private theorem box27034_6_gram109_run : box27034_6_gram101_right.bind (run row27034Orientation.signs 1 0x4296) = box27034_6_gram109_run0 :=
  box27034_6_gram109_run0_eq

private def box27034_6_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram109_run0 0 0 0 6 (120569521794626) false).map Grid.toRows)
private def box27034_6_gram109_left : Option (Grid 12) := box27034_6_gram109_leftRows.map Grid.ofRows
private theorem box27034_6_gram109_left_eq : splitChild? row27034Orientation.signs box27034_6_gram109_run0 0 0 0 6 (120569521794626) false = box27034_6_gram109_left := by decide +kernel

private def box27034_6_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram109_run0 0 0 0 6 (120569521794626) true).map Grid.toRows)
private def box27034_6_gram109_right : Option (Grid 12) := box27034_6_gram109_rightRows.map Grid.ofRows
private theorem box27034_6_gram109_right_eq : splitChild? row27034Orientation.signs box27034_6_gram109_run0 0 0 0 6 (120569521794626) true = box27034_6_gram109_right := by decide +kernel

private def box27034_6_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram109_left.bind (run row27034Orientation.signs 20 0x64204296926464b042b0b450504154b05463506165b0b460b4105061b16061406143b26063406310))).map Grid.toRows)
private def box27034_6_gram110_run0 : Option (Grid 12) := box27034_6_gram110_run0Rows.map Grid.ofRows
private theorem box27034_6_gram110_run0_eq : (box27034_6_gram109_left.bind (run row27034Orientation.signs 20 0x64204296926464b042b0b450504154b05463506165b0b460b4105061b16061406143b26063406310)) = box27034_6_gram110_run0 := by decide +kernel

private theorem box27034_6_gram110_run : box27034_6_gram109_left.bind (run row27034Orientation.signs 20 0x64204296926464b042b0b450504154b05463506165b0b460b4105061b16061406143b26063406310) = box27034_6_gram110_run0 :=
  box27034_6_gram110_run0_eq

def box27034_6_gram110 : Tree 12 := .close 20 0x64204296926464b042b0b450504154b05463506165b0b460b4105061b16061406143b26063406310
private theorem box27034_6_gram110_checked : box27034_6_gram110.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram109_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram110_run (by decide +kernel)

private def box27034_6_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram109_right.bind (run row27034Orientation.signs 10 0x421021606140614363406310906460b261b0b260))).map Grid.toRows)
private def box27034_6_gram111_run0 : Option (Grid 12) := box27034_6_gram111_run0Rows.map Grid.ofRows
private theorem box27034_6_gram111_run0_eq : (box27034_6_gram109_right.bind (run row27034Orientation.signs 10 0x421021606140614363406310906460b261b0b260)) = box27034_6_gram111_run0 := by decide +kernel

private theorem box27034_6_gram111_run : box27034_6_gram109_right.bind (run row27034Orientation.signs 10 0x421021606140614363406310906460b261b0b260) = box27034_6_gram111_run0 :=
  box27034_6_gram111_run0_eq

private def box27034_6_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram111_run0 0 0 0 11 (-6481630627070) false).map Grid.toRows)
private def box27034_6_gram111_left : Option (Grid 12) := box27034_6_gram111_leftRows.map Grid.ofRows
private theorem box27034_6_gram111_left_eq : splitChild? row27034Orientation.signs box27034_6_gram111_run0 0 0 0 11 (-6481630627070) false = box27034_6_gram111_left := by decide +kernel

private def box27034_6_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram111_run0 0 0 0 11 (-6481630627070) true).map Grid.toRows)
private def box27034_6_gram111_right : Option (Grid 12) := box27034_6_gram111_rightRows.map Grid.ofRows
private theorem box27034_6_gram111_right_eq : splitChild? row27034Orientation.signs box27034_6_gram111_run0 0 0 0 11 (-6481630627070) true = box27034_6_gram111_right := by decide +kernel

private def box27034_6_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram111_left.bind (run row27034Orientation.signs 32 0x913091439043936290629341903132b0b260b350b340914393629341504154b032b0b460b34092649164546360b25061b460b26042606340614060b242b0b460b260b410))).map Grid.toRows)
private def box27034_6_gram112_run0 : Option (Grid 12) := box27034_6_gram112_run0Rows.map Grid.ofRows
private theorem box27034_6_gram112_run0_eq : (box27034_6_gram111_left.bind (run row27034Orientation.signs 32 0x913091439043936290629341903132b0b260b350b340914393629341504154b032b0b460b34092649164546360b25061b460b26042606340614060b242b0b460b260b410)) = box27034_6_gram112_run0 := by decide +kernel

private def box27034_6_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram112_run0.bind (run row27034Orientation.signs 2 0x91309143))).map Grid.toRows)
private def box27034_6_gram112_run32 : Option (Grid 12) := box27034_6_gram112_run32Rows.map Grid.ofRows
private theorem box27034_6_gram112_run32_eq : (box27034_6_gram112_run0.bind (run row27034Orientation.signs 2 0x91309143)) = box27034_6_gram112_run32 := by decide +kernel

private theorem box27034_6_gram112_run : box27034_6_gram111_left.bind (run row27034Orientation.signs 34 0x913091439043936290629341903132b0b260b350b340914393629341504154b032b0b460b34092649164546360b25061b460b26042606340614060b242b0b460b260b410) = box27034_6_gram112_run32 :=
  run_from_eq row27034Orientation.signs 32 2 0x913091439043936290629341903132b0b260b350b340914393629341504154b032b0b460b34092649164546360b25061b460b26042606340614060b242b0b460b260b410 box27034_6_gram112_run0_eq (box27034_6_gram112_run32_eq)

def box27034_6_gram112 : Tree 12 := .close 34 0x913091439043936290629341903132b0b260b350b340914393629341504154b032b0b460b34092649164546360b25061b460b26042606340614060b242b0b460b260b410
private theorem box27034_6_gram112_checked : box27034_6_gram112.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram111_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram112_run (by decide +kernel)

private def box27034_6_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram111_right.bind (run row27034Orientation.signs 32 0x90649043934164b0b4509350954095649143936290629341504154b032b0b4506540b34092649164504154b0b4604260b410546360b250b142b0b260b160b430b130))).map Grid.toRows)
private def box27034_6_gram113_run0 : Option (Grid 12) := box27034_6_gram113_run0Rows.map Grid.ofRows
private theorem box27034_6_gram113_run0_eq : (box27034_6_gram111_right.bind (run row27034Orientation.signs 32 0x90649043934164b0b4509350954095649143936290629341504154b032b0b4506540b34092649164504154b0b4604260b410546360b250b142b0b260b160b430b130)) = box27034_6_gram113_run0 := by decide +kernel

private def box27034_6_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram113_run0.bind (run row27034Orientation.signs 1 0x9064))).map Grid.toRows)
private def box27034_6_gram113_run32 : Option (Grid 12) := box27034_6_gram113_run32Rows.map Grid.ofRows
private theorem box27034_6_gram113_run32_eq : (box27034_6_gram113_run0.bind (run row27034Orientation.signs 1 0x9064)) = box27034_6_gram113_run32 := by decide +kernel

private theorem box27034_6_gram113_run : box27034_6_gram111_right.bind (run row27034Orientation.signs 33 0x90649043934164b0b4509350954095649143936290629341504154b032b0b4506540b34092649164504154b0b4604260b410546360b250b142b0b260b160b430b130) = box27034_6_gram113_run32 :=
  run_from_eq row27034Orientation.signs 32 1 0x90649043934164b0b4509350954095649143936290629341504154b032b0b4506540b34092649164504154b0b4604260b410546360b250b142b0b260b160b430b130 box27034_6_gram113_run0_eq (box27034_6_gram113_run32_eq)

def box27034_6_gram113 : Tree 12 := .close 33 0x90649043934164b0b4509350954095649143936290629341504154b032b0b4506540b34092649164504154b0b4604260b410546360b250b142b0b260b160b430b130
private theorem box27034_6_gram113_checked : box27034_6_gram113.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram111_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram113_run (by decide +kernel)

def box27034_6_gram111 : Tree 12 := .split 10 0x421021606140614363406310906460b261b0b260 0 11 (-6481630627070) box27034_6_gram112 box27034_6_gram113
private theorem box27034_6_gram111_checked : box27034_6_gram111.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram109_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram111_run box27034_6_gram111_left_eq box27034_6_gram111_right_eq box27034_6_gram112_checked box27034_6_gram113_checked

def box27034_6_gram109 : Tree 12 := .split 1 0x4296 0 6 (120569521794626) box27034_6_gram110 box27034_6_gram111
private theorem box27034_6_gram109_checked : box27034_6_gram109.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram101_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram109_run box27034_6_gram109_left_eq box27034_6_gram109_right_eq box27034_6_gram110_checked box27034_6_gram111_checked

def box27034_6_gram101 : Tree 12 := .split 4 0x60b261b0b430b410 4 6 (-66641564686245) box27034_6_gram102 box27034_6_gram109
private theorem box27034_6_gram101_checked : box27034_6_gram101.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram89_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram101_run box27034_6_gram101_left_eq box27034_6_gram101_right_eq box27034_6_gram102_checked box27034_6_gram109_checked

def box27034_6_gram89 : Tree 12 := .split 0 0x0 0 11 (-30132248973082) box27034_6_gram90 box27034_6_gram101
private theorem box27034_6_gram89_checked : box27034_6_gram89.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram73_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram89_run box27034_6_gram89_left_eq box27034_6_gram89_right_eq box27034_6_gram90_checked box27034_6_gram101_checked

def box27034_6_gram73 : Tree 12 := .split 0 0x0 0 6 (87516929347612) box27034_6_gram74 box27034_6_gram89
theorem box27034_6_gram73_checked : box27034_6_gram73.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram73_run box27034_6_gram73_left_eq box27034_6_gram73_right_eq box27034_6_gram74_checked box27034_6_gram89_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
