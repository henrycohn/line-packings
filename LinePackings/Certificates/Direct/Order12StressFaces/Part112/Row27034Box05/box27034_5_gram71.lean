module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box05.Bounds

/-! # Gram checks for row 27034 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27034_5_gram71_run : box27034_5_gram7_right.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram7_right :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram7_right

private def box27034_5_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram7_right 0 0 0 6 (86737045200005) false).map Grid.toRows)
private def box27034_5_gram71_left : Option (Grid 12) := box27034_5_gram71_leftRows.map Grid.ofRows
private theorem box27034_5_gram71_left_eq : splitChild? row27034Orientation.signs box27034_5_gram7_right 0 0 0 6 (86737045200005) false = box27034_5_gram71_left := by decide +kernel

private def box27034_5_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram7_right 0 0 0 6 (86737045200005) true).map Grid.toRows)
private def box27034_5_gram71_right : Option (Grid 12) := box27034_5_gram71_rightRows.map Grid.ofRows
private theorem box27034_5_gram71_right_eq : splitChild? row27034Orientation.signs box27034_5_gram7_right 0 0 0 6 (86737045200005) true = box27034_5_gram71_right := by decide +kernel

private def box27034_5_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram71_left.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_5_gram72_run0 : Option (Grid 12) := box27034_5_gram72_run0Rows.map Grid.ofRows
private theorem box27034_5_gram72_run0_eq : (box27034_5_gram71_left.bind (run row27034Orientation.signs 1 0x6140)) = box27034_5_gram72_run0 := by decide +kernel

private theorem box27034_5_gram72_run : box27034_5_gram71_left.bind (run row27034Orientation.signs 1 0x6140) = box27034_5_gram72_run0 :=
  box27034_5_gram72_run0_eq

private def box27034_5_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram72_run0 0 0 0 11 (-31001154100545) false).map Grid.toRows)
private def box27034_5_gram72_left : Option (Grid 12) := box27034_5_gram72_leftRows.map Grid.ofRows
private theorem box27034_5_gram72_left_eq : splitChild? row27034Orientation.signs box27034_5_gram72_run0 0 0 0 11 (-31001154100545) false = box27034_5_gram72_left := by decide +kernel

private def box27034_5_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram72_run0 0 0 0 11 (-31001154100545) true).map Grid.toRows)
private def box27034_5_gram72_right : Option (Grid 12) := box27034_5_gram72_rightRows.map Grid.ofRows
private theorem box27034_5_gram72_right_eq : splitChild? row27034Orientation.signs box27034_5_gram72_run0 0 0 0 11 (-31001154100545) true = box27034_5_gram72_right := by decide +kernel

private def box27034_5_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram72_left.bind (run row27034Orientation.signs 7 0x423021306310321061b021b0b410))).map Grid.toRows)
private def box27034_5_gram73_run0 : Option (Grid 12) := box27034_5_gram73_run0Rows.map Grid.ofRows
private theorem box27034_5_gram73_run0_eq : (box27034_5_gram72_left.bind (run row27034Orientation.signs 7 0x423021306310321061b021b0b410)) = box27034_5_gram73_run0 := by decide +kernel

private theorem box27034_5_gram73_run : box27034_5_gram72_left.bind (run row27034Orientation.signs 7 0x423021306310321061b021b0b410) = box27034_5_gram73_run0 :=
  box27034_5_gram73_run0_eq

private def box27034_5_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram73_run0 0 0 4 6 (-65738790323292) false).map Grid.toRows)
private def box27034_5_gram73_left : Option (Grid 12) := box27034_5_gram73_leftRows.map Grid.ofRows
private theorem box27034_5_gram73_left_eq : splitChild? row27034Orientation.signs box27034_5_gram73_run0 0 0 4 6 (-65738790323292) false = box27034_5_gram73_left := by decide +kernel

private def box27034_5_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram73_run0 0 0 4 6 (-65738790323292) true).map Grid.toRows)
private def box27034_5_gram73_right : Option (Grid 12) := box27034_5_gram73_rightRows.map Grid.ofRows
private theorem box27034_5_gram73_right_eq : splitChild? row27034Orientation.signs box27034_5_gram73_run0 0 0 4 6 (-65738790323292) true = box27034_5_gram73_right := by decide +kernel

private def box27034_5_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram73_left.bind (run row27034Orientation.signs 3 0x631061436340))).map Grid.toRows)
private def box27034_5_gram74_run0 : Option (Grid 12) := box27034_5_gram74_run0Rows.map Grid.ofRows
private theorem box27034_5_gram74_run0_eq : (box27034_5_gram73_left.bind (run row27034Orientation.signs 3 0x631061436340)) = box27034_5_gram74_run0 := by decide +kernel

private theorem box27034_5_gram74_run : box27034_5_gram73_left.bind (run row27034Orientation.signs 3 0x631061436340) = box27034_5_gram74_run0 :=
  box27034_5_gram74_run0_eq

private def box27034_5_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram74_run0 0 0 0 6 (52860299718845) false).map Grid.toRows)
private def box27034_5_gram74_left : Option (Grid 12) := box27034_5_gram74_leftRows.map Grid.ofRows
private theorem box27034_5_gram74_left_eq : splitChild? row27034Orientation.signs box27034_5_gram74_run0 0 0 0 6 (52860299718845) false = box27034_5_gram74_left := by decide +kernel

private def box27034_5_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram74_run0 0 0 0 6 (52860299718845) true).map Grid.toRows)
private def box27034_5_gram74_right : Option (Grid 12) := box27034_5_gram74_rightRows.map Grid.ofRows
private theorem box27034_5_gram74_right_eq : splitChild? row27034Orientation.signs box27034_5_gram74_run0 0 0 0 6 (52860299718845) true = box27034_5_gram74_right := by decide +kernel

private def box27034_5_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram74_left.bind (run row27034Orientation.signs 13 0x2140429692314231213032109143213032109364216063406140))).map Grid.toRows)
private def box27034_5_gram75_run0 : Option (Grid 12) := box27034_5_gram75_run0Rows.map Grid.ofRows
private theorem box27034_5_gram75_run0_eq : (box27034_5_gram74_left.bind (run row27034Orientation.signs 13 0x2140429692314231213032109143213032109364216063406140)) = box27034_5_gram75_run0 := by decide +kernel

private theorem box27034_5_gram75_run : box27034_5_gram74_left.bind (run row27034Orientation.signs 13 0x2140429692314231213032109143213032109364216063406140) = box27034_5_gram75_run0 :=
  box27034_5_gram75_run0_eq

def box27034_5_gram75 : Tree 12 := .close 13 0x2140429692314231213032109143213032109364216063406140
private theorem box27034_5_gram75_checked : box27034_5_gram75.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram74_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram75_run (by decide +kernel)

private def box27034_5_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram74_right.bind (run row27034Orientation.signs 13 0xb320321021303210213032104260213032104231b46021606140))).map Grid.toRows)
private def box27034_5_gram76_run0 : Option (Grid 12) := box27034_5_gram76_run0Rows.map Grid.ofRows
private theorem box27034_5_gram76_run0_eq : (box27034_5_gram74_right.bind (run row27034Orientation.signs 13 0xb320321021303210213032104260213032104231b46021606140)) = box27034_5_gram76_run0 := by decide +kernel

private theorem box27034_5_gram76_run : box27034_5_gram74_right.bind (run row27034Orientation.signs 13 0xb320321021303210213032104260213032104231b46021606140) = box27034_5_gram76_run0 :=
  box27034_5_gram76_run0_eq

private def box27034_5_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram76_run0 0 0 0 11 (-54701719368611) false).map Grid.toRows)
private def box27034_5_gram76_left : Option (Grid 12) := box27034_5_gram76_leftRows.map Grid.ofRows
private theorem box27034_5_gram76_left_eq : splitChild? row27034Orientation.signs box27034_5_gram76_run0 0 0 0 11 (-54701719368611) false = box27034_5_gram76_left := by decide +kernel

private def box27034_5_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram76_run0 0 0 0 11 (-54701719368611) true).map Grid.toRows)
private def box27034_5_gram76_right : Option (Grid 12) := box27034_5_gram76_rightRows.map Grid.ofRows
private theorem box27034_5_gram76_right_eq : splitChild? row27034Orientation.signs box27034_5_gram76_run0 0 0 0 11 (-54701719368611) true = box27034_5_gram76_right := by decide +kernel

private def box27034_5_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram76_left.bind (run row27034Orientation.signs 29 0x409690b460b4b964b48390626042423184b0b4602160b34032406140642092b690b64296b964b4838043b34092b6b96484b3b483b260b340b320))).map Grid.toRows)
private def box27034_5_gram77_run0 : Option (Grid 12) := box27034_5_gram77_run0Rows.map Grid.ofRows
private theorem box27034_5_gram77_run0_eq : (box27034_5_gram76_left.bind (run row27034Orientation.signs 29 0x409690b460b4b964b48390626042423184b0b4602160b34032406140642092b690b64296b964b4838043b34092b6b96484b3b483b260b340b320)) = box27034_5_gram77_run0 := by decide +kernel

private theorem box27034_5_gram77_run : box27034_5_gram76_left.bind (run row27034Orientation.signs 29 0x409690b460b4b964b48390626042423184b0b4602160b34032406140642092b690b64296b964b4838043b34092b6b96484b3b483b260b340b320) = box27034_5_gram77_run0 :=
  box27034_5_gram77_run0_eq

def box27034_5_gram77 : Tree 12 := .close 29 0x409690b460b4b964b48390626042423184b0b4602160b34032406140642092b690b64296b964b4838043b34092b6b96484b3b483b260b340b320
private theorem box27034_5_gram77_checked : box27034_5_gram77.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram76_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram77_run (by decide +kernel)

private def box27034_5_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram76_right.bind (run row27034Orientation.signs 28 0x409690b4b96490626042b460642092b690b64296b964b45092b6b964504154b0b450504154b0504154b0546065b050b1b140b460b260b130))).map Grid.toRows)
private def box27034_5_gram78_run0 : Option (Grid 12) := box27034_5_gram78_run0Rows.map Grid.ofRows
private theorem box27034_5_gram78_run0_eq : (box27034_5_gram76_right.bind (run row27034Orientation.signs 28 0x409690b4b96490626042b460642092b690b64296b964b45092b6b964504154b0b450504154b0504154b0546065b050b1b140b460b260b130)) = box27034_5_gram78_run0 := by decide +kernel

private theorem box27034_5_gram78_run : box27034_5_gram76_right.bind (run row27034Orientation.signs 28 0x409690b4b96490626042b460642092b690b64296b964b45092b6b964504154b0b450504154b0504154b0546065b050b1b140b460b260b130) = box27034_5_gram78_run0 :=
  box27034_5_gram78_run0_eq

def box27034_5_gram78 : Tree 12 := .close 28 0x409690b4b96490626042b460642092b690b64296b964b45092b6b964504154b0b450504154b0504154b0546065b050b1b140b460b260b130
private theorem box27034_5_gram78_checked : box27034_5_gram78.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram76_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram78_run (by decide +kernel)

def box27034_5_gram76 : Tree 12 := .split 13 0xb320321021303210213032104260213032104231b46021606140 0 11 (-54701719368611) box27034_5_gram77 box27034_5_gram78
private theorem box27034_5_gram76_checked : box27034_5_gram76.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram74_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram76_run box27034_5_gram76_left_eq box27034_5_gram76_right_eq box27034_5_gram77_checked box27034_5_gram78_checked

def box27034_5_gram74 : Tree 12 := .split 3 0x631061436340 0 6 (52860299718845) box27034_5_gram75 box27034_5_gram76
private theorem box27034_5_gram74_checked : box27034_5_gram74.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram73_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram74_run box27034_5_gram74_left_eq box27034_5_gram74_right_eq box27034_5_gram75_checked box27034_5_gram76_checked

private def box27034_5_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram73_right.bind (run row27034Orientation.signs 20 0x21303210914393412130321091439341903191439341904191439341914321606140936461436340))).map Grid.toRows)
private def box27034_5_gram79_run0 : Option (Grid 12) := box27034_5_gram79_run0Rows.map Grid.ofRows
private theorem box27034_5_gram79_run0_eq : (box27034_5_gram73_right.bind (run row27034Orientation.signs 20 0x21303210914393412130321091439341903191439341904191439341914321606140936461436340)) = box27034_5_gram79_run0 := by decide +kernel

private theorem box27034_5_gram79_run : box27034_5_gram73_right.bind (run row27034Orientation.signs 20 0x21303210914393412130321091439341903191439341904191439341914321606140936461436340) = box27034_5_gram79_run0 :=
  box27034_5_gram79_run0_eq

private def box27034_5_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram79_run0 0 0 0 6 (52860299718845) false).map Grid.toRows)
private def box27034_5_gram79_left : Option (Grid 12) := box27034_5_gram79_leftRows.map Grid.ofRows
private theorem box27034_5_gram79_left_eq : splitChild? row27034Orientation.signs box27034_5_gram79_run0 0 0 0 6 (52860299718845) false = box27034_5_gram79_left := by decide +kernel

private def box27034_5_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram79_run0 0 0 0 6 (52860299718845) true).map Grid.toRows)
private def box27034_5_gram79_right : Option (Grid 12) := box27034_5_gram79_rightRows.map Grid.ofRows
private theorem box27034_5_gram79_right_eq : splitChild? row27034Orientation.signs box27034_5_gram79_run0 0 0 0 6 (52860299718845) true = box27034_5_gram79_right := by decide +kernel

private def box27034_5_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram79_left.bind (run row27034Orientation.signs 4 0x1062604161406120))).map Grid.toRows)
private def box27034_5_gram80_run0 : Option (Grid 12) := box27034_5_gram80_run0Rows.map Grid.ofRows
private theorem box27034_5_gram80_run0_eq : (box27034_5_gram79_left.bind (run row27034Orientation.signs 4 0x1062604161406120)) = box27034_5_gram80_run0 := by decide +kernel

private theorem box27034_5_gram80_run : box27034_5_gram79_left.bind (run row27034Orientation.signs 4 0x1062604161406120) = box27034_5_gram80_run0 :=
  box27034_5_gram80_run0_eq

def box27034_5_gram80 : Tree 12 := .close 4 0x1062604161406120
private theorem box27034_5_gram80_checked : box27034_5_gram80.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram79_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram80_run (by decide +kernel)

private def box27034_5_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram79_right.bind (run row27034Orientation.signs 6 0x913093109043906293419231))).map Grid.toRows)
private def box27034_5_gram81_run0 : Option (Grid 12) := box27034_5_gram81_run0Rows.map Grid.ofRows
private theorem box27034_5_gram81_run0_eq : (box27034_5_gram79_right.bind (run row27034Orientation.signs 6 0x913093109043906293419231)) = box27034_5_gram81_run0 := by decide +kernel

private theorem box27034_5_gram81_run : box27034_5_gram79_right.bind (run row27034Orientation.signs 6 0x913093109043906293419231) = box27034_5_gram81_run0 :=
  box27034_5_gram81_run0_eq

def box27034_5_gram81 : Tree 12 := .close 6 0x913093109043906293419231
private theorem box27034_5_gram81_checked : box27034_5_gram81.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram79_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram81_run (by decide +kernel)

def box27034_5_gram79 : Tree 12 := .split 20 0x21303210914393412130321091439341903191439341904191439341914321606140936461436340 0 6 (52860299718845) box27034_5_gram80 box27034_5_gram81
private theorem box27034_5_gram79_checked : box27034_5_gram79.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram73_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram79_run box27034_5_gram79_left_eq box27034_5_gram79_right_eq box27034_5_gram80_checked box27034_5_gram81_checked

def box27034_5_gram73 : Tree 12 := .split 7 0x423021306310321061b021b0b410 4 6 (-65738790323292) box27034_5_gram74 box27034_5_gram79
private theorem box27034_5_gram73_checked : box27034_5_gram73.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram72_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram73_run box27034_5_gram73_left_eq box27034_5_gram73_right_eq box27034_5_gram74_checked box27034_5_gram79_checked

private def box27034_5_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram72_right.bind (run row27034Orientation.signs 5 0x65b050b1b430b130b410))).map Grid.toRows)
private def box27034_5_gram82_run0 : Option (Grid 12) := box27034_5_gram82_run0Rows.map Grid.ofRows
private theorem box27034_5_gram82_run0_eq : (box27034_5_gram72_right.bind (run row27034Orientation.signs 5 0x65b050b1b430b130b410)) = box27034_5_gram82_run0 := by decide +kernel

private theorem box27034_5_gram82_run : box27034_5_gram72_right.bind (run row27034Orientation.signs 5 0x65b050b1b430b130b410) = box27034_5_gram82_run0 :=
  box27034_5_gram82_run0_eq

private def box27034_5_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram82_run0 0 0 4 6 (-65738790323292) false).map Grid.toRows)
private def box27034_5_gram82_left : Option (Grid 12) := box27034_5_gram82_leftRows.map Grid.ofRows
private theorem box27034_5_gram82_left_eq : splitChild? row27034Orientation.signs box27034_5_gram82_run0 0 0 4 6 (-65738790323292) false = box27034_5_gram82_left := by decide +kernel

private def box27034_5_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram82_run0 0 0 4 6 (-65738790323292) true).map Grid.toRows)
private def box27034_5_gram82_right : Option (Grid 12) := box27034_5_gram82_rightRows.map Grid.ofRows
private theorem box27034_5_gram82_right_eq : splitChild? row27034Orientation.signs box27034_5_gram82_run0 0 0 4 6 (-65738790323292) true = box27034_5_gram82_right := by decide +kernel

private def box27034_5_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram82_left.bind (run row27034Orientation.signs 19 0x9062926090b460b4b96464b0b45090b6b964504154b0b450504154b0546050b1b140b496b460))).map Grid.toRows)
private def box27034_5_gram83_run0 : Option (Grid 12) := box27034_5_gram83_run0Rows.map Grid.ofRows
private theorem box27034_5_gram83_run0_eq : (box27034_5_gram82_left.bind (run row27034Orientation.signs 19 0x9062926090b460b4b96464b0b45090b6b964504154b0b450504154b0546050b1b140b496b460)) = box27034_5_gram83_run0 := by decide +kernel

private theorem box27034_5_gram83_run : box27034_5_gram82_left.bind (run row27034Orientation.signs 19 0x9062926090b460b4b96464b0b45090b6b964504154b0b450504154b0546050b1b140b496b460) = box27034_5_gram83_run0 :=
  box27034_5_gram83_run0_eq

def box27034_5_gram83 : Tree 12 := .close 19 0x9062926090b460b4b96464b0b45090b6b964504154b0b450504154b0546050b1b140b496b460
private theorem box27034_5_gram83_checked : box27034_5_gram83.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram82_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram83_run (by decide +kernel)

private def box27034_5_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram82_right.bind (run row27034Orientation.signs 8 0xb05450b3504154b0b3405041b4605460))).map Grid.toRows)
private def box27034_5_gram84_run0 : Option (Grid 12) := box27034_5_gram84_run0Rows.map Grid.ofRows
private theorem box27034_5_gram84_run0_eq : (box27034_5_gram82_right.bind (run row27034Orientation.signs 8 0xb05450b3504154b0b3405041b4605460)) = box27034_5_gram84_run0 := by decide +kernel

private theorem box27034_5_gram84_run : box27034_5_gram82_right.bind (run row27034Orientation.signs 8 0xb05450b3504154b0b3405041b4605460) = box27034_5_gram84_run0 :=
  box27034_5_gram84_run0_eq

def box27034_5_gram84 : Tree 12 := .close 8 0xb05450b3504154b0b3405041b4605460
private theorem box27034_5_gram84_checked : box27034_5_gram84.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram82_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram84_run (by decide +kernel)

def box27034_5_gram82 : Tree 12 := .split 5 0x65b050b1b430b130b410 4 6 (-65738790323292) box27034_5_gram83 box27034_5_gram84
private theorem box27034_5_gram82_checked : box27034_5_gram82.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram72_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram82_run box27034_5_gram82_left_eq box27034_5_gram82_right_eq box27034_5_gram83_checked box27034_5_gram84_checked

def box27034_5_gram72 : Tree 12 := .split 1 0x6140 0 11 (-31001154100545) box27034_5_gram73 box27034_5_gram82
private theorem box27034_5_gram72_checked : box27034_5_gram72.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram71_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram72_run box27034_5_gram72_left_eq box27034_5_gram72_right_eq box27034_5_gram73_checked box27034_5_gram82_checked

private theorem box27034_5_gram85_run : box27034_5_gram71_right.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram71_right :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram71_right

private def box27034_5_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram71_right 0 0 0 11 (-31001154100545) false).map Grid.toRows)
private def box27034_5_gram85_left : Option (Grid 12) := box27034_5_gram85_leftRows.map Grid.ofRows
private theorem box27034_5_gram85_left_eq : splitChild? row27034Orientation.signs box27034_5_gram71_right 0 0 0 11 (-31001154100545) false = box27034_5_gram85_left := by decide +kernel

private def box27034_5_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram71_right 0 0 0 11 (-31001154100545) true).map Grid.toRows)
private def box27034_5_gram85_right : Option (Grid 12) := box27034_5_gram85_rightRows.map Grid.ofRows
private theorem box27034_5_gram85_right_eq : splitChild? row27034Orientation.signs box27034_5_gram71_right 0 0 0 11 (-31001154100545) true = box27034_5_gram85_right := by decide +kernel

private def box27034_5_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram85_left.bind (run row27034Orientation.signs 15 0x4230321060b2b2602130321060b2b26021306310321060b261b021b0b210))).map Grid.toRows)
private def box27034_5_gram86_run0 : Option (Grid 12) := box27034_5_gram86_run0Rows.map Grid.ofRows
private theorem box27034_5_gram86_run0_eq : (box27034_5_gram85_left.bind (run row27034Orientation.signs 15 0x4230321060b2b2602130321060b2b26021306310321060b261b021b0b210)) = box27034_5_gram86_run0 := by decide +kernel

private theorem box27034_5_gram86_run : box27034_5_gram85_left.bind (run row27034Orientation.signs 15 0x4230321060b2b2602130321060b2b26021306310321060b261b021b0b210) = box27034_5_gram86_run0 :=
  box27034_5_gram86_run0_eq

private def box27034_5_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram86_run0 0 0 4 6 (-65738790323292) false).map Grid.toRows)
private def box27034_5_gram86_left : Option (Grid 12) := box27034_5_gram86_leftRows.map Grid.ofRows
private theorem box27034_5_gram86_left_eq : splitChild? row27034Orientation.signs box27034_5_gram86_run0 0 0 4 6 (-65738790323292) false = box27034_5_gram86_left := by decide +kernel

private def box27034_5_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram86_run0 0 0 4 6 (-65738790323292) true).map Grid.toRows)
private def box27034_5_gram86_right : Option (Grid 12) := box27034_5_gram86_rightRows.map Grid.ofRows
private theorem box27034_5_gram86_right_eq : splitChild? row27034Orientation.signs box27034_5_gram86_run0 0 0 4 6 (-65738790323292) true = box27034_5_gram86_right := by decide +kernel

private def box27034_5_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram86_left.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_5_gram87_run0 : Option (Grid 12) := box27034_5_gram87_run0Rows.map Grid.ofRows
private theorem box27034_5_gram87_run0_eq : (box27034_5_gram86_left.bind (run row27034Orientation.signs 1 0x4296)) = box27034_5_gram87_run0 := by decide +kernel

private theorem box27034_5_gram87_run : box27034_5_gram86_left.bind (run row27034Orientation.signs 1 0x4296) = box27034_5_gram87_run0 :=
  box27034_5_gram87_run0_eq

private def box27034_5_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram87_run0 0 0 0 11 (-54701719368611) false).map Grid.toRows)
private def box27034_5_gram87_left : Option (Grid 12) := box27034_5_gram87_leftRows.map Grid.ofRows
private theorem box27034_5_gram87_left_eq : splitChild? row27034Orientation.signs box27034_5_gram87_run0 0 0 0 11 (-54701719368611) false = box27034_5_gram87_left := by decide +kernel

private def box27034_5_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram87_run0 0 0 0 11 (-54701719368611) true).map Grid.toRows)
private def box27034_5_gram87_right : Option (Grid 12) := box27034_5_gram87_rightRows.map Grid.ofRows
private theorem box27034_5_gram87_right_eq : splitChild? row27034Orientation.signs box27034_5_gram87_run0 0 0 0 11 (-54701719368611) true = box27034_5_gram87_right := by decide +kernel

private def box27034_5_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram87_left.bind (run row27034Orientation.signs 31 0xb48384b0b460b34064204296b483804360b24260b34092b6b96484b3b483b260b340b48360b2b260b340b48360b2b260b34060b2423121b0b460b260b410))).map Grid.toRows)
private def box27034_5_gram88_run0 : Option (Grid 12) := box27034_5_gram88_run0Rows.map Grid.ofRows
private theorem box27034_5_gram88_run0_eq : (box27034_5_gram87_left.bind (run row27034Orientation.signs 31 0xb48384b0b460b34064204296b483804360b24260b34092b6b96484b3b483b260b340b48360b2b260b340b48360b2b260b34060b2423121b0b460b260b410)) = box27034_5_gram88_run0 := by decide +kernel

private theorem box27034_5_gram88_run : box27034_5_gram87_left.bind (run row27034Orientation.signs 31 0xb48384b0b460b34064204296b483804360b24260b34092b6b96484b3b483b260b340b48360b2b260b340b48360b2b260b34060b2423121b0b460b260b410) = box27034_5_gram88_run0 :=
  box27034_5_gram88_run0_eq

def box27034_5_gram88 : Tree 12 := .close 31 0xb48384b0b460b34064204296b483804360b24260b34092b6b96484b3b483b260b340b48360b2b260b340b48360b2b260b34060b2423121b0b460b260b410
private theorem box27034_5_gram88_checked : box27034_5_gram88.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram87_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram88_run (by decide +kernel)

private def box27034_5_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram87_right.bind (run row27034Orientation.signs 5 0x60b242b0b460b260b410))).map Grid.toRows)
private def box27034_5_gram89_run0 : Option (Grid 12) := box27034_5_gram89_run0Rows.map Grid.ofRows
private theorem box27034_5_gram89_run0_eq : (box27034_5_gram87_right.bind (run row27034Orientation.signs 5 0x60b242b0b460b260b410)) = box27034_5_gram89_run0 := by decide +kernel

private theorem box27034_5_gram89_run : box27034_5_gram87_right.bind (run row27034Orientation.signs 5 0x60b242b0b460b260b410) = box27034_5_gram89_run0 :=
  box27034_5_gram89_run0_eq

private def box27034_5_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram89_run0 0 0 4 6 (-89116408366095) false).map Grid.toRows)
private def box27034_5_gram89_left : Option (Grid 12) := box27034_5_gram89_leftRows.map Grid.ofRows
private theorem box27034_5_gram89_left_eq : splitChild? row27034Orientation.signs box27034_5_gram89_run0 0 0 4 6 (-89116408366095) false = box27034_5_gram89_left := by decide +kernel

private def box27034_5_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram89_run0 0 0 4 6 (-89116408366095) true).map Grid.toRows)
private def box27034_5_gram89_right : Option (Grid 12) := box27034_5_gram89_rightRows.map Grid.ofRows
private theorem box27034_5_gram89_right_eq : splitChild? row27034Orientation.signs box27034_5_gram89_run0 0 0 4 6 (-89116408366095) true = box27034_5_gram89_right := by decide +kernel

private def box27034_5_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram89_left.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_5_gram90_run0 : Option (Grid 12) := box27034_5_gram90_run0Rows.map Grid.ofRows
private theorem box27034_5_gram90_run0_eq : (box27034_5_gram89_left.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_5_gram90_run0 := by decide +kernel

private theorem box27034_5_gram90_run : box27034_5_gram89_left.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_5_gram90_run0 :=
  box27034_5_gram90_run0_eq

def box27034_5_gram90 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_5_gram90_checked : box27034_5_gram90.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram89_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram90_run (by decide +kernel)

private def box27034_5_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram89_right.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_5_gram91_run0 : Option (Grid 12) := box27034_5_gram91_run0Rows.map Grid.ofRows
private theorem box27034_5_gram91_run0_eq : (box27034_5_gram89_right.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_5_gram91_run0 := by decide +kernel

private theorem box27034_5_gram91_run : box27034_5_gram89_right.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_5_gram91_run0 :=
  box27034_5_gram91_run0_eq

def box27034_5_gram91 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_5_gram91_checked : box27034_5_gram91.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram89_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram91_run (by decide +kernel)

def box27034_5_gram89 : Tree 12 := .split 5 0x60b242b0b460b260b410 4 6 (-89116408366095) box27034_5_gram90 box27034_5_gram91
private theorem box27034_5_gram89_checked : box27034_5_gram89.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram87_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram89_run box27034_5_gram89_left_eq box27034_5_gram89_right_eq box27034_5_gram90_checked box27034_5_gram91_checked

def box27034_5_gram87 : Tree 12 := .split 1 0x4296 0 11 (-54701719368611) box27034_5_gram88 box27034_5_gram89
private theorem box27034_5_gram87_checked : box27034_5_gram87.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram86_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram87_run box27034_5_gram87_left_eq box27034_5_gram87_right_eq box27034_5_gram88_checked box27034_5_gram89_checked

private theorem box27034_5_gram92_run : box27034_5_gram86_right.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram86_right :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram86_right

private def box27034_5_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram86_right 0 0 0 11 (-54701719368611) false).map Grid.toRows)
private def box27034_5_gram92_left : Option (Grid 12) := box27034_5_gram92_leftRows.map Grid.ofRows
private theorem box27034_5_gram92_left_eq : splitChild? row27034Orientation.signs box27034_5_gram86_right 0 0 0 11 (-54701719368611) false = box27034_5_gram92_left := by decide +kernel

private def box27034_5_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram86_right 0 0 0 11 (-54701719368611) true).map Grid.toRows)
private def box27034_5_gram92_right : Option (Grid 12) := box27034_5_gram92_rightRows.map Grid.ofRows
private theorem box27034_5_gram92_right_eq : splitChild? row27034Orientation.signs box27034_5_gram86_right 0 0 0 11 (-54701719368611) true = box27034_5_gram92_right := by decide +kernel

private def box27034_5_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram92_left.bind (run row27034Orientation.signs 26 0xb083804384b080b484b3b48384b0b460b340b483804360b2b34084b3b483b460b260b340b48360b2b260b320321060b221b0b410))).map Grid.toRows)
private def box27034_5_gram93_run0 : Option (Grid 12) := box27034_5_gram93_run0Rows.map Grid.ofRows
private theorem box27034_5_gram93_run0_eq : (box27034_5_gram92_left.bind (run row27034Orientation.signs 26 0xb083804384b080b484b3b48384b0b460b340b483804360b2b34084b3b483b460b260b340b48360b2b260b320321060b221b0b410)) = box27034_5_gram93_run0 := by decide +kernel

private theorem box27034_5_gram93_run : box27034_5_gram92_left.bind (run row27034Orientation.signs 26 0xb083804384b080b484b3b48384b0b460b340b483804360b2b34084b3b483b460b260b340b48360b2b260b320321060b221b0b410) = box27034_5_gram93_run0 :=
  box27034_5_gram93_run0_eq

def box27034_5_gram93 : Tree 12 := .close 26 0xb083804384b080b484b3b48384b0b460b340b483804360b2b34084b3b483b460b260b340b48360b2b260b320321060b221b0b410
private theorem box27034_5_gram93_checked : box27034_5_gram93.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram92_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram93_run (by decide +kernel)

private def box27034_5_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram92_right.bind (run row27034Orientation.signs 7 0x60b24231b260321060b221b0b260))).map Grid.toRows)
private def box27034_5_gram94_run0 : Option (Grid 12) := box27034_5_gram94_run0Rows.map Grid.ofRows
private theorem box27034_5_gram94_run0_eq : (box27034_5_gram92_right.bind (run row27034Orientation.signs 7 0x60b24231b260321060b221b0b260)) = box27034_5_gram94_run0 := by decide +kernel

private theorem box27034_5_gram94_run : box27034_5_gram92_right.bind (run row27034Orientation.signs 7 0x60b24231b260321060b221b0b260) = box27034_5_gram94_run0 :=
  box27034_5_gram94_run0_eq

private def box27034_5_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram94_run0 0 0 4 6 (-42361172280489) false).map Grid.toRows)
private def box27034_5_gram94_left : Option (Grid 12) := box27034_5_gram94_leftRows.map Grid.ofRows
private theorem box27034_5_gram94_left_eq : splitChild? row27034Orientation.signs box27034_5_gram94_run0 0 0 4 6 (-42361172280489) false = box27034_5_gram94_left := by decide +kernel

private def box27034_5_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram94_run0 0 0 4 6 (-42361172280489) true).map Grid.toRows)
private def box27034_5_gram94_right : Option (Grid 12) := box27034_5_gram94_rightRows.map Grid.ofRows
private theorem box27034_5_gram94_right_eq : splitChild? row27034Orientation.signs box27034_5_gram94_run0 0 0 4 6 (-42361172280489) true = box27034_5_gram94_right := by decide +kernel

private def box27034_5_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram94_left.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_5_gram95_run0 : Option (Grid 12) := box27034_5_gram95_run0Rows.map Grid.ofRows
private theorem box27034_5_gram95_run0_eq : (box27034_5_gram94_left.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_5_gram95_run0 := by decide +kernel

private theorem box27034_5_gram95_run : box27034_5_gram94_left.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_5_gram95_run0 :=
  box27034_5_gram95_run0_eq

def box27034_5_gram95 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_5_gram95_checked : box27034_5_gram95.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram94_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram95_run (by decide +kernel)

private def box27034_5_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram94_right.bind (run row27034Orientation.signs 10 0x3194936232403210429692644260216063406140))).map Grid.toRows)
private def box27034_5_gram96_run0 : Option (Grid 12) := box27034_5_gram96_run0Rows.map Grid.ofRows
private theorem box27034_5_gram96_run0_eq : (box27034_5_gram94_right.bind (run row27034Orientation.signs 10 0x3194936232403210429692644260216063406140)) = box27034_5_gram96_run0 := by decide +kernel

private theorem box27034_5_gram96_run : box27034_5_gram94_right.bind (run row27034Orientation.signs 10 0x3194936232403210429692644260216063406140) = box27034_5_gram96_run0 :=
  box27034_5_gram96_run0_eq

def box27034_5_gram96 : Tree 12 := .close 10 0x3194936232403210429692644260216063406140
private theorem box27034_5_gram96_checked : box27034_5_gram96.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram94_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram96_run (by decide +kernel)

def box27034_5_gram94 : Tree 12 := .split 7 0x60b24231b260321060b221b0b260 4 6 (-42361172280489) box27034_5_gram95 box27034_5_gram96
private theorem box27034_5_gram94_checked : box27034_5_gram94.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram92_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram94_run box27034_5_gram94_left_eq box27034_5_gram94_right_eq box27034_5_gram95_checked box27034_5_gram96_checked

def box27034_5_gram92 : Tree 12 := .split 0 0x0 0 11 (-54701719368611) box27034_5_gram93 box27034_5_gram94
private theorem box27034_5_gram92_checked : box27034_5_gram92.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram86_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram92_run box27034_5_gram92_left_eq box27034_5_gram92_right_eq box27034_5_gram93_checked box27034_5_gram94_checked

def box27034_5_gram86 : Tree 12 := .split 15 0x4230321060b2b2602130321060b2b26021306310321060b261b021b0b210 4 6 (-65738790323292) box27034_5_gram87 box27034_5_gram92
private theorem box27034_5_gram86_checked : box27034_5_gram86.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram85_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram86_run box27034_5_gram86_left_eq box27034_5_gram86_right_eq box27034_5_gram87_checked box27034_5_gram92_checked

private def box27034_5_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram85_right.bind (run row27034Orientation.signs 3 0x60b261b0b410))).map Grid.toRows)
private def box27034_5_gram97_run0 : Option (Grid 12) := box27034_5_gram97_run0Rows.map Grid.ofRows
private theorem box27034_5_gram97_run0_eq : (box27034_5_gram85_right.bind (run row27034Orientation.signs 3 0x60b261b0b410)) = box27034_5_gram97_run0 := by decide +kernel

private theorem box27034_5_gram97_run : box27034_5_gram85_right.bind (run row27034Orientation.signs 3 0x60b261b0b410) = box27034_5_gram97_run0 :=
  box27034_5_gram97_run0_eq

private def box27034_5_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram97_run0 0 0 4 6 (-65738790323292) false).map Grid.toRows)
private def box27034_5_gram97_left : Option (Grid 12) := box27034_5_gram97_leftRows.map Grid.ofRows
private theorem box27034_5_gram97_left_eq : splitChild? row27034Orientation.signs box27034_5_gram97_run0 0 0 4 6 (-65738790323292) false = box27034_5_gram97_left := by decide +kernel

private def box27034_5_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram97_run0 0 0 4 6 (-65738790323292) true).map Grid.toRows)
private def box27034_5_gram97_right : Option (Grid 12) := box27034_5_gram97_rightRows.map Grid.ofRows
private theorem box27034_5_gram97_right_eq : splitChild? row27034Orientation.signs box27034_5_gram97_run0 0 0 4 6 (-65738790323292) true = box27034_5_gram97_right := by decide +kernel

private def box27034_5_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram97_left.bind (run row27034Orientation.signs 3 0xb49642966140))).map Grid.toRows)
private def box27034_5_gram98_run0 : Option (Grid 12) := box27034_5_gram98_run0Rows.map Grid.ofRows
private theorem box27034_5_gram98_run0_eq : (box27034_5_gram97_left.bind (run row27034Orientation.signs 3 0xb49642966140)) = box27034_5_gram98_run0 := by decide +kernel

private theorem box27034_5_gram98_run : box27034_5_gram97_left.bind (run row27034Orientation.signs 3 0xb49642966140) = box27034_5_gram98_run0 :=
  box27034_5_gram98_run0_eq

private def box27034_5_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram98_run0 0 0 0 6 (119927407978056) false).map Grid.toRows)
private def box27034_5_gram98_left : Option (Grid 12) := box27034_5_gram98_leftRows.map Grid.ofRows
private theorem box27034_5_gram98_left_eq : splitChild? row27034Orientation.signs box27034_5_gram98_run0 0 0 0 6 (119927407978056) false = box27034_5_gram98_left := by decide +kernel

private def box27034_5_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram98_run0 0 0 0 6 (119927407978056) true).map Grid.toRows)
private def box27034_5_gram98_right : Option (Grid 12) := box27034_5_gram98_rightRows.map Grid.ofRows
private theorem box27034_5_gram98_right_eq : splitChild? row27034Orientation.signs box27034_5_gram98_run0 0 0 0 6 (119927407978056) true = box27034_5_gram98_right := by decide +kernel

private def box27034_5_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram98_left.bind (run row27034Orientation.signs 4 0x9364b46063406310))).map Grid.toRows)
private def box27034_5_gram99_run0 : Option (Grid 12) := box27034_5_gram99_run0Rows.map Grid.ofRows
private theorem box27034_5_gram99_run0_eq : (box27034_5_gram98_left.bind (run row27034Orientation.signs 4 0x9364b46063406310)) = box27034_5_gram99_run0 := by decide +kernel

private theorem box27034_5_gram99_run : box27034_5_gram98_left.bind (run row27034Orientation.signs 4 0x9364b46063406310) = box27034_5_gram99_run0 :=
  box27034_5_gram99_run0_eq

private def box27034_5_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram99_run0 0 0 0 11 (-7300588832480) false).map Grid.toRows)
private def box27034_5_gram99_left : Option (Grid 12) := box27034_5_gram99_leftRows.map Grid.ofRows
private theorem box27034_5_gram99_left_eq : splitChild? row27034Orientation.signs box27034_5_gram99_run0 0 0 0 11 (-7300588832480) false = box27034_5_gram99_left := by decide +kernel

private def box27034_5_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram99_run0 0 0 0 11 (-7300588832480) true).map Grid.toRows)
private def box27034_5_gram99_right : Option (Grid 12) := box27034_5_gram99_rightRows.map Grid.ofRows
private theorem box27034_5_gram99_right_eq : splitChild? row27034Orientation.signs box27034_5_gram99_run0 0 0 0 11 (-7300588832480) true = box27034_5_gram99_right := by decide +kernel

private def box27034_5_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram99_left.bind (run row27034Orientation.signs 8 0x6420429692b3b96342b032b0b260b340))).map Grid.toRows)
private def box27034_5_gram100_run0 : Option (Grid 12) := box27034_5_gram100_run0Rows.map Grid.ofRows
private theorem box27034_5_gram100_run0_eq : (box27034_5_gram99_left.bind (run row27034Orientation.signs 8 0x6420429692b3b96342b032b0b260b340)) = box27034_5_gram100_run0 := by decide +kernel

private theorem box27034_5_gram100_run : box27034_5_gram99_left.bind (run row27034Orientation.signs 8 0x6420429692b3b96342b032b0b260b340) = box27034_5_gram100_run0 :=
  box27034_5_gram100_run0_eq

def box27034_5_gram100 : Tree 12 := .close 8 0x6420429692b3b96342b032b0b260b340
private theorem box27034_5_gram100_checked : box27034_5_gram100.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram99_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram100_run (by decide +kernel)

private def box27034_5_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram99_right.bind (run row27034Orientation.signs 8 0x6420429692b3b96342b032b0b260b340))).map Grid.toRows)
private def box27034_5_gram101_run0 : Option (Grid 12) := box27034_5_gram101_run0Rows.map Grid.ofRows
private theorem box27034_5_gram101_run0_eq : (box27034_5_gram99_right.bind (run row27034Orientation.signs 8 0x6420429692b3b96342b032b0b260b340)) = box27034_5_gram101_run0 := by decide +kernel

private theorem box27034_5_gram101_run : box27034_5_gram99_right.bind (run row27034Orientation.signs 8 0x6420429692b3b96342b032b0b260b340) = box27034_5_gram101_run0 :=
  box27034_5_gram101_run0_eq

def box27034_5_gram101 : Tree 12 := .close 8 0x6420429692b3b96342b032b0b260b340
private theorem box27034_5_gram101_checked : box27034_5_gram101.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram99_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram101_run (by decide +kernel)

def box27034_5_gram99 : Tree 12 := .split 4 0x9364b46063406310 0 11 (-7300588832480) box27034_5_gram100 box27034_5_gram101
private theorem box27034_5_gram99_checked : box27034_5_gram99.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram98_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram99_run box27034_5_gram99_left_eq box27034_5_gram99_right_eq box27034_5_gram100_checked box27034_5_gram101_checked

private def box27034_5_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram98_right.bind (run row27034Orientation.signs 12 0x423142103210936460b2b2602160614363406140631061b0))).map Grid.toRows)
private def box27034_5_gram102_run0 : Option (Grid 12) := box27034_5_gram102_run0Rows.map Grid.ofRows
private theorem box27034_5_gram102_run0_eq : (box27034_5_gram98_right.bind (run row27034Orientation.signs 12 0x423142103210936460b2b2602160614363406140631061b0)) = box27034_5_gram102_run0 := by decide +kernel

private theorem box27034_5_gram102_run : box27034_5_gram98_right.bind (run row27034Orientation.signs 12 0x423142103210936460b2b2602160614363406140631061b0) = box27034_5_gram102_run0 :=
  box27034_5_gram102_run0_eq

private def box27034_5_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram102_run0 0 0 0 11 (-7300588832480) false).map Grid.toRows)
private def box27034_5_gram102_left : Option (Grid 12) := box27034_5_gram102_leftRows.map Grid.ofRows
private theorem box27034_5_gram102_left_eq : splitChild? row27034Orientation.signs box27034_5_gram102_run0 0 0 0 11 (-7300588832480) false = box27034_5_gram102_left := by decide +kernel

private def box27034_5_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram102_run0 0 0 0 11 (-7300588832480) true).map Grid.toRows)
private def box27034_5_gram102_right : Option (Grid 12) := box27034_5_gram102_rightRows.map Grid.ofRows
private theorem box27034_5_gram102_right_eq : splitChild? row27034Orientation.signs box27034_5_gram102_run0 0 0 0 11 (-7300588832480) true = box27034_5_gram102_right := by decide +kernel

private def box27034_5_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram102_left.bind (run row27034Orientation.signs 5 0x642042969264426060b2))).map Grid.toRows)
private def box27034_5_gram103_run0 : Option (Grid 12) := box27034_5_gram103_run0Rows.map Grid.ofRows
private theorem box27034_5_gram103_run0_eq : (box27034_5_gram102_left.bind (run row27034Orientation.signs 5 0x642042969264426060b2)) = box27034_5_gram103_run0 := by decide +kernel

private theorem box27034_5_gram103_run : box27034_5_gram102_left.bind (run row27034Orientation.signs 5 0x642042969264426060b2) = box27034_5_gram103_run0 :=
  box27034_5_gram103_run0_eq

def box27034_5_gram103 : Tree 12 := .close 5 0x642042969264426060b2
private theorem box27034_5_gram103_checked : box27034_5_gram103.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram102_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram103_run (by decide +kernel)

private def box27034_5_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram102_right.bind (run row27034Orientation.signs 11 0x429692b3b96332b0b340b4204296926442b0b460b260))).map Grid.toRows)
private def box27034_5_gram104_run0 : Option (Grid 12) := box27034_5_gram104_run0Rows.map Grid.ofRows
private theorem box27034_5_gram104_run0_eq : (box27034_5_gram102_right.bind (run row27034Orientation.signs 11 0x429692b3b96332b0b340b4204296926442b0b460b260)) = box27034_5_gram104_run0 := by decide +kernel

private theorem box27034_5_gram104_run : box27034_5_gram102_right.bind (run row27034Orientation.signs 11 0x429692b3b96332b0b340b4204296926442b0b460b260) = box27034_5_gram104_run0 :=
  box27034_5_gram104_run0_eq

def box27034_5_gram104 : Tree 12 := .close 11 0x429692b3b96332b0b340b4204296926442b0b460b260
private theorem box27034_5_gram104_checked : box27034_5_gram104.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram102_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram104_run (by decide +kernel)

def box27034_5_gram102 : Tree 12 := .split 12 0x423142103210936460b2b2602160614363406140631061b0 0 11 (-7300588832480) box27034_5_gram103 box27034_5_gram104
private theorem box27034_5_gram102_checked : box27034_5_gram102.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram98_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram102_run box27034_5_gram102_left_eq box27034_5_gram102_right_eq box27034_5_gram103_checked box27034_5_gram104_checked

def box27034_5_gram98 : Tree 12 := .split 3 0xb49642966140 0 6 (119927407978056) box27034_5_gram99 box27034_5_gram102
private theorem box27034_5_gram98_checked : box27034_5_gram98.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram97_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram98_run box27034_5_gram98_left_eq box27034_5_gram98_right_eq box27034_5_gram99_checked box27034_5_gram102_checked

private theorem box27034_5_gram105_run : box27034_5_gram97_right.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram97_right :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram97_right

private def box27034_5_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram97_right 0 0 0 6 (119927407978056) false).map Grid.toRows)
private def box27034_5_gram105_left : Option (Grid 12) := box27034_5_gram105_leftRows.map Grid.ofRows
private theorem box27034_5_gram105_left_eq : splitChild? row27034Orientation.signs box27034_5_gram97_right 0 0 0 6 (119927407978056) false = box27034_5_gram105_left := by decide +kernel

private def box27034_5_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram97_right 0 0 0 6 (119927407978056) true).map Grid.toRows)
private def box27034_5_gram105_right : Option (Grid 12) := box27034_5_gram105_rightRows.map Grid.ofRows
private theorem box27034_5_gram105_right_eq : splitChild? row27034Orientation.signs box27034_5_gram97_right 0 0 0 6 (119927407978056) true = box27034_5_gram105_right := by decide +kernel

private def box27034_5_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram105_left.bind (run row27034Orientation.signs 19 0x40b5b064504154b0b450b451504154b05460506165b0b460b4105061b1606140614363406310))).map Grid.toRows)
private def box27034_5_gram106_run0 : Option (Grid 12) := box27034_5_gram106_run0Rows.map Grid.ofRows
private theorem box27034_5_gram106_run0_eq : (box27034_5_gram105_left.bind (run row27034Orientation.signs 19 0x40b5b064504154b0b450b451504154b05460506165b0b460b4105061b1606140614363406310)) = box27034_5_gram106_run0 := by decide +kernel

private theorem box27034_5_gram106_run : box27034_5_gram105_left.bind (run row27034Orientation.signs 19 0x40b5b064504154b0b450b451504154b05460506165b0b460b4105061b1606140614363406310) = box27034_5_gram106_run0 :=
  box27034_5_gram106_run0_eq

def box27034_5_gram106 : Tree 12 := .close 19 0x40b5b064504154b0b450b451504154b05460506165b0b460b4105061b1606140614363406310
private theorem box27034_5_gram106_checked : box27034_5_gram106.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram105_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram106_run (by decide +kernel)

private def box27034_5_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram105_right.bind (run row27034Orientation.signs 11 0x4210216063406140614360b26310906461b0b2606340))).map Grid.toRows)
private def box27034_5_gram107_run0 : Option (Grid 12) := box27034_5_gram107_run0Rows.map Grid.ofRows
private theorem box27034_5_gram107_run0_eq : (box27034_5_gram105_right.bind (run row27034Orientation.signs 11 0x4210216063406140614360b26310906461b0b2606340)) = box27034_5_gram107_run0 := by decide +kernel

private theorem box27034_5_gram107_run : box27034_5_gram105_right.bind (run row27034Orientation.signs 11 0x4210216063406140614360b26310906461b0b2606340) = box27034_5_gram107_run0 :=
  box27034_5_gram107_run0_eq

private def box27034_5_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram107_run0 0 0 0 11 (-7300588832480) false).map Grid.toRows)
private def box27034_5_gram107_left : Option (Grid 12) := box27034_5_gram107_leftRows.map Grid.ofRows
private theorem box27034_5_gram107_left_eq : splitChild? row27034Orientation.signs box27034_5_gram107_run0 0 0 0 11 (-7300588832480) false = box27034_5_gram107_left := by decide +kernel

private def box27034_5_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram107_run0 0 0 0 11 (-7300588832480) true).map Grid.toRows)
private def box27034_5_gram107_right : Option (Grid 12) := box27034_5_gram107_rightRows.map Grid.ofRows
private theorem box27034_5_gram107_right_eq : splitChild? row27034Orientation.signs box27034_5_gram107_run0 0 0 0 11 (-7300588832480) true = box27034_5_gram107_right := by decide +kernel

private def box27034_5_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram107_left.bind (run row27034Orientation.signs 32 0x9043936290629341903132b0b350b3409264914393629341504154b032b0b460b2604260b340634092649164546360b25061b460b2604260614060b242b0b460b260b410))).map Grid.toRows)
private def box27034_5_gram108_run0 : Option (Grid 12) := box27034_5_gram108_run0Rows.map Grid.ofRows
private theorem box27034_5_gram108_run0_eq : (box27034_5_gram107_left.bind (run row27034Orientation.signs 32 0x9043936290629341903132b0b350b3409264914393629341504154b032b0b460b2604260b340634092649164546360b25061b460b2604260614060b242b0b460b260b410)) = box27034_5_gram108_run0 := by decide +kernel

private def box27034_5_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram108_run0.bind (run row27034Orientation.signs 2 0x90439362))).map Grid.toRows)
private def box27034_5_gram108_run32 : Option (Grid 12) := box27034_5_gram108_run32Rows.map Grid.ofRows
private theorem box27034_5_gram108_run32_eq : (box27034_5_gram108_run0.bind (run row27034Orientation.signs 2 0x90439362)) = box27034_5_gram108_run32 := by decide +kernel

private theorem box27034_5_gram108_run : box27034_5_gram107_left.bind (run row27034Orientation.signs 34 0x9043936290629341903132b0b350b3409264914393629341504154b032b0b460b2604260b340634092649164546360b25061b460b2604260614060b242b0b460b260b410) = box27034_5_gram108_run32 :=
  run_from_eq row27034Orientation.signs 32 2 0x9043936290629341903132b0b350b3409264914393629341504154b032b0b460b2604260b340634092649164546360b25061b460b2604260614060b242b0b460b260b410 box27034_5_gram108_run0_eq (box27034_5_gram108_run32_eq)

def box27034_5_gram108 : Tree 12 := .close 34 0x9043936290629341903132b0b350b3409264914393629341504154b032b0b460b2604260b340634092649164546360b25061b460b2604260614060b242b0b460b260b410
private theorem box27034_5_gram108_checked : box27034_5_gram108.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram107_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram108_run (by decide +kernel)

private def box27034_5_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram107_right.bind (run row27034Orientation.signs 16 0x64204296926464b042b0b450504154b0b460b410546350b1b260b160b430b130))).map Grid.toRows)
private def box27034_5_gram109_run0 : Option (Grid 12) := box27034_5_gram109_run0Rows.map Grid.ofRows
private theorem box27034_5_gram109_run0_eq : (box27034_5_gram107_right.bind (run row27034Orientation.signs 16 0x64204296926464b042b0b450504154b0b460b410546350b1b260b160b430b130)) = box27034_5_gram109_run0 := by decide +kernel

private theorem box27034_5_gram109_run : box27034_5_gram107_right.bind (run row27034Orientation.signs 16 0x64204296926464b042b0b450504154b0b460b410546350b1b260b160b430b130) = box27034_5_gram109_run0 :=
  box27034_5_gram109_run0_eq

def box27034_5_gram109 : Tree 12 := .close 16 0x64204296926464b042b0b450504154b0b460b410546350b1b260b160b430b130
private theorem box27034_5_gram109_checked : box27034_5_gram109.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram107_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram109_run (by decide +kernel)

def box27034_5_gram107 : Tree 12 := .split 11 0x4210216063406140614360b26310906461b0b2606340 0 11 (-7300588832480) box27034_5_gram108 box27034_5_gram109
private theorem box27034_5_gram107_checked : box27034_5_gram107.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram105_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram107_run box27034_5_gram107_left_eq box27034_5_gram107_right_eq box27034_5_gram108_checked box27034_5_gram109_checked

def box27034_5_gram105 : Tree 12 := .split 0 0x0 0 6 (119927407978056) box27034_5_gram106 box27034_5_gram107
private theorem box27034_5_gram105_checked : box27034_5_gram105.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram97_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram105_run box27034_5_gram105_left_eq box27034_5_gram105_right_eq box27034_5_gram106_checked box27034_5_gram107_checked

def box27034_5_gram97 : Tree 12 := .split 3 0x60b261b0b410 4 6 (-65738790323292) box27034_5_gram98 box27034_5_gram105
private theorem box27034_5_gram97_checked : box27034_5_gram97.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram85_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram97_run box27034_5_gram97_left_eq box27034_5_gram97_right_eq box27034_5_gram98_checked box27034_5_gram105_checked

def box27034_5_gram85 : Tree 12 := .split 0 0x0 0 11 (-31001154100545) box27034_5_gram86 box27034_5_gram97
private theorem box27034_5_gram85_checked : box27034_5_gram85.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram71_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram85_run box27034_5_gram85_left_eq box27034_5_gram85_right_eq box27034_5_gram86_checked box27034_5_gram97_checked

def box27034_5_gram71 : Tree 12 := .split 0 0x0 0 6 (86737045200005) box27034_5_gram72 box27034_5_gram85
theorem box27034_5_gram71_checked : box27034_5_gram71.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram7_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram71_run box27034_5_gram71_left_eq box27034_5_gram71_right_eq box27034_5_gram72_checked box27034_5_gram85_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
