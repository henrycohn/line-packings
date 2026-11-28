module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box06.Bounds

/-! # Gram checks for row 29512 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29512_6_gram32_run : box29512_6_gram0_right.bind (run row29512Orientation.signs 0 0x0) = box29512_6_gram0_right :=
  run_from_zero row29512Orientation.signs 0 box29512_6_gram0_right

private def box29512_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram0_right 0 0 0 8 (115447380884958) false).map Grid.toRows)
private def box29512_6_gram32_left : Option (Grid 12) := box29512_6_gram32_leftRows.map Grid.ofRows
private theorem box29512_6_gram32_left_eq : splitChild? row29512Orientation.signs box29512_6_gram0_right 0 0 0 8 (115447380884958) false = box29512_6_gram32_left := by decide +kernel

private def box29512_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram0_right 0 0 0 8 (115447380884958) true).map Grid.toRows)
private def box29512_6_gram32_right : Option (Grid 12) := box29512_6_gram32_rightRows.map Grid.ofRows
private theorem box29512_6_gram32_right_eq : splitChild? row29512Orientation.signs box29512_6_gram0_right 0 0 0 8 (115447380884958) true = box29512_6_gram32_right := by decide +kernel

private def box29512_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram32_left.bind (run row29512Orientation.signs 32 0x8073804370437381837187a0a7808470a7408130a09883a5a974a074908394739781837180718541834181a4a78454a384708740a1408140a374a0748130a784a0828470837087408720))).map Grid.toRows)
private def box29512_6_gram33_run0 : Option (Grid 12) := box29512_6_gram33_run0Rows.map Grid.ofRows
private theorem box29512_6_gram33_run0_eq : (box29512_6_gram32_left.bind (run row29512Orientation.signs 32 0x8073804370437381837187a0a7808470a7408130a09883a5a974a074908394739781837180718541834181a4a78454a384708740a1408140a374a0748130a784a0828470837087408720)) = box29512_6_gram33_run0 := by decide +kernel

private def box29512_6_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram33_run0.bind (run row29512Orientation.signs 5 0x80738043704373818371))).map Grid.toRows)
private def box29512_6_gram33_run32 : Option (Grid 12) := box29512_6_gram33_run32Rows.map Grid.ofRows
private theorem box29512_6_gram33_run32_eq : (box29512_6_gram33_run0.bind (run row29512Orientation.signs 5 0x80738043704373818371)) = box29512_6_gram33_run32 := by decide +kernel

private theorem box29512_6_gram33_run : box29512_6_gram32_left.bind (run row29512Orientation.signs 37 0x8073804370437381837187a0a7808470a7408130a09883a5a974a074908394739781837180718541834181a4a78454a384708740a1408140a374a0748130a784a0828470837087408720) = box29512_6_gram33_run32 :=
  run_from_eq row29512Orientation.signs 32 5 0x8073804370437381837187a0a7808470a7408130a09883a5a974a074908394739781837180718541834181a4a78454a384708740a1408140a374a0748130a784a0828470837087408720 box29512_6_gram33_run0_eq (box29512_6_gram33_run32_eq)

def box29512_6_gram33 : Tree 12 := .close 37 0x8073804370437381837187a0a7808470a7408130a09883a5a974a074908394739781837180718541834181a4a78454a384708740a1408140a374a0748130a784a0828470837087408720
private theorem box29512_6_gram33_checked : box29512_6_gram33.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram32_left = true :=
  Tree.checkToFrom_close_eq box29512_6_gram33_run (by decide +kernel)

private theorem box29512_6_gram34_run : box29512_6_gram32_right.bind (run row29512Orientation.signs 0 0x0) = box29512_6_gram32_right :=
  run_from_zero row29512Orientation.signs 0 box29512_6_gram32_right

private def box29512_6_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram32_right 0 0 4 8 (-66641564686245) false).map Grid.toRows)
private def box29512_6_gram34_left : Option (Grid 12) := box29512_6_gram34_leftRows.map Grid.ofRows
private theorem box29512_6_gram34_left_eq : splitChild? row29512Orientation.signs box29512_6_gram32_right 0 0 4 8 (-66641564686245) false = box29512_6_gram34_left := by decide +kernel

private def box29512_6_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram32_right 0 0 4 8 (-66641564686245) true).map Grid.toRows)
private def box29512_6_gram34_right : Option (Grid 12) := box29512_6_gram34_rightRows.map Grid.ofRows
private theorem box29512_6_gram34_right_eq : splitChild? row29512Orientation.signs box29512_6_gram32_right 0 0 4 8 (-66641564686245) true = box29512_6_gram34_right := by decide +kernel

private def box29512_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram34_left.bind (run row29512Orientation.signs 1 0x8374))).map Grid.toRows)
private def box29512_6_gram35_run0 : Option (Grid 12) := box29512_6_gram35_run0Rows.map Grid.ofRows
private theorem box29512_6_gram35_run0_eq : (box29512_6_gram34_left.bind (run row29512Orientation.signs 1 0x8374)) = box29512_6_gram35_run0 := by decide +kernel

private theorem box29512_6_gram35_run : box29512_6_gram34_left.bind (run row29512Orientation.signs 1 0x8374) = box29512_6_gram35_run0 :=
  box29512_6_gram35_run0_eq

private def box29512_6_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram35_run0 0 0 0 8 (160910657686000) false).map Grid.toRows)
private def box29512_6_gram35_left : Option (Grid 12) := box29512_6_gram35_leftRows.map Grid.ofRows
private theorem box29512_6_gram35_left_eq : splitChild? row29512Orientation.signs box29512_6_gram35_run0 0 0 0 8 (160910657686000) false = box29512_6_gram35_left := by decide +kernel

private def box29512_6_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram35_run0 0 0 0 8 (160910657686000) true).map Grid.toRows)
private def box29512_6_gram35_right : Option (Grid 12) := box29512_6_gram35_rightRows.map Grid.ofRows
private theorem box29512_6_gram35_right_eq : splitChild? row29512Orientation.signs box29512_6_gram35_run0 0 0 0 8 (160910657686000) true = box29512_6_gram35_right := by decide +kernel

private def box29512_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram35_left.bind (run row29512Orientation.signs 1 0x8130))).map Grid.toRows)
private def box29512_6_gram36_run0 : Option (Grid 12) := box29512_6_gram36_run0Rows.map Grid.ofRows
private theorem box29512_6_gram36_run0_eq : (box29512_6_gram35_left.bind (run row29512Orientation.signs 1 0x8130)) = box29512_6_gram36_run0 := by decide +kernel

private theorem box29512_6_gram36_run : box29512_6_gram35_left.bind (run row29512Orientation.signs 1 0x8130) = box29512_6_gram36_run0 :=
  box29512_6_gram36_run0_eq

private def box29512_6_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram36_run0 0 0 4 8 (-89930292986378) false).map Grid.toRows)
private def box29512_6_gram36_left : Option (Grid 12) := box29512_6_gram36_leftRows.map Grid.ofRows
private theorem box29512_6_gram36_left_eq : splitChild? row29512Orientation.signs box29512_6_gram36_run0 0 0 4 8 (-89930292986378) false = box29512_6_gram36_left := by decide +kernel

private def box29512_6_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram36_run0 0 0 4 8 (-89930292986378) true).map Grid.toRows)
private def box29512_6_gram36_right : Option (Grid 12) := box29512_6_gram36_rightRows.map Grid.ofRows
private theorem box29512_6_gram36_right_eq : splitChild? row29512Orientation.signs box29512_6_gram36_run0 0 0 4 8 (-89930292986378) true = box29512_6_gram36_right := by decide +kernel

private def box29512_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram36_left.bind (run row29512Orientation.signs 1 0xa284))).map Grid.toRows)
private def box29512_6_gram37_run0 : Option (Grid 12) := box29512_6_gram37_run0Rows.map Grid.ofRows
private theorem box29512_6_gram37_run0_eq : (box29512_6_gram36_left.bind (run row29512Orientation.signs 1 0xa284)) = box29512_6_gram37_run0 := by decide +kernel

private theorem box29512_6_gram37_run : box29512_6_gram36_left.bind (run row29512Orientation.signs 1 0xa284) = box29512_6_gram37_run0 :=
  box29512_6_gram37_run0_eq

private def box29512_6_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram37_run0 0 0 0 8 (138179019285479) false).map Grid.toRows)
private def box29512_6_gram37_left : Option (Grid 12) := box29512_6_gram37_leftRows.map Grid.ofRows
private theorem box29512_6_gram37_left_eq : splitChild? row29512Orientation.signs box29512_6_gram37_run0 0 0 0 8 (138179019285479) false = box29512_6_gram37_left := by decide +kernel

private def box29512_6_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram37_run0 0 0 0 8 (138179019285479) true).map Grid.toRows)
private def box29512_6_gram37_right : Option (Grid 12) := box29512_6_gram37_rightRows.map Grid.ofRows
private theorem box29512_6_gram37_right_eq : splitChild? row29512Orientation.signs box29512_6_gram37_run0 0 0 0 8 (138179019285479) true = box29512_6_gram37_right := by decide +kernel

private def box29512_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram37_left.bind (run row29512Orientation.signs 9 0xa08770a4a784a084a0828742872142808140))).map Grid.toRows)
private def box29512_6_gram38_run0 : Option (Grid 12) := box29512_6_gram38_run0Rows.map Grid.ofRows
private theorem box29512_6_gram38_run0_eq : (box29512_6_gram37_left.bind (run row29512Orientation.signs 9 0xa08770a4a784a084a0828742872142808140)) = box29512_6_gram38_run0 := by decide +kernel

private theorem box29512_6_gram38_run : box29512_6_gram37_left.bind (run row29512Orientation.signs 9 0xa08770a4a784a084a0828742872142808140) = box29512_6_gram38_run0 :=
  box29512_6_gram38_run0_eq

def box29512_6_gram38 : Tree 12 := .close 9 0xa08770a4a784a084a0828742872142808140
private theorem box29512_6_gram38_checked : box29512_6_gram38.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram37_left = true :=
  Tree.checkToFrom_close_eq box29512_6_gram38_run (by decide +kernel)

private def box29512_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram37_right.bind (run row29512Orientation.signs 6 0x40a8a087a784874087424280))).map Grid.toRows)
private def box29512_6_gram39_run0 : Option (Grid 12) := box29512_6_gram39_run0Rows.map Grid.ofRows
private theorem box29512_6_gram39_run0_eq : (box29512_6_gram37_right.bind (run row29512Orientation.signs 6 0x40a8a087a784874087424280)) = box29512_6_gram39_run0 := by decide +kernel

private theorem box29512_6_gram39_run : box29512_6_gram37_right.bind (run row29512Orientation.signs 6 0x40a8a087a784874087424280) = box29512_6_gram39_run0 :=
  box29512_6_gram39_run0_eq

def box29512_6_gram39 : Tree 12 := .close 6 0x40a8a087a784874087424280
private theorem box29512_6_gram39_checked : box29512_6_gram39.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram37_right = true :=
  Tree.checkToFrom_close_eq box29512_6_gram39_run (by decide +kernel)

def box29512_6_gram37 : Tree 12 := .split 1 0xa284 0 8 (138179019285479) box29512_6_gram38 box29512_6_gram39
private theorem box29512_6_gram37_checked : box29512_6_gram37.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram36_left = true :=
  Tree.checkToFrom_split_eq box29512_6_gram37_run box29512_6_gram37_left_eq box29512_6_gram37_right_eq box29512_6_gram38_checked box29512_6_gram39_checked

private def box29512_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram36_right.bind (run row29512Orientation.signs 4 0x873181a483408140))).map Grid.toRows)
private def box29512_6_gram40_run0 : Option (Grid 12) := box29512_6_gram40_run0Rows.map Grid.ofRows
private theorem box29512_6_gram40_run0_eq : (box29512_6_gram36_right.bind (run row29512Orientation.signs 4 0x873181a483408140)) = box29512_6_gram40_run0 := by decide +kernel

private theorem box29512_6_gram40_run : box29512_6_gram36_right.bind (run row29512Orientation.signs 4 0x873181a483408140) = box29512_6_gram40_run0 :=
  box29512_6_gram40_run0_eq

private def box29512_6_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram40_run0 0 0 0 8 (138179019285479) false).map Grid.toRows)
private def box29512_6_gram40_left : Option (Grid 12) := box29512_6_gram40_leftRows.map Grid.ofRows
private theorem box29512_6_gram40_left_eq : splitChild? row29512Orientation.signs box29512_6_gram40_run0 0 0 0 8 (138179019285479) false = box29512_6_gram40_left := by decide +kernel

private def box29512_6_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram40_run0 0 0 0 8 (138179019285479) true).map Grid.toRows)
private def box29512_6_gram40_right : Option (Grid 12) := box29512_6_gram40_rightRows.map Grid.ofRows
private theorem box29512_6_gram40_right_eq : splitChild? row29512Orientation.signs box29512_6_gram40_run0 0 0 0 8 (138179019285479) true = box29512_6_gram40_right := by decide +kernel

private def box29512_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram40_left.bind (run row29512Orientation.signs 2 0x87408720))).map Grid.toRows)
private def box29512_6_gram41_run0 : Option (Grid 12) := box29512_6_gram41_run0Rows.map Grid.ofRows
private theorem box29512_6_gram41_run0_eq : (box29512_6_gram40_left.bind (run row29512Orientation.signs 2 0x87408720)) = box29512_6_gram41_run0 := by decide +kernel

private theorem box29512_6_gram41_run : box29512_6_gram40_left.bind (run row29512Orientation.signs 2 0x87408720) = box29512_6_gram41_run0 :=
  box29512_6_gram41_run0_eq

def box29512_6_gram41 : Tree 12 := .close 2 0x87408720
private theorem box29512_6_gram41_checked : box29512_6_gram41.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram40_left = true :=
  Tree.checkToFrom_close_eq box29512_6_gram41_run (by decide +kernel)

private def box29512_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram40_right.bind (run row29512Orientation.signs 23 0x80a4a084a064a6536472638084704270a34083406340872064874287a0876087a784768270828072874087318340))).map Grid.toRows)
private def box29512_6_gram42_run0 : Option (Grid 12) := box29512_6_gram42_run0Rows.map Grid.ofRows
private theorem box29512_6_gram42_run0_eq : (box29512_6_gram40_right.bind (run row29512Orientation.signs 23 0x80a4a084a064a6536472638084704270a34083406340872064874287a0876087a784768270828072874087318340)) = box29512_6_gram42_run0 := by decide +kernel

private theorem box29512_6_gram42_run : box29512_6_gram40_right.bind (run row29512Orientation.signs 23 0x80a4a084a064a6536472638084704270a34083406340872064874287a0876087a784768270828072874087318340) = box29512_6_gram42_run0 :=
  box29512_6_gram42_run0_eq

def box29512_6_gram42 : Tree 12 := .close 23 0x80a4a084a064a6536472638084704270a34083406340872064874287a0876087a784768270828072874087318340
private theorem box29512_6_gram42_checked : box29512_6_gram42.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram40_right = true :=
  Tree.checkToFrom_close_eq box29512_6_gram42_run (by decide +kernel)

def box29512_6_gram40 : Tree 12 := .split 4 0x873181a483408140 0 8 (138179019285479) box29512_6_gram41 box29512_6_gram42
private theorem box29512_6_gram40_checked : box29512_6_gram40.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram36_right = true :=
  Tree.checkToFrom_split_eq box29512_6_gram40_run box29512_6_gram40_left_eq box29512_6_gram40_right_eq box29512_6_gram41_checked box29512_6_gram42_checked

def box29512_6_gram36 : Tree 12 := .split 1 0x8130 4 8 (-89930292986378) box29512_6_gram37 box29512_6_gram40
private theorem box29512_6_gram36_checked : box29512_6_gram36.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram35_left = true :=
  Tree.checkToFrom_split_eq box29512_6_gram36_run box29512_6_gram36_left_eq box29512_6_gram36_right_eq box29512_6_gram37_checked box29512_6_gram40_checked

private theorem box29512_6_gram43_run : box29512_6_gram35_right.bind (run row29512Orientation.signs 0 0x0) = box29512_6_gram35_right :=
  run_from_zero row29512Orientation.signs 0 box29512_6_gram35_right

private def box29512_6_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram35_right 0 0 4 8 (-89930292986378) false).map Grid.toRows)
private def box29512_6_gram43_left : Option (Grid 12) := box29512_6_gram43_leftRows.map Grid.ofRows
private theorem box29512_6_gram43_left_eq : splitChild? row29512Orientation.signs box29512_6_gram35_right 0 0 4 8 (-89930292986378) false = box29512_6_gram43_left := by decide +kernel

private def box29512_6_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram35_right 0 0 4 8 (-89930292986378) true).map Grid.toRows)
private def box29512_6_gram43_right : Option (Grid 12) := box29512_6_gram43_rightRows.map Grid.ofRows
private theorem box29512_6_gram43_right_eq : splitChild? row29512Orientation.signs box29512_6_gram35_right 0 0 4 8 (-89930292986378) true = box29512_6_gram43_right := by decide +kernel

private def box29512_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram43_left.bind (run row29512Orientation.signs 1 0x8374))).map Grid.toRows)
private def box29512_6_gram44_run0 : Option (Grid 12) := box29512_6_gram44_run0Rows.map Grid.ofRows
private theorem box29512_6_gram44_run0_eq : (box29512_6_gram43_left.bind (run row29512Orientation.signs 1 0x8374)) = box29512_6_gram44_run0 := by decide +kernel

private theorem box29512_6_gram44_run : box29512_6_gram43_left.bind (run row29512Orientation.signs 1 0x8374) = box29512_6_gram44_run0 :=
  box29512_6_gram44_run0_eq

private def box29512_6_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram44_run0 0 0 0 8 (183642296086521) false).map Grid.toRows)
private def box29512_6_gram44_left : Option (Grid 12) := box29512_6_gram44_leftRows.map Grid.ofRows
private theorem box29512_6_gram44_left_eq : splitChild? row29512Orientation.signs box29512_6_gram44_run0 0 0 0 8 (183642296086521) false = box29512_6_gram44_left := by decide +kernel

private def box29512_6_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram44_run0 0 0 0 8 (183642296086521) true).map Grid.toRows)
private def box29512_6_gram44_right : Option (Grid 12) := box29512_6_gram44_rightRows.map Grid.ofRows
private theorem box29512_6_gram44_right_eq : splitChild? row29512Orientation.signs box29512_6_gram44_run0 0 0 0 8 (183642296086521) true = box29512_6_gram44_right := by decide +kernel

private def box29512_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram44_left.bind (run row29512Orientation.signs 1 0x8130))).map Grid.toRows)
private def box29512_6_gram45_run0 : Option (Grid 12) := box29512_6_gram45_run0Rows.map Grid.ofRows
private theorem box29512_6_gram45_run0_eq : (box29512_6_gram44_left.bind (run row29512Orientation.signs 1 0x8130)) = box29512_6_gram45_run0 := by decide +kernel

private theorem box29512_6_gram45_run : box29512_6_gram44_left.bind (run row29512Orientation.signs 1 0x8130) = box29512_6_gram45_run0 :=
  box29512_6_gram45_run0_eq

private def box29512_6_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram45_run0 0 0 4 8 (-101574657136445) false).map Grid.toRows)
private def box29512_6_gram45_left : Option (Grid 12) := box29512_6_gram45_leftRows.map Grid.ofRows
private theorem box29512_6_gram45_left_eq : splitChild? row29512Orientation.signs box29512_6_gram45_run0 0 0 4 8 (-101574657136445) false = box29512_6_gram45_left := by decide +kernel

private def box29512_6_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram45_run0 0 0 4 8 (-101574657136445) true).map Grid.toRows)
private def box29512_6_gram45_right : Option (Grid 12) := box29512_6_gram45_rightRows.map Grid.ofRows
private theorem box29512_6_gram45_right_eq : splitChild? row29512Orientation.signs box29512_6_gram45_run0 0 0 4 8 (-101574657136445) true = box29512_6_gram45_right := by decide +kernel

private def box29512_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram45_left.bind (run row29512Orientation.signs 21 0xa165a68464816487618761a576816481a651a140618761a581a4a084a187a087a7848740873183408140))).map Grid.toRows)
private def box29512_6_gram46_run0 : Option (Grid 12) := box29512_6_gram46_run0Rows.map Grid.ofRows
private theorem box29512_6_gram46_run0_eq : (box29512_6_gram45_left.bind (run row29512Orientation.signs 21 0xa165a68464816487618761a576816481a651a140618761a581a4a084a187a087a7848740873183408140)) = box29512_6_gram46_run0 := by decide +kernel

private theorem box29512_6_gram46_run : box29512_6_gram45_left.bind (run row29512Orientation.signs 21 0xa165a68464816487618761a576816481a651a140618761a581a4a084a187a087a7848740873183408140) = box29512_6_gram46_run0 :=
  box29512_6_gram46_run0_eq

def box29512_6_gram46 : Tree 12 := .close 21 0xa165a68464816487618761a576816481a651a140618761a581a4a084a187a087a7848740873183408140
private theorem box29512_6_gram46_checked : box29512_6_gram46.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram45_left = true :=
  Tree.checkToFrom_close_eq box29512_6_gram46_run (by decide +kernel)

private def box29512_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram45_right.bind (run row29512Orientation.signs 19 0xa165a6846481a1406487618761a581a4a130a084a082647276818740a685a284874242808140))).map Grid.toRows)
private def box29512_6_gram47_run0 : Option (Grid 12) := box29512_6_gram47_run0Rows.map Grid.ofRows
private theorem box29512_6_gram47_run0_eq : (box29512_6_gram45_right.bind (run row29512Orientation.signs 19 0xa165a6846481a1406487618761a581a4a130a084a082647276818740a685a284874242808140)) = box29512_6_gram47_run0 := by decide +kernel

private theorem box29512_6_gram47_run : box29512_6_gram45_right.bind (run row29512Orientation.signs 19 0xa165a6846481a1406487618761a581a4a130a084a082647276818740a685a284874242808140) = box29512_6_gram47_run0 :=
  box29512_6_gram47_run0_eq

def box29512_6_gram47 : Tree 12 := .close 19 0xa165a6846481a1406487618761a581a4a130a084a082647276818740a685a284874242808140
private theorem box29512_6_gram47_checked : box29512_6_gram47.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram45_right = true :=
  Tree.checkToFrom_close_eq box29512_6_gram47_run (by decide +kernel)

def box29512_6_gram45 : Tree 12 := .split 1 0x8130 4 8 (-101574657136445) box29512_6_gram46 box29512_6_gram47
private theorem box29512_6_gram45_checked : box29512_6_gram45.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram44_left = true :=
  Tree.checkToFrom_split_eq box29512_6_gram45_run box29512_6_gram45_left_eq box29512_6_gram45_right_eq box29512_6_gram46_checked box29512_6_gram47_checked

private def box29512_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram44_right.bind (run row29512Orientation.signs 1 0x8320))).map Grid.toRows)
private def box29512_6_gram48_run0 : Option (Grid 12) := box29512_6_gram48_run0Rows.map Grid.ofRows
private theorem box29512_6_gram48_run0_eq : (box29512_6_gram44_right.bind (run row29512Orientation.signs 1 0x8320)) = box29512_6_gram48_run0 := by decide +kernel

private theorem box29512_6_gram48_run : box29512_6_gram44_right.bind (run row29512Orientation.signs 1 0x8320) = box29512_6_gram48_run0 :=
  box29512_6_gram48_run0_eq

private def box29512_6_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram48_run0 0 0 4 8 (-101574657136445) false).map Grid.toRows)
private def box29512_6_gram48_left : Option (Grid 12) := box29512_6_gram48_leftRows.map Grid.ofRows
private theorem box29512_6_gram48_left_eq : splitChild? row29512Orientation.signs box29512_6_gram48_run0 0 0 4 8 (-101574657136445) false = box29512_6_gram48_left := by decide +kernel

private def box29512_6_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram48_run0 0 0 4 8 (-101574657136445) true).map Grid.toRows)
private def box29512_6_gram48_right : Option (Grid 12) := box29512_6_gram48_rightRows.map Grid.ofRows
private theorem box29512_6_gram48_right_eq : splitChild? row29512Orientation.signs box29512_6_gram48_run0 0 0 4 8 (-101574657136445) true = box29512_6_gram48_right := by decide +kernel

private theorem box29512_6_gram49_run : box29512_6_gram48_left.bind (run row29512Orientation.signs 0 0x0) = box29512_6_gram48_left :=
  run_from_zero row29512Orientation.signs 0 box29512_6_gram48_left

private def box29512_6_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram48_left 0 0 0 8 (195008115286782) false).map Grid.toRows)
private def box29512_6_gram49_left : Option (Grid 12) := box29512_6_gram49_leftRows.map Grid.ofRows
private theorem box29512_6_gram49_left_eq : splitChild? row29512Orientation.signs box29512_6_gram48_left 0 0 0 8 (195008115286782) false = box29512_6_gram49_left := by decide +kernel

private def box29512_6_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram48_left 0 0 0 8 (195008115286782) true).map Grid.toRows)
private def box29512_6_gram49_right : Option (Grid 12) := box29512_6_gram49_rightRows.map Grid.ofRows
private theorem box29512_6_gram49_right_eq : splitChild? row29512Orientation.signs box29512_6_gram48_left 0 0 0 8 (195008115286782) true = box29512_6_gram49_right := by decide +kernel

private def box29512_6_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram49_left.bind (run row29512Orientation.signs 31 0x70647082608276816481867187618741718661a5a165a68476816481a651a140618761a5a685a184a084a074647276818740a187a7848742428081408130))).map Grid.toRows)
private def box29512_6_gram50_run0 : Option (Grid 12) := box29512_6_gram50_run0Rows.map Grid.ofRows
private theorem box29512_6_gram50_run0_eq : (box29512_6_gram49_left.bind (run row29512Orientation.signs 31 0x70647082608276816481867187618741718661a5a165a68476816481a651a140618761a5a685a184a084a074647276818740a187a7848742428081408130)) = box29512_6_gram50_run0 := by decide +kernel

private theorem box29512_6_gram50_run : box29512_6_gram49_left.bind (run row29512Orientation.signs 31 0x70647082608276816481867187618741718661a5a165a68476816481a651a140618761a5a685a184a084a074647276818740a187a7848742428081408130) = box29512_6_gram50_run0 :=
  box29512_6_gram50_run0_eq

def box29512_6_gram50 : Tree 12 := .close 31 0x70647082608276816481867187618741718661a5a165a68476816481a651a140618761a5a685a184a084a074647276818740a187a7848742428081408130
private theorem box29512_6_gram50_checked : box29512_6_gram50.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram49_left = true :=
  Tree.checkToFrom_close_eq box29512_6_gram50_run (by decide +kernel)

private def box29512_6_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram49_right.bind (run row29512Orientation.signs 15 0x6432638161a5a685a184a13221306320a284874242803280834081408130))).map Grid.toRows)
private def box29512_6_gram51_run0 : Option (Grid 12) := box29512_6_gram51_run0Rows.map Grid.ofRows
private theorem box29512_6_gram51_run0_eq : (box29512_6_gram49_right.bind (run row29512Orientation.signs 15 0x6432638161a5a685a184a13221306320a284874242803280834081408130)) = box29512_6_gram51_run0 := by decide +kernel

private theorem box29512_6_gram51_run : box29512_6_gram49_right.bind (run row29512Orientation.signs 15 0x6432638161a5a685a184a13221306320a284874242803280834081408130) = box29512_6_gram51_run0 :=
  box29512_6_gram51_run0_eq

private def box29512_6_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram51_run0 0 0 4 8 (-107396839211478) false).map Grid.toRows)
private def box29512_6_gram51_left : Option (Grid 12) := box29512_6_gram51_leftRows.map Grid.ofRows
private theorem box29512_6_gram51_left_eq : splitChild? row29512Orientation.signs box29512_6_gram51_run0 0 0 4 8 (-107396839211478) false = box29512_6_gram51_left := by decide +kernel

private def box29512_6_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram51_run0 0 0 4 8 (-107396839211478) true).map Grid.toRows)
private def box29512_6_gram51_right : Option (Grid 12) := box29512_6_gram51_rightRows.map Grid.ofRows
private theorem box29512_6_gram51_right_eq : splitChild? row29512Orientation.signs box29512_6_gram51_run0 0 0 4 8 (-107396839211478) true = box29512_6_gram51_right := by decide +kernel

private def box29512_6_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram51_left.bind (run row29512Orientation.signs 14 0xa165a684618486746481876161a5a684647276816481428087408140))).map Grid.toRows)
private def box29512_6_gram52_run0 : Option (Grid 12) := box29512_6_gram52_run0Rows.map Grid.ofRows
private theorem box29512_6_gram52_run0_eq : (box29512_6_gram51_left.bind (run row29512Orientation.signs 14 0xa165a684618486746481876161a5a684647276816481428087408140)) = box29512_6_gram52_run0 := by decide +kernel

private theorem box29512_6_gram52_run : box29512_6_gram51_left.bind (run row29512Orientation.signs 14 0xa165a684618486746481876161a5a684647276816481428087408140) = box29512_6_gram52_run0 :=
  box29512_6_gram52_run0_eq

def box29512_6_gram52 : Tree 12 := .close 14 0xa165a684618486746481876161a5a684647276816481428087408140
private theorem box29512_6_gram52_checked : box29512_6_gram52.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram51_left = true :=
  Tree.checkToFrom_close_eq box29512_6_gram52_run (by decide +kernel)

private def box29512_6_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram51_right.bind (run row29512Orientation.signs 13 0x867464818671876161a5a684a184647276816481428087408140))).map Grid.toRows)
private def box29512_6_gram53_run0 : Option (Grid 12) := box29512_6_gram53_run0Rows.map Grid.ofRows
private theorem box29512_6_gram53_run0_eq : (box29512_6_gram51_right.bind (run row29512Orientation.signs 13 0x867464818671876161a5a684a184647276816481428087408140)) = box29512_6_gram53_run0 := by decide +kernel

private theorem box29512_6_gram53_run : box29512_6_gram51_right.bind (run row29512Orientation.signs 13 0x867464818671876161a5a684a184647276816481428087408140) = box29512_6_gram53_run0 :=
  box29512_6_gram53_run0_eq

def box29512_6_gram53 : Tree 12 := .close 13 0x867464818671876161a5a684a184647276816481428087408140
private theorem box29512_6_gram53_checked : box29512_6_gram53.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram51_right = true :=
  Tree.checkToFrom_close_eq box29512_6_gram53_run (by decide +kernel)

def box29512_6_gram51 : Tree 12 := .split 15 0x6432638161a5a685a184a13221306320a284874242803280834081408130 4 8 (-107396839211478) box29512_6_gram52 box29512_6_gram53
private theorem box29512_6_gram51_checked : box29512_6_gram51.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram49_right = true :=
  Tree.checkToFrom_split_eq box29512_6_gram51_run box29512_6_gram51_left_eq box29512_6_gram51_right_eq box29512_6_gram52_checked box29512_6_gram53_checked

def box29512_6_gram49 : Tree 12 := .split 0 0x0 0 8 (195008115286782) box29512_6_gram50 box29512_6_gram51
private theorem box29512_6_gram49_checked : box29512_6_gram49.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram48_left = true :=
  Tree.checkToFrom_split_eq box29512_6_gram49_run box29512_6_gram49_left_eq box29512_6_gram49_right_eq box29512_6_gram50_checked box29512_6_gram51_checked

private theorem box29512_6_gram54_run : box29512_6_gram48_right.bind (run row29512Orientation.signs 0 0x0) = box29512_6_gram48_right :=
  run_from_zero row29512Orientation.signs 0 box29512_6_gram48_right

private def box29512_6_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram48_right 0 0 0 8 (195008115286782) false).map Grid.toRows)
private def box29512_6_gram54_left : Option (Grid 12) := box29512_6_gram54_leftRows.map Grid.ofRows
private theorem box29512_6_gram54_left_eq : splitChild? row29512Orientation.signs box29512_6_gram48_right 0 0 0 8 (195008115286782) false = box29512_6_gram54_left := by decide +kernel

private def box29512_6_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram48_right 0 0 0 8 (195008115286782) true).map Grid.toRows)
private def box29512_6_gram54_right : Option (Grid 12) := box29512_6_gram54_rightRows.map Grid.ofRows
private theorem box29512_6_gram54_right_eq : splitChild? row29512Orientation.signs box29512_6_gram48_right 0 0 0 8 (195008115286782) true = box29512_6_gram54_right := by decide +kernel

private def box29512_6_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram54_left.bind (run row29512Orientation.signs 32 0x706470826082647264818671876176b996b797b661a5608496817681a651a140618761a5a184a084a653a082647297817681638187406320a1876187a685a784a28487424280834081408130))).map Grid.toRows)
private def box29512_6_gram55_run0 : Option (Grid 12) := box29512_6_gram55_run0Rows.map Grid.ofRows
private theorem box29512_6_gram55_run0_eq : (box29512_6_gram54_left.bind (run row29512Orientation.signs 32 0x706470826082647264818671876176b996b797b661a5608496817681a651a140618761a5a184a084a653a082647297817681638187406320a1876187a685a784a28487424280834081408130)) = box29512_6_gram55_run0 := by decide +kernel

private def box29512_6_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram55_run0.bind (run row29512Orientation.signs 6 0x706470826082647264818671))).map Grid.toRows)
private def box29512_6_gram55_run32 : Option (Grid 12) := box29512_6_gram55_run32Rows.map Grid.ofRows
private theorem box29512_6_gram55_run32_eq : (box29512_6_gram55_run0.bind (run row29512Orientation.signs 6 0x706470826082647264818671)) = box29512_6_gram55_run32 := by decide +kernel

private theorem box29512_6_gram55_run : box29512_6_gram54_left.bind (run row29512Orientation.signs 38 0x706470826082647264818671876176b996b797b661a5608496817681a651a140618761a5a184a084a653a082647297817681638187406320a1876187a685a784a28487424280834081408130) = box29512_6_gram55_run32 :=
  run_from_eq row29512Orientation.signs 32 6 0x706470826082647264818671876176b996b797b661a5608496817681a651a140618761a5a184a084a653a082647297817681638187406320a1876187a685a784a28487424280834081408130 box29512_6_gram55_run0_eq (box29512_6_gram55_run32_eq)

def box29512_6_gram55 : Tree 12 := .close 38 0x706470826082647264818671876176b996b797b661a5608496817681a651a140618761a5a184a084a653a082647297817681638187406320a1876187a685a784a28487424280834081408130
private theorem box29512_6_gram55_checked : box29512_6_gram55.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram54_left = true :=
  Tree.checkToFrom_close_eq box29512_6_gram55_run (by decide +kernel)

private def box29512_6_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram54_right.bind (run row29512Orientation.signs 32 0xa165a6846184647276b996b797b676b996b797b69681768196b797b661a5968176816481a6516451a140618761a5a685a184a084a174a07497818740a7848742428081408130))).map Grid.toRows)
private def box29512_6_gram56_run0 : Option (Grid 12) := box29512_6_gram56_run0Rows.map Grid.ofRows
private theorem box29512_6_gram56_run0_eq : (box29512_6_gram54_right.bind (run row29512Orientation.signs 32 0xa165a6846184647276b996b797b676b996b797b69681768196b797b661a5968176816481a6516451a140618761a5a685a184a084a174a07497818740a7848742428081408130)) = box29512_6_gram56_run0 := by decide +kernel

private def box29512_6_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram56_run0.bind (run row29512Orientation.signs 3 0xa165a6846184))).map Grid.toRows)
private def box29512_6_gram56_run32 : Option (Grid 12) := box29512_6_gram56_run32Rows.map Grid.ofRows
private theorem box29512_6_gram56_run32_eq : (box29512_6_gram56_run0.bind (run row29512Orientation.signs 3 0xa165a6846184)) = box29512_6_gram56_run32 := by decide +kernel

private theorem box29512_6_gram56_run : box29512_6_gram54_right.bind (run row29512Orientation.signs 35 0xa165a6846184647276b996b797b676b996b797b69681768196b797b661a5968176816481a6516451a140618761a5a685a184a084a174a07497818740a7848742428081408130) = box29512_6_gram56_run32 :=
  run_from_eq row29512Orientation.signs 32 3 0xa165a6846184647276b996b797b676b996b797b69681768196b797b661a5968176816481a6516451a140618761a5a685a184a084a174a07497818740a7848742428081408130 box29512_6_gram56_run0_eq (box29512_6_gram56_run32_eq)

def box29512_6_gram56 : Tree 12 := .close 35 0xa165a6846184647276b996b797b676b996b797b69681768196b797b661a5968176816481a6516451a140618761a5a685a184a084a174a07497818740a7848742428081408130
private theorem box29512_6_gram56_checked : box29512_6_gram56.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram54_right = true :=
  Tree.checkToFrom_close_eq box29512_6_gram56_run (by decide +kernel)

def box29512_6_gram54 : Tree 12 := .split 0 0x0 0 8 (195008115286782) box29512_6_gram55 box29512_6_gram56
private theorem box29512_6_gram54_checked : box29512_6_gram54.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram48_right = true :=
  Tree.checkToFrom_split_eq box29512_6_gram54_run box29512_6_gram54_left_eq box29512_6_gram54_right_eq box29512_6_gram55_checked box29512_6_gram56_checked

def box29512_6_gram48 : Tree 12 := .split 1 0x8320 4 8 (-101574657136445) box29512_6_gram49 box29512_6_gram54
private theorem box29512_6_gram48_checked : box29512_6_gram48.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram44_right = true :=
  Tree.checkToFrom_split_eq box29512_6_gram48_run box29512_6_gram48_left_eq box29512_6_gram48_right_eq box29512_6_gram49_checked box29512_6_gram54_checked

def box29512_6_gram44 : Tree 12 := .split 1 0x8374 0 8 (183642296086521) box29512_6_gram45 box29512_6_gram48
private theorem box29512_6_gram44_checked : box29512_6_gram44.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram43_left = true :=
  Tree.checkToFrom_split_eq box29512_6_gram44_run box29512_6_gram44_left_eq box29512_6_gram44_right_eq box29512_6_gram45_checked box29512_6_gram48_checked

private theorem box29512_6_gram57_run : box29512_6_gram43_right.bind (run row29512Orientation.signs 0 0x0) = box29512_6_gram43_right :=
  run_from_zero row29512Orientation.signs 0 box29512_6_gram43_right

private def box29512_6_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram43_right 0 0 0 8 (183642296086521) false).map Grid.toRows)
private def box29512_6_gram57_left : Option (Grid 12) := box29512_6_gram57_leftRows.map Grid.ofRows
private theorem box29512_6_gram57_left_eq : splitChild? row29512Orientation.signs box29512_6_gram43_right 0 0 0 8 (183642296086521) false = box29512_6_gram57_left := by decide +kernel

private def box29512_6_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram43_right 0 0 0 8 (183642296086521) true).map Grid.toRows)
private def box29512_6_gram57_right : Option (Grid 12) := box29512_6_gram57_rightRows.map Grid.ofRows
private theorem box29512_6_gram57_right_eq : splitChild? row29512Orientation.signs box29512_6_gram43_right 0 0 0 8 (183642296086521) true = box29512_6_gram57_right := by decide +kernel

private def box29512_6_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram57_left.bind (run row29512Orientation.signs 32 0x876176b996b7618797b661a581a4978196817681a14096b781a7718661a5a165a184a084a65397816381a6516380a740a1876187a0876087a7847184708476828740632087313280834081408130))).map Grid.toRows)
private def box29512_6_gram58_run0 : Option (Grid 12) := box29512_6_gram58_run0Rows.map Grid.ofRows
private theorem box29512_6_gram58_run0_eq : (box29512_6_gram57_left.bind (run row29512Orientation.signs 32 0x876176b996b7618797b661a581a4978196817681a14096b781a7718661a5a165a184a084a65397816381a6516380a740a1876187a0876087a7847184708476828740632087313280834081408130)) = box29512_6_gram58_run0 := by decide +kernel

private def box29512_6_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram58_run0.bind (run row29512Orientation.signs 7 0x876176b996b7618797b661a581a4))).map Grid.toRows)
private def box29512_6_gram58_run32 : Option (Grid 12) := box29512_6_gram58_run32Rows.map Grid.ofRows
private theorem box29512_6_gram58_run32_eq : (box29512_6_gram58_run0.bind (run row29512Orientation.signs 7 0x876176b996b7618797b661a581a4)) = box29512_6_gram58_run32 := by decide +kernel

private theorem box29512_6_gram58_run : box29512_6_gram57_left.bind (run row29512Orientation.signs 39 0x876176b996b7618797b661a581a4978196817681a14096b781a7718661a5a165a184a084a65397816381a6516380a740a1876187a0876087a7847184708476828740632087313280834081408130) = box29512_6_gram58_run32 :=
  run_from_eq row29512Orientation.signs 32 7 0x876176b996b7618797b661a581a4978196817681a14096b781a7718661a5a165a184a084a65397816381a6516380a740a1876187a0876087a7847184708476828740632087313280834081408130 box29512_6_gram58_run0_eq (box29512_6_gram58_run32_eq)

def box29512_6_gram58 : Tree 12 := .close 39 0x876176b996b7618797b661a581a4978196817681a14096b781a7718661a5a165a184a084a65397816381a6516380a740a1876187a0876087a7847184708476828740632087313280834081408130
private theorem box29512_6_gram58_checked : box29512_6_gram58.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram57_left = true :=
  Tree.checkToFrom_close_eq box29512_6_gram58_run (by decide +kernel)

private def box29512_6_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram57_right.bind (run row29512Orientation.signs 2 0x81308320))).map Grid.toRows)
private def box29512_6_gram59_run0 : Option (Grid 12) := box29512_6_gram59_run0Rows.map Grid.ofRows
private theorem box29512_6_gram59_run0_eq : (box29512_6_gram57_right.bind (run row29512Orientation.signs 2 0x81308320)) = box29512_6_gram59_run0 := by decide +kernel

private theorem box29512_6_gram59_run : box29512_6_gram57_right.bind (run row29512Orientation.signs 2 0x81308320) = box29512_6_gram59_run0 :=
  box29512_6_gram59_run0_eq

private def box29512_6_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram59_run0 0 0 4 8 (-78285928836312) false).map Grid.toRows)
private def box29512_6_gram59_left : Option (Grid 12) := box29512_6_gram59_leftRows.map Grid.ofRows
private theorem box29512_6_gram59_left_eq : splitChild? row29512Orientation.signs box29512_6_gram59_run0 0 0 4 8 (-78285928836312) false = box29512_6_gram59_left := by decide +kernel

private def box29512_6_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram59_run0 0 0 4 8 (-78285928836312) true).map Grid.toRows)
private def box29512_6_gram59_right : Option (Grid 12) := box29512_6_gram59_rightRows.map Grid.ofRows
private theorem box29512_6_gram59_right_eq : splitChild? row29512Orientation.signs box29512_6_gram59_run0 0 0 4 8 (-78285928836312) true = box29512_6_gram59_right := by decide +kernel

private def box29512_6_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram59_left.bind (run row29512Orientation.signs 3 0x873183408140))).map Grid.toRows)
private def box29512_6_gram60_run0 : Option (Grid 12) := box29512_6_gram60_run0Rows.map Grid.ofRows
private theorem box29512_6_gram60_run0_eq : (box29512_6_gram59_left.bind (run row29512Orientation.signs 3 0x873183408140)) = box29512_6_gram60_run0 := by decide +kernel

private theorem box29512_6_gram60_run : box29512_6_gram59_left.bind (run row29512Orientation.signs 3 0x873183408140) = box29512_6_gram60_run0 :=
  box29512_6_gram60_run0_eq

private def box29512_6_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram60_run0 0 0 0 8 (195008115286782) false).map Grid.toRows)
private def box29512_6_gram60_left : Option (Grid 12) := box29512_6_gram60_leftRows.map Grid.ofRows
private theorem box29512_6_gram60_left_eq : splitChild? row29512Orientation.signs box29512_6_gram60_run0 0 0 0 8 (195008115286782) false = box29512_6_gram60_left := by decide +kernel

private def box29512_6_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram60_run0 0 0 0 8 (195008115286782) true).map Grid.toRows)
private def box29512_6_gram60_right : Option (Grid 12) := box29512_6_gram60_rightRows.map Grid.ofRows
private theorem box29512_6_gram60_right_eq : splitChild? row29512Orientation.signs box29512_6_gram60_run0 0 0 0 8 (195008115286782) true = box29512_6_gram60_right := by decide +kernel

private def box29512_6_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram60_left.bind (run row29512Orientation.signs 26 0x619896b797b661a581a496817681a65196b761a5a165a184a6539781768163816320a1876187a685a78471847681874083408140))).map Grid.toRows)
private def box29512_6_gram61_run0 : Option (Grid 12) := box29512_6_gram61_run0Rows.map Grid.ofRows
private theorem box29512_6_gram61_run0_eq : (box29512_6_gram60_left.bind (run row29512Orientation.signs 26 0x619896b797b661a581a496817681a65196b761a5a165a184a6539781768163816320a1876187a685a78471847681874083408140)) = box29512_6_gram61_run0 := by decide +kernel

private theorem box29512_6_gram61_run : box29512_6_gram60_left.bind (run row29512Orientation.signs 26 0x619896b797b661a581a496817681a65196b761a5a165a184a6539781768163816320a1876187a685a78471847681874083408140) = box29512_6_gram61_run0 :=
  box29512_6_gram61_run0_eq

def box29512_6_gram61 : Tree 12 := .close 26 0x619896b797b661a581a496817681a65196b761a5a165a184a6539781768163816320a1876187a685a78471847681874083408140
private theorem box29512_6_gram61_checked : box29512_6_gram61.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram60_left = true :=
  Tree.checkToFrom_close_eq box29512_6_gram61_run (by decide +kernel)

private def box29512_6_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram60_right.bind (run row29512Orientation.signs 20 0x76b996b797b676849781968164816487618761a5a685a184a17476818740a7846472874242808140))).map Grid.toRows)
private def box29512_6_gram62_run0 : Option (Grid 12) := box29512_6_gram62_run0Rows.map Grid.ofRows
private theorem box29512_6_gram62_run0_eq : (box29512_6_gram60_right.bind (run row29512Orientation.signs 20 0x76b996b797b676849781968164816487618761a5a685a184a17476818740a7846472874242808140)) = box29512_6_gram62_run0 := by decide +kernel

private theorem box29512_6_gram62_run : box29512_6_gram60_right.bind (run row29512Orientation.signs 20 0x76b996b797b676849781968164816487618761a5a685a184a17476818740a7846472874242808140) = box29512_6_gram62_run0 :=
  box29512_6_gram62_run0_eq

def box29512_6_gram62 : Tree 12 := .close 20 0x76b996b797b676849781968164816487618761a5a685a184a17476818740a7846472874242808140
private theorem box29512_6_gram62_checked : box29512_6_gram62.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram60_right = true :=
  Tree.checkToFrom_close_eq box29512_6_gram62_run (by decide +kernel)

def box29512_6_gram60 : Tree 12 := .split 3 0x873183408140 0 8 (195008115286782) box29512_6_gram61 box29512_6_gram62
private theorem box29512_6_gram60_checked : box29512_6_gram60.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram59_left = true :=
  Tree.checkToFrom_split_eq box29512_6_gram60_run box29512_6_gram60_left_eq box29512_6_gram60_right_eq box29512_6_gram61_checked box29512_6_gram62_checked

private def box29512_6_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram59_right.bind (run row29512Orientation.signs 21 0x76b996b797b67684968164816487618761a5a184a187a685a78464729781768187408731428083408140))).map Grid.toRows)
private def box29512_6_gram63_run0 : Option (Grid 12) := box29512_6_gram63_run0Rows.map Grid.ofRows
private theorem box29512_6_gram63_run0_eq : (box29512_6_gram59_right.bind (run row29512Orientation.signs 21 0x76b996b797b67684968164816487618761a5a184a187a685a78464729781768187408731428083408140)) = box29512_6_gram63_run0 := by decide +kernel

private theorem box29512_6_gram63_run : box29512_6_gram59_right.bind (run row29512Orientation.signs 21 0x76b996b797b67684968164816487618761a5a184a187a685a78464729781768187408731428083408140) = box29512_6_gram63_run0 :=
  box29512_6_gram63_run0_eq

def box29512_6_gram63 : Tree 12 := .close 21 0x76b996b797b67684968164816487618761a5a184a187a685a78464729781768187408731428083408140
private theorem box29512_6_gram63_checked : box29512_6_gram63.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram59_right = true :=
  Tree.checkToFrom_close_eq box29512_6_gram63_run (by decide +kernel)

def box29512_6_gram59 : Tree 12 := .split 2 0x81308320 4 8 (-78285928836312) box29512_6_gram60 box29512_6_gram63
private theorem box29512_6_gram59_checked : box29512_6_gram59.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram57_right = true :=
  Tree.checkToFrom_split_eq box29512_6_gram59_run box29512_6_gram59_left_eq box29512_6_gram59_right_eq box29512_6_gram60_checked box29512_6_gram63_checked

def box29512_6_gram57 : Tree 12 := .split 0 0x0 0 8 (183642296086521) box29512_6_gram58 box29512_6_gram59
private theorem box29512_6_gram57_checked : box29512_6_gram57.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram43_right = true :=
  Tree.checkToFrom_split_eq box29512_6_gram57_run box29512_6_gram57_left_eq box29512_6_gram57_right_eq box29512_6_gram58_checked box29512_6_gram59_checked

def box29512_6_gram43 : Tree 12 := .split 0 0x0 4 8 (-89930292986378) box29512_6_gram44 box29512_6_gram57
private theorem box29512_6_gram43_checked : box29512_6_gram43.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram35_right = true :=
  Tree.checkToFrom_split_eq box29512_6_gram43_run box29512_6_gram43_left_eq box29512_6_gram43_right_eq box29512_6_gram44_checked box29512_6_gram57_checked

def box29512_6_gram35 : Tree 12 := .split 1 0x8374 0 8 (160910657686000) box29512_6_gram36 box29512_6_gram43
private theorem box29512_6_gram35_checked : box29512_6_gram35.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram34_left = true :=
  Tree.checkToFrom_split_eq box29512_6_gram35_run box29512_6_gram35_left_eq box29512_6_gram35_right_eq box29512_6_gram36_checked box29512_6_gram43_checked

private theorem box29512_6_gram64_run : box29512_6_gram34_right.bind (run row29512Orientation.signs 0 0x0) = box29512_6_gram34_right :=
  run_from_zero row29512Orientation.signs 0 box29512_6_gram34_right

private def box29512_6_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram34_right 0 0 0 8 (160910657686000) false).map Grid.toRows)
private def box29512_6_gram64_left : Option (Grid 12) := box29512_6_gram64_leftRows.map Grid.ofRows
private theorem box29512_6_gram64_left_eq : splitChild? row29512Orientation.signs box29512_6_gram34_right 0 0 0 8 (160910657686000) false = box29512_6_gram64_left := by decide +kernel

private def box29512_6_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram34_right 0 0 0 8 (160910657686000) true).map Grid.toRows)
private def box29512_6_gram64_right : Option (Grid 12) := box29512_6_gram64_rightRows.map Grid.ofRows
private theorem box29512_6_gram64_right_eq : splitChild? row29512Orientation.signs box29512_6_gram34_right 0 0 0 8 (160910657686000) true = box29512_6_gram64_right := by decide +kernel

private def box29512_6_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram64_left.bind (run row29512Orientation.signs 3 0x847242808740))).map Grid.toRows)
private def box29512_6_gram65_run0 : Option (Grid 12) := box29512_6_gram65_run0Rows.map Grid.ofRows
private theorem box29512_6_gram65_run0_eq : (box29512_6_gram64_left.bind (run row29512Orientation.signs 3 0x847242808740)) = box29512_6_gram65_run0 := by decide +kernel

private theorem box29512_6_gram65_run : box29512_6_gram64_left.bind (run row29512Orientation.signs 3 0x847242808740) = box29512_6_gram65_run0 :=
  box29512_6_gram65_run0_eq

def box29512_6_gram65 : Tree 12 := .close 3 0x847242808740
private theorem box29512_6_gram65_checked : box29512_6_gram65.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram64_left = true :=
  Tree.checkToFrom_close_eq box29512_6_gram65_run (by decide +kernel)

private theorem box29512_6_gram66_run : box29512_6_gram64_right.bind (run row29512Orientation.signs 0 0x0) = box29512_6_gram64_right :=
  run_from_zero row29512Orientation.signs 0 box29512_6_gram64_right

private def box29512_6_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram64_right 0 0 4 8 (-43352836386112) false).map Grid.toRows)
private def box29512_6_gram66_left : Option (Grid 12) := box29512_6_gram66_leftRows.map Grid.ofRows
private theorem box29512_6_gram66_left_eq : splitChild? row29512Orientation.signs box29512_6_gram64_right 0 0 4 8 (-43352836386112) false = box29512_6_gram66_left := by decide +kernel

private def box29512_6_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram64_right 0 0 4 8 (-43352836386112) true).map Grid.toRows)
private def box29512_6_gram66_right : Option (Grid 12) := box29512_6_gram66_rightRows.map Grid.ofRows
private theorem box29512_6_gram66_right_eq : splitChild? row29512Orientation.signs box29512_6_gram64_right 0 0 4 8 (-43352836386112) true = box29512_6_gram66_right := by decide +kernel

private theorem box29512_6_gram67_run : box29512_6_gram66_left.bind (run row29512Orientation.signs 0 0x0) = box29512_6_gram66_left :=
  run_from_zero row29512Orientation.signs 0 box29512_6_gram66_left

private def box29512_6_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram66_left 0 0 0 8 (183642296086521) false).map Grid.toRows)
private def box29512_6_gram67_left : Option (Grid 12) := box29512_6_gram67_leftRows.map Grid.ofRows
private theorem box29512_6_gram67_left_eq : splitChild? row29512Orientation.signs box29512_6_gram66_left 0 0 0 8 (183642296086521) false = box29512_6_gram67_left := by decide +kernel

private def box29512_6_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram66_left 0 0 0 8 (183642296086521) true).map Grid.toRows)
private def box29512_6_gram67_right : Option (Grid 12) := box29512_6_gram67_rightRows.map Grid.ofRows
private theorem box29512_6_gram67_right_eq : splitChild? row29512Orientation.signs box29512_6_gram66_left 0 0 0 8 (183642296086521) true = box29512_6_gram67_right := by decide +kernel

private def box29512_6_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram67_left.bind (run row29512Orientation.signs 25 0xa187817661a5a165a784a184a65363808470634064876387a18761876087a784718470848374768287408742428081408130))).map Grid.toRows)
private def box29512_6_gram68_run0 : Option (Grid 12) := box29512_6_gram68_run0Rows.map Grid.ofRows
private theorem box29512_6_gram68_run0_eq : (box29512_6_gram67_left.bind (run row29512Orientation.signs 25 0xa187817661a5a165a784a184a65363808470634064876387a18761876087a784718470848374768287408742428081408130)) = box29512_6_gram68_run0 := by decide +kernel

private theorem box29512_6_gram68_run : box29512_6_gram67_left.bind (run row29512Orientation.signs 25 0xa187817661a5a165a784a184a65363808470634064876387a18761876087a784718470848374768287408742428081408130) = box29512_6_gram68_run0 :=
  box29512_6_gram68_run0_eq

def box29512_6_gram68 : Tree 12 := .close 25 0xa187817661a5a165a784a184a65363808470634064876387a18761876087a784718470848374768287408742428081408130
private theorem box29512_6_gram68_checked : box29512_6_gram68.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram67_left = true :=
  Tree.checkToFrom_close_eq box29512_6_gram68_run (by decide +kernel)

private def box29512_6_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram67_right.bind (run row29512Orientation.signs 4 0x8742428081308320))).map Grid.toRows)
private def box29512_6_gram69_run0 : Option (Grid 12) := box29512_6_gram69_run0Rows.map Grid.ofRows
private theorem box29512_6_gram69_run0_eq : (box29512_6_gram67_right.bind (run row29512Orientation.signs 4 0x8742428081308320)) = box29512_6_gram69_run0 := by decide +kernel

private theorem box29512_6_gram69_run : box29512_6_gram67_right.bind (run row29512Orientation.signs 4 0x8742428081308320) = box29512_6_gram69_run0 :=
  box29512_6_gram69_run0_eq

private def box29512_6_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram69_run0 0 0 4 8 (-54997200536179) false).map Grid.toRows)
private def box29512_6_gram69_left : Option (Grid 12) := box29512_6_gram69_leftRows.map Grid.ofRows
private theorem box29512_6_gram69_left_eq : splitChild? row29512Orientation.signs box29512_6_gram69_run0 0 0 4 8 (-54997200536179) false = box29512_6_gram69_left := by decide +kernel

private def box29512_6_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram69_run0 0 0 4 8 (-54997200536179) true).map Grid.toRows)
private def box29512_6_gram69_right : Option (Grid 12) := box29512_6_gram69_rightRows.map Grid.ofRows
private theorem box29512_6_gram69_right_eq : splitChild? row29512Orientation.signs box29512_6_gram69_run0 0 0 4 8 (-54997200536179) true = box29512_6_gram69_right := by decide +kernel

private def box29512_6_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram69_left.bind (run row29512Orientation.signs 18 0x918797b681a49681768196b761a5a165a18497817681a1876187a685a784718487408140))).map Grid.toRows)
private def box29512_6_gram70_run0 : Option (Grid 12) := box29512_6_gram70_run0Rows.map Grid.ofRows
private theorem box29512_6_gram70_run0_eq : (box29512_6_gram69_left.bind (run row29512Orientation.signs 18 0x918797b681a49681768196b761a5a165a18497817681a1876187a685a784718487408140)) = box29512_6_gram70_run0 := by decide +kernel

private theorem box29512_6_gram70_run : box29512_6_gram69_left.bind (run row29512Orientation.signs 18 0x918797b681a49681768196b761a5a165a18497817681a1876187a685a784718487408140) = box29512_6_gram70_run0 :=
  box29512_6_gram70_run0_eq

def box29512_6_gram70 : Tree 12 := .close 18 0x918797b681a49681768196b761a5a165a18497817681a1876187a685a784718487408140
private theorem box29512_6_gram70_checked : box29512_6_gram70.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram69_left = true :=
  Tree.checkToFrom_close_eq box29512_6_gram70_run (by decide +kernel)

private def box29512_6_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram69_right.bind (run row29512Orientation.signs 15 0x97b69681768196b761a5a165a184a1876187a78471847682978187408140))).map Grid.toRows)
private def box29512_6_gram71_run0 : Option (Grid 12) := box29512_6_gram71_run0Rows.map Grid.ofRows
private theorem box29512_6_gram71_run0_eq : (box29512_6_gram69_right.bind (run row29512Orientation.signs 15 0x97b69681768196b761a5a165a184a1876187a78471847682978187408140)) = box29512_6_gram71_run0 := by decide +kernel

private theorem box29512_6_gram71_run : box29512_6_gram69_right.bind (run row29512Orientation.signs 15 0x97b69681768196b761a5a165a184a1876187a78471847682978187408140) = box29512_6_gram71_run0 :=
  box29512_6_gram71_run0_eq

def box29512_6_gram71 : Tree 12 := .close 15 0x97b69681768196b761a5a165a184a1876187a78471847682978187408140
private theorem box29512_6_gram71_checked : box29512_6_gram71.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram69_right = true :=
  Tree.checkToFrom_close_eq box29512_6_gram71_run (by decide +kernel)

def box29512_6_gram69 : Tree 12 := .split 4 0x8742428081308320 4 8 (-54997200536179) box29512_6_gram70 box29512_6_gram71
private theorem box29512_6_gram69_checked : box29512_6_gram69.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram67_right = true :=
  Tree.checkToFrom_split_eq box29512_6_gram69_run box29512_6_gram69_left_eq box29512_6_gram69_right_eq box29512_6_gram70_checked box29512_6_gram71_checked

def box29512_6_gram67 : Tree 12 := .split 0 0x0 0 8 (183642296086521) box29512_6_gram68 box29512_6_gram69
private theorem box29512_6_gram67_checked : box29512_6_gram67.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram66_left = true :=
  Tree.checkToFrom_split_eq box29512_6_gram67_run box29512_6_gram67_left_eq box29512_6_gram67_right_eq box29512_6_gram68_checked box29512_6_gram69_checked

private def box29512_6_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram66_right.bind (run row29512Orientation.signs 29 0x918797b696849473648297814270817073408140714096b7648742877084807476829781874087a4a740a08281408130a284a084837487424280))).map Grid.toRows)
private def box29512_6_gram72_run0 : Option (Grid 12) := box29512_6_gram72_run0Rows.map Grid.ofRows
private theorem box29512_6_gram72_run0_eq : (box29512_6_gram66_right.bind (run row29512Orientation.signs 29 0x918797b696849473648297814270817073408140714096b7648742877084807476829781874087a4a740a08281408130a284a084837487424280)) = box29512_6_gram72_run0 := by decide +kernel

private theorem box29512_6_gram72_run : box29512_6_gram66_right.bind (run row29512Orientation.signs 29 0x918797b696849473648297814270817073408140714096b7648742877084807476829781874087a4a740a08281408130a284a084837487424280) = box29512_6_gram72_run0 :=
  box29512_6_gram72_run0_eq

def box29512_6_gram72 : Tree 12 := .close 29 0x918797b696849473648297814270817073408140714096b7648742877084807476829781874087a4a740a08281408130a284a084837487424280
private theorem box29512_6_gram72_checked : box29512_6_gram72.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram66_right = true :=
  Tree.checkToFrom_close_eq box29512_6_gram72_run (by decide +kernel)

def box29512_6_gram66 : Tree 12 := .split 0 0x0 4 8 (-43352836386112) box29512_6_gram67 box29512_6_gram72
private theorem box29512_6_gram66_checked : box29512_6_gram66.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram64_right = true :=
  Tree.checkToFrom_split_eq box29512_6_gram66_run box29512_6_gram66_left_eq box29512_6_gram66_right_eq box29512_6_gram67_checked box29512_6_gram72_checked

def box29512_6_gram64 : Tree 12 := .split 0 0x0 0 8 (160910657686000) box29512_6_gram65 box29512_6_gram66
private theorem box29512_6_gram64_checked : box29512_6_gram64.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram34_right = true :=
  Tree.checkToFrom_split_eq box29512_6_gram64_run box29512_6_gram64_left_eq box29512_6_gram64_right_eq box29512_6_gram65_checked box29512_6_gram66_checked

def box29512_6_gram34 : Tree 12 := .split 0 0x0 4 8 (-66641564686245) box29512_6_gram35 box29512_6_gram64
private theorem box29512_6_gram34_checked : box29512_6_gram34.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram32_right = true :=
  Tree.checkToFrom_split_eq box29512_6_gram34_run box29512_6_gram34_left_eq box29512_6_gram34_right_eq box29512_6_gram35_checked box29512_6_gram64_checked

def box29512_6_gram32 : Tree 12 := .split 0 0x0 0 8 (115447380884958) box29512_6_gram33 box29512_6_gram34
theorem box29512_6_gram32_checked : box29512_6_gram32.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box29512_6_gram32_run box29512_6_gram32_left_eq box29512_6_gram32_right_eq box29512_6_gram33_checked box29512_6_gram34_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
