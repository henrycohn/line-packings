module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box07.Bounds

/-! # Gram checks for row 29512 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29512_7_gram32_run : box29512_7_gram0_right.bind (run row29512Orientation.signs 0 0x0) = box29512_7_gram0_right :=
  run_from_zero row29512Orientation.signs 0 box29512_7_gram0_right

private def box29512_7_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram0_right 0 0 0 8 (116139792878994) false).map Grid.toRows)
private def box29512_7_gram32_left : Option (Grid 12) := box29512_7_gram32_leftRows.map Grid.ofRows
private theorem box29512_7_gram32_left_eq : splitChild? row29512Orientation.signs box29512_7_gram0_right 0 0 0 8 (116139792878994) false = box29512_7_gram32_left := by decide +kernel

private def box29512_7_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram0_right 0 0 0 8 (116139792878994) true).map Grid.toRows)
private def box29512_7_gram32_right : Option (Grid 12) := box29512_7_gram32_rightRows.map Grid.ofRows
private theorem box29512_7_gram32_right_eq : splitChild? row29512Orientation.signs box29512_7_gram0_right 0 0 0 8 (116139792878994) true = box29512_7_gram32_right := by decide +kernel

private def box29512_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram32_left.bind (run row29512Orientation.signs 26 0x806585a383718530813083a581a4837185415041a14081408530817454a350a387408340a374a0748130a7848470837087408720))).map Grid.toRows)
private def box29512_7_gram33_run0 : Option (Grid 12) := box29512_7_gram33_run0Rows.map Grid.ofRows
private theorem box29512_7_gram33_run0_eq : (box29512_7_gram32_left.bind (run row29512Orientation.signs 26 0x806585a383718530813083a581a4837185415041a14081408530817454a350a387408340a374a0748130a7848470837087408720)) = box29512_7_gram33_run0 := by decide +kernel

private theorem box29512_7_gram33_run : box29512_7_gram32_left.bind (run row29512Orientation.signs 26 0x806585a383718530813083a581a4837185415041a14081408530817454a350a387408340a374a0748130a7848470837087408720) = box29512_7_gram33_run0 :=
  box29512_7_gram33_run0_eq

def box29512_7_gram33 : Tree 12 := .close 26 0x806585a383718530813083a581a4837185415041a14081408530817454a350a387408340a374a0748130a7848470837087408720
private theorem box29512_7_gram33_checked : box29512_7_gram33.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram32_left = true :=
  Tree.checkToFrom_close_eq box29512_7_gram33_run (by decide +kernel)

private theorem box29512_7_gram34_run : box29512_7_gram32_right.bind (run row29512Orientation.signs 0 0x0) = box29512_7_gram32_right :=
  run_from_zero row29512Orientation.signs 0 box29512_7_gram32_right

private def box29512_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram32_right 0 0 4 8 (-67545793703079) false).map Grid.toRows)
private def box29512_7_gram34_left : Option (Grid 12) := box29512_7_gram34_leftRows.map Grid.ofRows
private theorem box29512_7_gram34_left_eq : splitChild? row29512Orientation.signs box29512_7_gram32_right 0 0 4 8 (-67545793703079) false = box29512_7_gram34_left := by decide +kernel

private def box29512_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram32_right 0 0 4 8 (-67545793703079) true).map Grid.toRows)
private def box29512_7_gram34_right : Option (Grid 12) := box29512_7_gram34_rightRows.map Grid.ofRows
private theorem box29512_7_gram34_right_eq : splitChild? row29512Orientation.signs box29512_7_gram32_right 0 0 4 8 (-67545793703079) true = box29512_7_gram34_right := by decide +kernel

private theorem box29512_7_gram35_run : box29512_7_gram34_left.bind (run row29512Orientation.signs 0 0x0) = box29512_7_gram34_left :=
  run_from_zero row29512Orientation.signs 0 box29512_7_gram34_left

private def box29512_7_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram34_left 0 0 0 8 (161441581636485) false).map Grid.toRows)
private def box29512_7_gram35_left : Option (Grid 12) := box29512_7_gram35_leftRows.map Grid.ofRows
private theorem box29512_7_gram35_left_eq : splitChild? row29512Orientation.signs box29512_7_gram34_left 0 0 0 8 (161441581636485) false = box29512_7_gram35_left := by decide +kernel

private def box29512_7_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram34_left 0 0 0 8 (161441581636485) true).map Grid.toRows)
private def box29512_7_gram35_right : Option (Grid 12) := box29512_7_gram35_rightRows.map Grid.ofRows
private theorem box29512_7_gram35_right_eq : splitChild? row29512Orientation.signs box29512_7_gram34_left 0 0 0 8 (161441581636485) true = box29512_7_gram35_right := by decide +kernel

private theorem box29512_7_gram36_run : box29512_7_gram35_left.bind (run row29512Orientation.signs 0 0x0) = box29512_7_gram35_left :=
  run_from_zero row29512Orientation.signs 0 box29512_7_gram35_left

private def box29512_7_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram35_left 0 0 4 8 (-90745389818229) false).map Grid.toRows)
private def box29512_7_gram36_left : Option (Grid 12) := box29512_7_gram36_leftRows.map Grid.ofRows
private theorem box29512_7_gram36_left_eq : splitChild? row29512Orientation.signs box29512_7_gram35_left 0 0 4 8 (-90745389818229) false = box29512_7_gram36_left := by decide +kernel

private def box29512_7_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram35_left 0 0 4 8 (-90745389818229) true).map Grid.toRows)
private def box29512_7_gram36_right : Option (Grid 12) := box29512_7_gram36_rightRows.map Grid.ofRows
private theorem box29512_7_gram36_right_eq : splitChild? row29512Orientation.signs box29512_7_gram35_left 0 0 4 8 (-90745389818229) true = box29512_7_gram36_right := by decide +kernel

private def box29512_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram36_left.bind (run row29512Orientation.signs 2 0xa2844280))).map Grid.toRows)
private def box29512_7_gram37_run0 : Option (Grid 12) := box29512_7_gram37_run0Rows.map Grid.ofRows
private theorem box29512_7_gram37_run0_eq : (box29512_7_gram36_left.bind (run row29512Orientation.signs 2 0xa2844280)) = box29512_7_gram37_run0 := by decide +kernel

private theorem box29512_7_gram37_run : box29512_7_gram36_left.bind (run row29512Orientation.signs 2 0xa2844280) = box29512_7_gram37_run0 :=
  box29512_7_gram37_run0_eq

private def box29512_7_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram37_run0 0 0 0 8 (138790687257739) false).map Grid.toRows)
private def box29512_7_gram37_left : Option (Grid 12) := box29512_7_gram37_leftRows.map Grid.ofRows
private theorem box29512_7_gram37_left_eq : splitChild? row29512Orientation.signs box29512_7_gram37_run0 0 0 0 8 (138790687257739) false = box29512_7_gram37_left := by decide +kernel

private def box29512_7_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram37_run0 0 0 0 8 (138790687257739) true).map Grid.toRows)
private def box29512_7_gram37_right : Option (Grid 12) := box29512_7_gram37_rightRows.map Grid.ofRows
private theorem box29512_7_gram37_right_eq : splitChild? row29512Orientation.signs box29512_7_gram37_run0 0 0 0 8 (138790687257739) true = box29512_7_gram37_right := by decide +kernel

private def box29512_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram37_left.bind (run row29512Orientation.signs 10 0xa08770a4a784a084a08287428721428081408130))).map Grid.toRows)
private def box29512_7_gram38_run0 : Option (Grid 12) := box29512_7_gram38_run0Rows.map Grid.ofRows
private theorem box29512_7_gram38_run0_eq : (box29512_7_gram37_left.bind (run row29512Orientation.signs 10 0xa08770a4a784a084a08287428721428081408130)) = box29512_7_gram38_run0 := by decide +kernel

private theorem box29512_7_gram38_run : box29512_7_gram37_left.bind (run row29512Orientation.signs 10 0xa08770a4a784a084a08287428721428081408130) = box29512_7_gram38_run0 :=
  box29512_7_gram38_run0_eq

def box29512_7_gram38 : Tree 12 := .close 10 0xa08770a4a784a084a08287428721428081408130
private theorem box29512_7_gram38_checked : box29512_7_gram38.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram37_left = true :=
  Tree.checkToFrom_close_eq box29512_7_gram38_run (by decide +kernel)

private def box29512_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram37_right.bind (run row29512Orientation.signs 10 0x40a880a4a084a087a78487408731834081408130))).map Grid.toRows)
private def box29512_7_gram39_run0 : Option (Grid 12) := box29512_7_gram39_run0Rows.map Grid.ofRows
private theorem box29512_7_gram39_run0_eq : (box29512_7_gram37_right.bind (run row29512Orientation.signs 10 0x40a880a4a084a087a78487408731834081408130)) = box29512_7_gram39_run0 := by decide +kernel

private theorem box29512_7_gram39_run : box29512_7_gram37_right.bind (run row29512Orientation.signs 10 0x40a880a4a084a087a78487408731834081408130) = box29512_7_gram39_run0 :=
  box29512_7_gram39_run0_eq

def box29512_7_gram39 : Tree 12 := .close 10 0x40a880a4a084a087a78487408731834081408130
private theorem box29512_7_gram39_checked : box29512_7_gram39.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram37_right = true :=
  Tree.checkToFrom_close_eq box29512_7_gram39_run (by decide +kernel)

def box29512_7_gram37 : Tree 12 := .split 2 0xa2844280 0 8 (138790687257739) box29512_7_gram38 box29512_7_gram39
private theorem box29512_7_gram37_checked : box29512_7_gram37.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram36_left = true :=
  Tree.checkToFrom_split_eq box29512_7_gram37_run box29512_7_gram37_left_eq box29512_7_gram37_right_eq box29512_7_gram38_checked box29512_7_gram39_checked

private theorem box29512_7_gram40_run : box29512_7_gram36_right.bind (run row29512Orientation.signs 0 0x0) = box29512_7_gram36_right :=
  run_from_zero row29512Orientation.signs 0 box29512_7_gram36_right

private def box29512_7_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram36_right 0 0 0 8 (138790687257739) false).map Grid.toRows)
private def box29512_7_gram40_left : Option (Grid 12) := box29512_7_gram40_leftRows.map Grid.ofRows
private theorem box29512_7_gram40_left_eq : splitChild? row29512Orientation.signs box29512_7_gram36_right 0 0 0 8 (138790687257739) false = box29512_7_gram40_left := by decide +kernel

private def box29512_7_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram36_right 0 0 0 8 (138790687257739) true).map Grid.toRows)
private def box29512_7_gram40_right : Option (Grid 12) := box29512_7_gram40_rightRows.map Grid.ofRows
private theorem box29512_7_gram40_right_eq : splitChild? row29512Orientation.signs box29512_7_gram36_right 0 0 0 8 (138790687257739) true = box29512_7_gram40_right := by decide +kernel

private def box29512_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram40_left.bind (run row29512Orientation.signs 3 0x847087408720))).map Grid.toRows)
private def box29512_7_gram41_run0 : Option (Grid 12) := box29512_7_gram41_run0Rows.map Grid.ofRows
private theorem box29512_7_gram41_run0_eq : (box29512_7_gram40_left.bind (run row29512Orientation.signs 3 0x847087408720)) = box29512_7_gram41_run0 := by decide +kernel

private theorem box29512_7_gram41_run : box29512_7_gram40_left.bind (run row29512Orientation.signs 3 0x847087408720) = box29512_7_gram41_run0 :=
  box29512_7_gram41_run0_eq

def box29512_7_gram41 : Tree 12 := .close 3 0x847087408720
private theorem box29512_7_gram41_checked : box29512_7_gram41.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram40_left = true :=
  Tree.checkToFrom_close_eq box29512_7_gram41_run (by decide +kernel)

private def box29512_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram40_right.bind (run row29512Orientation.signs 17 0xa165a184618464728470427087204287a187768270828740a7848731834081408130))).map Grid.toRows)
private def box29512_7_gram42_run0 : Option (Grid 12) := box29512_7_gram42_run0Rows.map Grid.ofRows
private theorem box29512_7_gram42_run0_eq : (box29512_7_gram40_right.bind (run row29512Orientation.signs 17 0xa165a184618464728470427087204287a187768270828740a7848731834081408130)) = box29512_7_gram42_run0 := by decide +kernel

private theorem box29512_7_gram42_run : box29512_7_gram40_right.bind (run row29512Orientation.signs 17 0xa165a184618464728470427087204287a187768270828740a7848731834081408130) = box29512_7_gram42_run0 :=
  box29512_7_gram42_run0_eq

def box29512_7_gram42 : Tree 12 := .close 17 0xa165a184618464728470427087204287a187768270828740a7848731834081408130
private theorem box29512_7_gram42_checked : box29512_7_gram42.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram40_right = true :=
  Tree.checkToFrom_close_eq box29512_7_gram42_run (by decide +kernel)

def box29512_7_gram40 : Tree 12 := .split 0 0x0 0 8 (138790687257739) box29512_7_gram41 box29512_7_gram42
private theorem box29512_7_gram40_checked : box29512_7_gram40.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram36_right = true :=
  Tree.checkToFrom_split_eq box29512_7_gram40_run box29512_7_gram40_left_eq box29512_7_gram40_right_eq box29512_7_gram41_checked box29512_7_gram42_checked

def box29512_7_gram36 : Tree 12 := .split 0 0x0 4 8 (-90745389818229) box29512_7_gram37 box29512_7_gram40
private theorem box29512_7_gram36_checked : box29512_7_gram36.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram35_left = true :=
  Tree.checkToFrom_split_eq box29512_7_gram36_run box29512_7_gram36_left_eq box29512_7_gram36_right_eq box29512_7_gram37_checked box29512_7_gram40_checked

private theorem box29512_7_gram43_run : box29512_7_gram35_right.bind (run row29512Orientation.signs 0 0x0) = box29512_7_gram35_right :=
  run_from_zero row29512Orientation.signs 0 box29512_7_gram35_right

private def box29512_7_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram35_right 0 0 4 8 (-90745389818229) false).map Grid.toRows)
private def box29512_7_gram43_left : Option (Grid 12) := box29512_7_gram43_leftRows.map Grid.ofRows
private theorem box29512_7_gram43_left_eq : splitChild? row29512Orientation.signs box29512_7_gram35_right 0 0 4 8 (-90745389818229) false = box29512_7_gram43_left := by decide +kernel

private def box29512_7_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram35_right 0 0 4 8 (-90745389818229) true).map Grid.toRows)
private def box29512_7_gram43_right : Option (Grid 12) := box29512_7_gram43_rightRows.map Grid.ofRows
private theorem box29512_7_gram43_right_eq : splitChild? row29512Orientation.signs box29512_7_gram35_right 0 0 4 8 (-90745389818229) true = box29512_7_gram43_right := by decide +kernel

private def box29512_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram43_left.bind (run row29512Orientation.signs 1 0x8374))).map Grid.toRows)
private def box29512_7_gram44_run0 : Option (Grid 12) := box29512_7_gram44_run0Rows.map Grid.ofRows
private theorem box29512_7_gram44_run0_eq : (box29512_7_gram43_left.bind (run row29512Orientation.signs 1 0x8374)) = box29512_7_gram44_run0 := by decide +kernel

private theorem box29512_7_gram44_run : box29512_7_gram43_left.bind (run row29512Orientation.signs 1 0x8374) = box29512_7_gram44_run0 :=
  box29512_7_gram44_run0_eq

private def box29512_7_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram44_run0 0 0 0 8 (184092476015230) false).map Grid.toRows)
private def box29512_7_gram44_left : Option (Grid 12) := box29512_7_gram44_leftRows.map Grid.ofRows
private theorem box29512_7_gram44_left_eq : splitChild? row29512Orientation.signs box29512_7_gram44_run0 0 0 0 8 (184092476015230) false = box29512_7_gram44_left := by decide +kernel

private def box29512_7_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram44_run0 0 0 0 8 (184092476015230) true).map Grid.toRows)
private def box29512_7_gram44_right : Option (Grid 12) := box29512_7_gram44_rightRows.map Grid.ofRows
private theorem box29512_7_gram44_right_eq : splitChild? row29512Orientation.signs box29512_7_gram44_run0 0 0 0 8 (184092476015230) true = box29512_7_gram44_right := by decide +kernel

private def box29512_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram44_left.bind (run row29512Orientation.signs 1 0x8130))).map Grid.toRows)
private def box29512_7_gram45_run0 : Option (Grid 12) := box29512_7_gram45_run0Rows.map Grid.ofRows
private theorem box29512_7_gram45_run0_eq : (box29512_7_gram44_left.bind (run row29512Orientation.signs 1 0x8130)) = box29512_7_gram45_run0 := by decide +kernel

private theorem box29512_7_gram45_run : box29512_7_gram44_left.bind (run row29512Orientation.signs 1 0x8130) = box29512_7_gram45_run0 :=
  box29512_7_gram45_run0_eq

private def box29512_7_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram45_run0 0 0 4 8 (-102345187875804) false).map Grid.toRows)
private def box29512_7_gram45_left : Option (Grid 12) := box29512_7_gram45_leftRows.map Grid.ofRows
private theorem box29512_7_gram45_left_eq : splitChild? row29512Orientation.signs box29512_7_gram45_run0 0 0 4 8 (-102345187875804) false = box29512_7_gram45_left := by decide +kernel

private def box29512_7_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram45_run0 0 0 4 8 (-102345187875804) true).map Grid.toRows)
private def box29512_7_gram45_right : Option (Grid 12) := box29512_7_gram45_rightRows.map Grid.ofRows
private theorem box29512_7_gram45_right_eq : splitChild? row29512Orientation.signs box29512_7_gram45_run0 0 0 4 8 (-102345187875804) true = box29512_7_gram45_right := by decide +kernel

private def box29512_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram45_left.bind (run row29512Orientation.signs 8 0xa2832130a28487314280328083408140))).map Grid.toRows)
private def box29512_7_gram46_run0 : Option (Grid 12) := box29512_7_gram46_run0Rows.map Grid.ofRows
private theorem box29512_7_gram46_run0_eq : (box29512_7_gram45_left.bind (run row29512Orientation.signs 8 0xa2832130a28487314280328083408140)) = box29512_7_gram46_run0 := by decide +kernel

private theorem box29512_7_gram46_run : box29512_7_gram45_left.bind (run row29512Orientation.signs 8 0xa2832130a28487314280328083408140) = box29512_7_gram46_run0 :=
  box29512_7_gram46_run0_eq

private def box29512_7_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram46_run0 0 0 0 8 (172767028825857) false).map Grid.toRows)
private def box29512_7_gram46_left : Option (Grid 12) := box29512_7_gram46_leftRows.map Grid.ofRows
private theorem box29512_7_gram46_left_eq : splitChild? row29512Orientation.signs box29512_7_gram46_run0 0 0 0 8 (172767028825857) false = box29512_7_gram46_left := by decide +kernel

private def box29512_7_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram46_run0 0 0 0 8 (172767028825857) true).map Grid.toRows)
private def box29512_7_gram46_right : Option (Grid 12) := box29512_7_gram46_rightRows.map Grid.ofRows
private theorem box29512_7_gram46_right_eq : splitChild? row29512Orientation.signs box29512_7_gram46_run0 0 0 0 8 (172767028825857) true = box29512_7_gram46_right := by decide +kernel

private def box29512_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram46_left.bind (run row29512Orientation.signs 14 0xa165a6727681618761a5a784a284a184a283a1324280874083408140))).map Grid.toRows)
private def box29512_7_gram47_run0 : Option (Grid 12) := box29512_7_gram47_run0Rows.map Grid.ofRows
private theorem box29512_7_gram47_run0_eq : (box29512_7_gram46_left.bind (run row29512Orientation.signs 14 0xa165a6727681618761a5a784a284a184a283a1324280874083408140)) = box29512_7_gram47_run0 := by decide +kernel

private theorem box29512_7_gram47_run : box29512_7_gram46_left.bind (run row29512Orientation.signs 14 0xa165a6727681618761a5a784a284a184a283a1324280874083408140) = box29512_7_gram47_run0 :=
  box29512_7_gram47_run0_eq

def box29512_7_gram47 : Tree 12 := .close 14 0xa165a6727681618761a5a784a284a184a283a1324280874083408140
private theorem box29512_7_gram47_checked : box29512_7_gram47.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram46_left = true :=
  Tree.checkToFrom_close_eq box29512_7_gram47_run (by decide +kernel)

private def box29512_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram46_right.bind (run row29512Orientation.signs 15 0xa165a6846184647276816481618761a5a685a18464828742a13242808140))).map Grid.toRows)
private def box29512_7_gram48_run0 : Option (Grid 12) := box29512_7_gram48_run0Rows.map Grid.ofRows
private theorem box29512_7_gram48_run0_eq : (box29512_7_gram46_right.bind (run row29512Orientation.signs 15 0xa165a6846184647276816481618761a5a685a18464828742a13242808140)) = box29512_7_gram48_run0 := by decide +kernel

private theorem box29512_7_gram48_run : box29512_7_gram46_right.bind (run row29512Orientation.signs 15 0xa165a6846184647276816481618761a5a685a18464828742a13242808140) = box29512_7_gram48_run0 :=
  box29512_7_gram48_run0_eq

def box29512_7_gram48 : Tree 12 := .close 15 0xa165a6846184647276816481618761a5a685a18464828742a13242808140
private theorem box29512_7_gram48_checked : box29512_7_gram48.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram46_right = true :=
  Tree.checkToFrom_close_eq box29512_7_gram48_run (by decide +kernel)

def box29512_7_gram46 : Tree 12 := .split 8 0xa2832130a28487314280328083408140 0 8 (172767028825857) box29512_7_gram47 box29512_7_gram48
private theorem box29512_7_gram46_checked : box29512_7_gram46.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram45_left = true :=
  Tree.checkToFrom_split_eq box29512_7_gram46_run box29512_7_gram46_left_eq box29512_7_gram46_right_eq box29512_7_gram47_checked box29512_7_gram48_checked

private def box29512_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram45_right.bind (run row29512Orientation.signs 32 0x806286718741814060a7718661a581a480a47681a651a041a740a14061a5a16581a4a651a041a140a13061877184a084a08276818740a2848731428083408140))).map Grid.toRows)
private def box29512_7_gram49_run0 : Option (Grid 12) := box29512_7_gram49_run0Rows.map Grid.ofRows
private theorem box29512_7_gram49_run0_eq : (box29512_7_gram45_right.bind (run row29512Orientation.signs 32 0x806286718741814060a7718661a581a480a47681a651a041a740a14061a5a16581a4a651a041a140a13061877184a084a08276818740a2848731428083408140)) = box29512_7_gram49_run0 := by decide +kernel

private theorem box29512_7_gram49_run : box29512_7_gram45_right.bind (run row29512Orientation.signs 32 0x806286718741814060a7718661a581a480a47681a651a041a740a14061a5a16581a4a651a041a140a13061877184a084a08276818740a2848731428083408140) = box29512_7_gram49_run0 :=
  box29512_7_gram49_run0_eq

def box29512_7_gram49 : Tree 12 := .close 32 0x806286718741814060a7718661a581a480a47681a651a041a740a14061a5a16581a4a651a041a140a13061877184a084a08276818740a2848731428083408140
private theorem box29512_7_gram49_checked : box29512_7_gram49.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram45_right = true :=
  Tree.checkToFrom_close_eq box29512_7_gram49_run (by decide +kernel)

def box29512_7_gram45 : Tree 12 := .split 1 0x8130 4 8 (-102345187875804) box29512_7_gram46 box29512_7_gram49
private theorem box29512_7_gram45_checked : box29512_7_gram45.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram44_left = true :=
  Tree.checkToFrom_split_eq box29512_7_gram45_run box29512_7_gram45_left_eq box29512_7_gram45_right_eq box29512_7_gram46_checked box29512_7_gram49_checked

private def box29512_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram44_right.bind (run row29512Orientation.signs 1 0x8320))).map Grid.toRows)
private def box29512_7_gram50_run0 : Option (Grid 12) := box29512_7_gram50_run0Rows.map Grid.ofRows
private theorem box29512_7_gram50_run0_eq : (box29512_7_gram44_right.bind (run row29512Orientation.signs 1 0x8320)) = box29512_7_gram50_run0 := by decide +kernel

private theorem box29512_7_gram50_run : box29512_7_gram44_right.bind (run row29512Orientation.signs 1 0x8320) = box29512_7_gram50_run0 :=
  box29512_7_gram50_run0_eq

private def box29512_7_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram50_run0 0 0 4 8 (-102345187875804) false).map Grid.toRows)
private def box29512_7_gram50_left : Option (Grid 12) := box29512_7_gram50_leftRows.map Grid.ofRows
private theorem box29512_7_gram50_left_eq : splitChild? row29512Orientation.signs box29512_7_gram50_run0 0 0 4 8 (-102345187875804) false = box29512_7_gram50_left := by decide +kernel

private def box29512_7_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram50_run0 0 0 4 8 (-102345187875804) true).map Grid.toRows)
private def box29512_7_gram50_right : Option (Grid 12) := box29512_7_gram50_rightRows.map Grid.ofRows
private theorem box29512_7_gram50_right_eq : splitChild? row29512Orientation.signs box29512_7_gram50_run0 0 0 4 8 (-102345187875804) true = box29512_7_gram50_right := by decide +kernel

private theorem box29512_7_gram51_run : box29512_7_gram50_left.bind (run row29512Orientation.signs 0 0x0) = box29512_7_gram50_left :=
  run_from_zero row29512Orientation.signs 0 box29512_7_gram50_left

private def box29512_7_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram50_left 0 0 0 8 (195417923204603) false).map Grid.toRows)
private def box29512_7_gram51_left : Option (Grid 12) := box29512_7_gram51_leftRows.map Grid.ofRows
private theorem box29512_7_gram51_left_eq : splitChild? row29512Orientation.signs box29512_7_gram50_left 0 0 0 8 (195417923204603) false = box29512_7_gram51_left := by decide +kernel

private def box29512_7_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram50_left 0 0 0 8 (195417923204603) true).map Grid.toRows)
private def box29512_7_gram51_right : Option (Grid 12) := box29512_7_gram51_rightRows.map Grid.ofRows
private theorem box29512_7_gram51_right_eq : splitChild? row29512Orientation.signs box29512_7_gram50_left 0 0 0 8 (195417923204603) true = box29512_7_gram51_right := by decide +kernel

private def box29512_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram51_left.bind (run row29512Orientation.signs 11 0x618761a5a685a184a187a78464828742428081408130))).map Grid.toRows)
private def box29512_7_gram52_run0 : Option (Grid 12) := box29512_7_gram52_run0Rows.map Grid.ofRows
private theorem box29512_7_gram52_run0_eq : (box29512_7_gram51_left.bind (run row29512Orientation.signs 11 0x618761a5a685a184a187a78464828742428081408130)) = box29512_7_gram52_run0 := by decide +kernel

private theorem box29512_7_gram52_run : box29512_7_gram51_left.bind (run row29512Orientation.signs 11 0x618761a5a685a184a187a78464828742428081408130) = box29512_7_gram52_run0 :=
  box29512_7_gram52_run0_eq

private def box29512_7_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram52_run0 0 0 4 8 (-108145086904591) false).map Grid.toRows)
private def box29512_7_gram52_left : Option (Grid 12) := box29512_7_gram52_leftRows.map Grid.ofRows
private theorem box29512_7_gram52_left_eq : splitChild? row29512Orientation.signs box29512_7_gram52_run0 0 0 4 8 (-108145086904591) false = box29512_7_gram52_left := by decide +kernel

private def box29512_7_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram52_run0 0 0 4 8 (-108145086904591) true).map Grid.toRows)
private def box29512_7_gram52_right : Option (Grid 12) := box29512_7_gram52_rightRows.map Grid.ofRows
private theorem box29512_7_gram52_right_eq : splitChild? row29512Orientation.signs box29512_7_gram52_run0 0 0 4 8 (-108145086904591) true = box29512_7_gram52_right := by decide +kernel

private def box29512_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram52_left.bind (run row29512Orientation.signs 8 0xa165a684618464727681648142808140))).map Grid.toRows)
private def box29512_7_gram53_run0 : Option (Grid 12) := box29512_7_gram53_run0Rows.map Grid.ofRows
private theorem box29512_7_gram53_run0_eq : (box29512_7_gram52_left.bind (run row29512Orientation.signs 8 0xa165a684618464727681648142808140)) = box29512_7_gram53_run0 := by decide +kernel

private theorem box29512_7_gram53_run : box29512_7_gram52_left.bind (run row29512Orientation.signs 8 0xa165a684618464727681648142808140) = box29512_7_gram53_run0 :=
  box29512_7_gram53_run0_eq

def box29512_7_gram53 : Tree 12 := .close 8 0xa165a684618464727681648142808140
private theorem box29512_7_gram53_checked : box29512_7_gram53.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram52_left = true :=
  Tree.checkToFrom_close_eq box29512_7_gram53_run (by decide +kernel)

private def box29512_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram52_right.bind (run row29512Orientation.signs 7 0xa165a68461846472768164814280))).map Grid.toRows)
private def box29512_7_gram54_run0 : Option (Grid 12) := box29512_7_gram54_run0Rows.map Grid.ofRows
private theorem box29512_7_gram54_run0_eq : (box29512_7_gram52_right.bind (run row29512Orientation.signs 7 0xa165a68461846472768164814280)) = box29512_7_gram54_run0 := by decide +kernel

private theorem box29512_7_gram54_run : box29512_7_gram52_right.bind (run row29512Orientation.signs 7 0xa165a68461846472768164814280) = box29512_7_gram54_run0 :=
  box29512_7_gram54_run0_eq

def box29512_7_gram54 : Tree 12 := .close 7 0xa165a68461846472768164814280
private theorem box29512_7_gram54_checked : box29512_7_gram54.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram52_right = true :=
  Tree.checkToFrom_close_eq box29512_7_gram54_run (by decide +kernel)

def box29512_7_gram52 : Tree 12 := .split 11 0x618761a5a685a184a187a78464828742428081408130 4 8 (-108145086904591) box29512_7_gram53 box29512_7_gram54
private theorem box29512_7_gram52_checked : box29512_7_gram52.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram51_left = true :=
  Tree.checkToFrom_split_eq box29512_7_gram52_run box29512_7_gram52_left_eq box29512_7_gram52_right_eq box29512_7_gram53_checked box29512_7_gram54_checked

private def box29512_7_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram51_right.bind (run row29512Orientation.signs 18 0x85a4647254a1768161a5a685a184a13287402130a2848742428032808340814081308320))).map Grid.toRows)
private def box29512_7_gram55_run0 : Option (Grid 12) := box29512_7_gram55_run0Rows.map Grid.ofRows
private theorem box29512_7_gram55_run0_eq : (box29512_7_gram51_right.bind (run row29512Orientation.signs 18 0x85a4647254a1768161a5a685a184a13287402130a2848742428032808340814081308320)) = box29512_7_gram55_run0 := by decide +kernel

private theorem box29512_7_gram55_run : box29512_7_gram51_right.bind (run row29512Orientation.signs 18 0x85a4647254a1768161a5a685a184a13287402130a2848742428032808340814081308320) = box29512_7_gram55_run0 :=
  box29512_7_gram55_run0_eq

private def box29512_7_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram55_run0 0 0 4 8 (-108145086904591) false).map Grid.toRows)
private def box29512_7_gram55_left : Option (Grid 12) := box29512_7_gram55_leftRows.map Grid.ofRows
private theorem box29512_7_gram55_left_eq : splitChild? row29512Orientation.signs box29512_7_gram55_run0 0 0 4 8 (-108145086904591) false = box29512_7_gram55_left := by decide +kernel

private def box29512_7_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram55_run0 0 0 4 8 (-108145086904591) true).map Grid.toRows)
private def box29512_7_gram55_right : Option (Grid 12) := box29512_7_gram55_rightRows.map Grid.ofRows
private theorem box29512_7_gram55_right_eq : splitChild? row29512Orientation.signs box29512_7_gram55_run0 0 0 4 8 (-108145086904591) true = box29512_7_gram55_right := by decide +kernel

private def box29512_7_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram55_left.bind (run row29512Orientation.signs 32 0x876187417186817661a5a165a68476848672768164818761a651648761a5a684768461846481a65187217140648761a5a684768470826481a65187217140213061a5a685a184618485a3708264726481872142803280874083408140))).map Grid.toRows)
private def box29512_7_gram56_run0 : Option (Grid 12) := box29512_7_gram56_run0Rows.map Grid.ofRows
private theorem box29512_7_gram56_run0_eq : (box29512_7_gram55_left.bind (run row29512Orientation.signs 32 0x876187417186817661a5a165a68476848672768164818761a651648761a5a684768461846481a65187217140648761a5a684768470826481a65187217140213061a5a685a184618485a3708264726481872142803280874083408140)) = box29512_7_gram56_run0 := by decide +kernel

private def box29512_7_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram56_run0.bind (run row29512Orientation.signs 14 0x876187417186817661a5a165a68476848672768164818761a6516487))).map Grid.toRows)
private def box29512_7_gram56_run32 : Option (Grid 12) := box29512_7_gram56_run32Rows.map Grid.ofRows
private theorem box29512_7_gram56_run32_eq : (box29512_7_gram56_run0.bind (run row29512Orientation.signs 14 0x876187417186817661a5a165a68476848672768164818761a6516487)) = box29512_7_gram56_run32 := by decide +kernel

private theorem box29512_7_gram56_run : box29512_7_gram55_left.bind (run row29512Orientation.signs 46 0x876187417186817661a5a165a68476848672768164818761a651648761a5a684768461846481a65187217140648761a5a684768470826481a65187217140213061a5a685a184618485a3708264726481872142803280874083408140) = box29512_7_gram56_run32 :=
  run_from_eq row29512Orientation.signs 32 14 0x876187417186817661a5a165a68476848672768164818761a651648761a5a684768461846481a65187217140648761a5a684768470826481a65187217140213061a5a685a184618485a3708264726481872142803280874083408140 box29512_7_gram56_run0_eq (box29512_7_gram56_run32_eq)

def box29512_7_gram56 : Tree 12 := .close 46 0x876187417186817661a5a165a68476848672768164818761a651648761a5a684768461846481a65187217140648761a5a684768470826481a65187217140213061a5a685a184618485a3708264726481872142803280874083408140
private theorem box29512_7_gram56_checked : box29512_7_gram56.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram55_left = true :=
  Tree.checkToFrom_close_eq box29512_7_gram56_run (by decide +kernel)

private def box29512_7_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram55_right.bind (run row29512Orientation.signs 32 0x76b996b797b676848672968176816481876196b7648797b661a5a684768496816481a65196b7648797b661a5a6847684618496816481a65196b7648797b661a5768496816481a65161a5a1846184647297816481428087408140))).map Grid.toRows)
private def box29512_7_gram57_run0 : Option (Grid 12) := box29512_7_gram57_run0Rows.map Grid.ofRows
private theorem box29512_7_gram57_run0_eq : (box29512_7_gram55_right.bind (run row29512Orientation.signs 32 0x76b996b797b676848672968176816481876196b7648797b661a5a684768496816481a65196b7648797b661a5a6847684618496816481a65196b7648797b661a5768496816481a65161a5a1846184647297816481428087408140)) = box29512_7_gram57_run0 := by decide +kernel

private def box29512_7_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram57_run0.bind (run row29512Orientation.signs 13 0x76b996b797b676848672968176816481876196b7648797b661a5))).map Grid.toRows)
private def box29512_7_gram57_run32 : Option (Grid 12) := box29512_7_gram57_run32Rows.map Grid.ofRows
private theorem box29512_7_gram57_run32_eq : (box29512_7_gram57_run0.bind (run row29512Orientation.signs 13 0x76b996b797b676848672968176816481876196b7648797b661a5)) = box29512_7_gram57_run32 := by decide +kernel

private theorem box29512_7_gram57_run : box29512_7_gram55_right.bind (run row29512Orientation.signs 45 0x76b996b797b676848672968176816481876196b7648797b661a5a684768496816481a65196b7648797b661a5a6847684618496816481a65196b7648797b661a5768496816481a65161a5a1846184647297816481428087408140) = box29512_7_gram57_run32 :=
  run_from_eq row29512Orientation.signs 32 13 0x76b996b797b676848672968176816481876196b7648797b661a5a684768496816481a65196b7648797b661a5a6847684618496816481a65196b7648797b661a5768496816481a65161a5a1846184647297816481428087408140 box29512_7_gram57_run0_eq (box29512_7_gram57_run32_eq)

def box29512_7_gram57 : Tree 12 := .close 45 0x76b996b797b676848672968176816481876196b7648797b661a5a684768496816481a65196b7648797b661a5a6847684618496816481a65196b7648797b661a5768496816481a65161a5a1846184647297816481428087408140
private theorem box29512_7_gram57_checked : box29512_7_gram57.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram55_right = true :=
  Tree.checkToFrom_close_eq box29512_7_gram57_run (by decide +kernel)

def box29512_7_gram55 : Tree 12 := .split 18 0x85a4647254a1768161a5a685a184a13287402130a2848742428032808340814081308320 4 8 (-108145086904591) box29512_7_gram56 box29512_7_gram57
private theorem box29512_7_gram55_checked : box29512_7_gram55.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram51_right = true :=
  Tree.checkToFrom_split_eq box29512_7_gram55_run box29512_7_gram55_left_eq box29512_7_gram55_right_eq box29512_7_gram56_checked box29512_7_gram57_checked

def box29512_7_gram51 : Tree 12 := .split 0 0x0 0 8 (195417923204603) box29512_7_gram52 box29512_7_gram55
private theorem box29512_7_gram51_checked : box29512_7_gram51.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram50_left = true :=
  Tree.checkToFrom_split_eq box29512_7_gram51_run box29512_7_gram51_left_eq box29512_7_gram51_right_eq box29512_7_gram52_checked box29512_7_gram55_checked

private theorem box29512_7_gram58_run : box29512_7_gram50_right.bind (run row29512Orientation.signs 0 0x0) = box29512_7_gram50_right :=
  run_from_zero row29512Orientation.signs 0 box29512_7_gram50_right

private def box29512_7_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram50_right 0 0 0 8 (195417923204603) false).map Grid.toRows)
private def box29512_7_gram58_left : Option (Grid 12) := box29512_7_gram58_leftRows.map Grid.ofRows
private theorem box29512_7_gram58_left_eq : splitChild? row29512Orientation.signs box29512_7_gram50_right 0 0 0 8 (195417923204603) false = box29512_7_gram58_left := by decide +kernel

private def box29512_7_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram50_right 0 0 0 8 (195417923204603) true).map Grid.toRows)
private def box29512_7_gram58_right : Option (Grid 12) := box29512_7_gram58_rightRows.map Grid.ofRows
private theorem box29512_7_gram58_right_eq : splitChild? row29512Orientation.signs box29512_7_gram50_right 0 0 0 8 (195417923204603) true = box29512_7_gram58_right := by decide +kernel

private def box29512_7_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram58_left.bind (run row29512Orientation.signs 32 0x8472876276818671876176b996b797b661a596817681a65196b7618797b661a596817681a651a140618761a5a685a184a084a0828532978176818740a187a784a28452a3874242803280834081408130))).map Grid.toRows)
private def box29512_7_gram59_run0 : Option (Grid 12) := box29512_7_gram59_run0Rows.map Grid.ofRows
private theorem box29512_7_gram59_run0_eq : (box29512_7_gram58_left.bind (run row29512Orientation.signs 32 0x8472876276818671876176b996b797b661a596817681a65196b7618797b661a596817681a651a140618761a5a685a184a084a0828532978176818740a187a784a28452a3874242803280834081408130)) = box29512_7_gram59_run0 := by decide +kernel

private def box29512_7_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram59_run0.bind (run row29512Orientation.signs 8 0x8472876276818671876176b996b797b6))).map Grid.toRows)
private def box29512_7_gram59_run32 : Option (Grid 12) := box29512_7_gram59_run32Rows.map Grid.ofRows
private theorem box29512_7_gram59_run32_eq : (box29512_7_gram59_run0.bind (run row29512Orientation.signs 8 0x8472876276818671876176b996b797b6)) = box29512_7_gram59_run32 := by decide +kernel

private theorem box29512_7_gram59_run : box29512_7_gram58_left.bind (run row29512Orientation.signs 40 0x8472876276818671876176b996b797b661a596817681a65196b7618797b661a596817681a651a140618761a5a685a184a084a0828532978176818740a187a784a28452a3874242803280834081408130) = box29512_7_gram59_run32 :=
  run_from_eq row29512Orientation.signs 32 8 0x8472876276818671876176b996b797b661a596817681a65196b7618797b661a596817681a651a140618761a5a685a184a084a0828532978176818740a187a784a28452a3874242803280834081408130 box29512_7_gram59_run0_eq (box29512_7_gram59_run32_eq)

def box29512_7_gram59 : Tree 12 := .close 40 0x8472876276818671876176b996b797b661a596817681a65196b7618797b661a596817681a651a140618761a5a685a184a084a0828532978176818740a187a784a28452a3874242803280834081408130
private theorem box29512_7_gram59_checked : box29512_7_gram59.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram58_left = true :=
  Tree.checkToFrom_close_eq box29512_7_gram59_run (by decide +kernel)

private def box29512_7_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram58_right.bind (run row29512Orientation.signs 30 0x96b797b696b797b696b797b696b797b6a65196b797b696817681618761a5a685a1846472a1329781768187402130a284874242803280834081408130))).map Grid.toRows)
private def box29512_7_gram60_run0 : Option (Grid 12) := box29512_7_gram60_run0Rows.map Grid.ofRows
private theorem box29512_7_gram60_run0_eq : (box29512_7_gram58_right.bind (run row29512Orientation.signs 30 0x96b797b696b797b696b797b696b797b6a65196b797b696817681618761a5a685a1846472a1329781768187402130a284874242803280834081408130)) = box29512_7_gram60_run0 := by decide +kernel

private theorem box29512_7_gram60_run : box29512_7_gram58_right.bind (run row29512Orientation.signs 30 0x96b797b696b797b696b797b696b797b6a65196b797b696817681618761a5a685a1846472a1329781768187402130a284874242803280834081408130) = box29512_7_gram60_run0 :=
  box29512_7_gram60_run0_eq

private def box29512_7_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram60_run0 0 0 4 8 (-96545288847017) false).map Grid.toRows)
private def box29512_7_gram60_left : Option (Grid 12) := box29512_7_gram60_leftRows.map Grid.ofRows
private theorem box29512_7_gram60_left_eq : splitChild? row29512Orientation.signs box29512_7_gram60_run0 0 0 4 8 (-96545288847017) false = box29512_7_gram60_left := by decide +kernel

private def box29512_7_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram60_run0 0 0 4 8 (-96545288847017) true).map Grid.toRows)
private def box29512_7_gram60_right : Option (Grid 12) := box29512_7_gram60_rightRows.map Grid.ofRows
private theorem box29512_7_gram60_right_eq : splitChild? row29512Orientation.signs box29512_7_gram60_run0 0 0 4 8 (-96545288847017) true = box29512_7_gram60_right := by decide +kernel

private def box29512_7_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram60_left.bind (run row29512Orientation.signs 28 0x76b996b797b676849681648196b7648797b661a5a6847684618496816481a65196b7648761a57684a1846184647297816481428087408140))).map Grid.toRows)
private def box29512_7_gram61_run0 : Option (Grid 12) := box29512_7_gram61_run0Rows.map Grid.ofRows
private theorem box29512_7_gram61_run0_eq : (box29512_7_gram60_left.bind (run row29512Orientation.signs 28 0x76b996b797b676849681648196b7648797b661a5a6847684618496816481a65196b7648761a57684a1846184647297816481428087408140)) = box29512_7_gram61_run0 := by decide +kernel

private theorem box29512_7_gram61_run : box29512_7_gram60_left.bind (run row29512Orientation.signs 28 0x76b996b797b676849681648196b7648797b661a5a6847684618496816481a65196b7648761a57684a1846184647297816481428087408140) = box29512_7_gram61_run0 :=
  box29512_7_gram61_run0_eq

def box29512_7_gram61 : Tree 12 := .close 28 0x76b996b797b676849681648196b7648797b661a5a6847684618496816481a65196b7648761a57684a1846184647297816481428087408140
private theorem box29512_7_gram61_checked : box29512_7_gram61.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram60_left = true :=
  Tree.checkToFrom_close_eq box29512_7_gram61_run (by decide +kernel)

private def box29512_7_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram60_right.bind (run row29512Orientation.signs 18 0xa165a68461846472648176b996b797b661a57684a1846472978196816481428087408140))).map Grid.toRows)
private def box29512_7_gram62_run0 : Option (Grid 12) := box29512_7_gram62_run0Rows.map Grid.ofRows
private theorem box29512_7_gram62_run0_eq : (box29512_7_gram60_right.bind (run row29512Orientation.signs 18 0xa165a68461846472648176b996b797b661a57684a1846472978196816481428087408140)) = box29512_7_gram62_run0 := by decide +kernel

private theorem box29512_7_gram62_run : box29512_7_gram60_right.bind (run row29512Orientation.signs 18 0xa165a68461846472648176b996b797b661a57684a1846472978196816481428087408140) = box29512_7_gram62_run0 :=
  box29512_7_gram62_run0_eq

def box29512_7_gram62 : Tree 12 := .close 18 0xa165a68461846472648176b996b797b661a57684a1846472978196816481428087408140
private theorem box29512_7_gram62_checked : box29512_7_gram62.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram60_right = true :=
  Tree.checkToFrom_close_eq box29512_7_gram62_run (by decide +kernel)

def box29512_7_gram60 : Tree 12 := .split 30 0x96b797b696b797b696b797b696b797b6a65196b797b696817681618761a5a685a1846472a1329781768187402130a284874242803280834081408130 4 8 (-96545288847017) box29512_7_gram61 box29512_7_gram62
private theorem box29512_7_gram60_checked : box29512_7_gram60.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram58_right = true :=
  Tree.checkToFrom_split_eq box29512_7_gram60_run box29512_7_gram60_left_eq box29512_7_gram60_right_eq box29512_7_gram61_checked box29512_7_gram62_checked

def box29512_7_gram58 : Tree 12 := .split 0 0x0 0 8 (195417923204603) box29512_7_gram59 box29512_7_gram60
private theorem box29512_7_gram58_checked : box29512_7_gram58.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram50_right = true :=
  Tree.checkToFrom_split_eq box29512_7_gram58_run box29512_7_gram58_left_eq box29512_7_gram58_right_eq box29512_7_gram59_checked box29512_7_gram60_checked

def box29512_7_gram50 : Tree 12 := .split 1 0x8320 4 8 (-102345187875804) box29512_7_gram51 box29512_7_gram58
private theorem box29512_7_gram50_checked : box29512_7_gram50.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram44_right = true :=
  Tree.checkToFrom_split_eq box29512_7_gram50_run box29512_7_gram50_left_eq box29512_7_gram50_right_eq box29512_7_gram51_checked box29512_7_gram58_checked

def box29512_7_gram44 : Tree 12 := .split 1 0x8374 0 8 (184092476015230) box29512_7_gram45 box29512_7_gram50
private theorem box29512_7_gram44_checked : box29512_7_gram44.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram43_left = true :=
  Tree.checkToFrom_split_eq box29512_7_gram44_run box29512_7_gram44_left_eq box29512_7_gram44_right_eq box29512_7_gram45_checked box29512_7_gram50_checked

private theorem box29512_7_gram63_run : box29512_7_gram43_right.bind (run row29512Orientation.signs 0 0x0) = box29512_7_gram43_right :=
  run_from_zero row29512Orientation.signs 0 box29512_7_gram43_right

private def box29512_7_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram43_right 0 0 0 8 (184092476015230) false).map Grid.toRows)
private def box29512_7_gram63_left : Option (Grid 12) := box29512_7_gram63_leftRows.map Grid.ofRows
private theorem box29512_7_gram63_left_eq : splitChild? row29512Orientation.signs box29512_7_gram43_right 0 0 0 8 (184092476015230) false = box29512_7_gram63_left := by decide +kernel

private def box29512_7_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram43_right 0 0 0 8 (184092476015230) true).map Grid.toRows)
private def box29512_7_gram63_right : Option (Grid 12) := box29512_7_gram63_rightRows.map Grid.ofRows
private theorem box29512_7_gram63_right_eq : splitChild? row29512Orientation.signs box29512_7_gram43_right 0 0 0 8 (184092476015230) true = box29512_7_gram63_right := by decide +kernel

private def box29512_7_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram63_left.bind (run row29512Orientation.signs 23 0x76b996b797b697819681768161a581a4a651a14061a5a165a084a1876187a087a784718487408742428081408130))).map Grid.toRows)
private def box29512_7_gram64_run0 : Option (Grid 12) := box29512_7_gram64_run0Rows.map Grid.ofRows
private theorem box29512_7_gram64_run0_eq : (box29512_7_gram63_left.bind (run row29512Orientation.signs 23 0x76b996b797b697819681768161a581a4a651a14061a5a165a084a1876187a087a784718487408742428081408130)) = box29512_7_gram64_run0 := by decide +kernel

private theorem box29512_7_gram64_run : box29512_7_gram63_left.bind (run row29512Orientation.signs 23 0x76b996b797b697819681768161a581a4a651a14061a5a165a084a1876187a087a784718487408742428081408130) = box29512_7_gram64_run0 :=
  box29512_7_gram64_run0_eq

def box29512_7_gram64 : Tree 12 := .close 23 0x76b996b797b697819681768161a581a4a651a14061a5a165a084a1876187a087a784718487408742428081408130
private theorem box29512_7_gram64_checked : box29512_7_gram64.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram63_left = true :=
  Tree.checkToFrom_close_eq box29512_7_gram64_run (by decide +kernel)

private def box29512_7_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram63_right.bind (run row29512Orientation.signs 2 0x81308320))).map Grid.toRows)
private def box29512_7_gram65_run0 : Option (Grid 12) := box29512_7_gram65_run0Rows.map Grid.ofRows
private theorem box29512_7_gram65_run0_eq : (box29512_7_gram63_right.bind (run row29512Orientation.signs 2 0x81308320)) = box29512_7_gram65_run0 := by decide +kernel

private theorem box29512_7_gram65_run : box29512_7_gram63_right.bind (run row29512Orientation.signs 2 0x81308320) = box29512_7_gram65_run0 :=
  box29512_7_gram65_run0_eq

private def box29512_7_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram65_run0 0 0 4 8 (-79145591760654) false).map Grid.toRows)
private def box29512_7_gram65_left : Option (Grid 12) := box29512_7_gram65_leftRows.map Grid.ofRows
private theorem box29512_7_gram65_left_eq : splitChild? row29512Orientation.signs box29512_7_gram65_run0 0 0 4 8 (-79145591760654) false = box29512_7_gram65_left := by decide +kernel

private def box29512_7_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram65_run0 0 0 4 8 (-79145591760654) true).map Grid.toRows)
private def box29512_7_gram65_right : Option (Grid 12) := box29512_7_gram65_rightRows.map Grid.ofRows
private theorem box29512_7_gram65_right_eq : splitChild? row29512Orientation.signs box29512_7_gram65_run0 0 0 4 8 (-79145591760654) true = box29512_7_gram65_right := by decide +kernel

private theorem box29512_7_gram66_run : box29512_7_gram65_left.bind (run row29512Orientation.signs 0 0x0) = box29512_7_gram65_left :=
  run_from_zero row29512Orientation.signs 0 box29512_7_gram65_left

private def box29512_7_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram65_left 0 0 0 8 (195417923204603) false).map Grid.toRows)
private def box29512_7_gram66_left : Option (Grid 12) := box29512_7_gram66_leftRows.map Grid.ofRows
private theorem box29512_7_gram66_left_eq : splitChild? row29512Orientation.signs box29512_7_gram65_left 0 0 0 8 (195417923204603) false = box29512_7_gram66_left := by decide +kernel

private def box29512_7_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram65_left 0 0 0 8 (195417923204603) true).map Grid.toRows)
private def box29512_7_gram66_right : Option (Grid 12) := box29512_7_gram66_rightRows.map Grid.ofRows
private theorem box29512_7_gram66_right_eq : splitChild? row29512Orientation.signs box29512_7_gram65_left 0 0 0 8 (195417923204603) true = box29512_7_gram66_right := by decide +kernel

private def box29512_7_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram66_left.bind (run row29512Orientation.signs 17 0x76b996b797b6978196817681618761a5a1848740a187a685a7847184874242808140))).map Grid.toRows)
private def box29512_7_gram67_run0 : Option (Grid 12) := box29512_7_gram67_run0Rows.map Grid.ofRows
private theorem box29512_7_gram67_run0_eq : (box29512_7_gram66_left.bind (run row29512Orientation.signs 17 0x76b996b797b6978196817681618761a5a1848740a187a685a7847184874242808140)) = box29512_7_gram67_run0 := by decide +kernel

private theorem box29512_7_gram67_run : box29512_7_gram66_left.bind (run row29512Orientation.signs 17 0x76b996b797b6978196817681618761a5a1848740a187a685a7847184874242808140) = box29512_7_gram67_run0 :=
  box29512_7_gram67_run0_eq

def box29512_7_gram67 : Tree 12 := .close 17 0x76b996b797b6978196817681618761a5a1848740a187a685a7847184874242808140
private theorem box29512_7_gram67_checked : box29512_7_gram67.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram66_left = true :=
  Tree.checkToFrom_close_eq box29512_7_gram67_run (by decide +kernel)

private def box29512_7_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram66_right.bind (run row29512Orientation.signs 23 0x76b996b797b676b996b797b67684968164816487618761a5a685a184a174978176818740a7846472874242808140))).map Grid.toRows)
private def box29512_7_gram68_run0 : Option (Grid 12) := box29512_7_gram68_run0Rows.map Grid.ofRows
private theorem box29512_7_gram68_run0_eq : (box29512_7_gram66_right.bind (run row29512Orientation.signs 23 0x76b996b797b676b996b797b67684968164816487618761a5a685a184a174978176818740a7846472874242808140)) = box29512_7_gram68_run0 := by decide +kernel

private theorem box29512_7_gram68_run : box29512_7_gram66_right.bind (run row29512Orientation.signs 23 0x76b996b797b676b996b797b67684968164816487618761a5a685a184a174978176818740a7846472874242808140) = box29512_7_gram68_run0 :=
  box29512_7_gram68_run0_eq

def box29512_7_gram68 : Tree 12 := .close 23 0x76b996b797b676b996b797b67684968164816487618761a5a685a184a174978176818740a7846472874242808140
private theorem box29512_7_gram68_checked : box29512_7_gram68.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram66_right = true :=
  Tree.checkToFrom_close_eq box29512_7_gram68_run (by decide +kernel)

def box29512_7_gram66 : Tree 12 := .split 0 0x0 0 8 (195417923204603) box29512_7_gram67 box29512_7_gram68
private theorem box29512_7_gram66_checked : box29512_7_gram66.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram65_left = true :=
  Tree.checkToFrom_split_eq box29512_7_gram66_run box29512_7_gram66_left_eq box29512_7_gram66_right_eq box29512_7_gram67_checked box29512_7_gram68_checked

private def box29512_7_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram65_right.bind (run row29512Orientation.signs 24 0x87648762867176b996b797b67684968164816487618761a5a18497817681a187a685a784718487406472874242808140))).map Grid.toRows)
private def box29512_7_gram69_run0 : Option (Grid 12) := box29512_7_gram69_run0Rows.map Grid.ofRows
private theorem box29512_7_gram69_run0_eq : (box29512_7_gram65_right.bind (run row29512Orientation.signs 24 0x87648762867176b996b797b67684968164816487618761a5a18497817681a187a685a784718487406472874242808140)) = box29512_7_gram69_run0 := by decide +kernel

private theorem box29512_7_gram69_run : box29512_7_gram65_right.bind (run row29512Orientation.signs 24 0x87648762867176b996b797b67684968164816487618761a5a18497817681a187a685a784718487406472874242808140) = box29512_7_gram69_run0 :=
  box29512_7_gram69_run0_eq

def box29512_7_gram69 : Tree 12 := .close 24 0x87648762867176b996b797b67684968164816487618761a5a18497817681a187a685a784718487406472874242808140
private theorem box29512_7_gram69_checked : box29512_7_gram69.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram65_right = true :=
  Tree.checkToFrom_close_eq box29512_7_gram69_run (by decide +kernel)

def box29512_7_gram65 : Tree 12 := .split 2 0x81308320 4 8 (-79145591760654) box29512_7_gram66 box29512_7_gram69
private theorem box29512_7_gram65_checked : box29512_7_gram65.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram63_right = true :=
  Tree.checkToFrom_split_eq box29512_7_gram65_run box29512_7_gram65_left_eq box29512_7_gram65_right_eq box29512_7_gram66_checked box29512_7_gram69_checked

def box29512_7_gram63 : Tree 12 := .split 0 0x0 0 8 (184092476015230) box29512_7_gram64 box29512_7_gram65
private theorem box29512_7_gram63_checked : box29512_7_gram63.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram43_right = true :=
  Tree.checkToFrom_split_eq box29512_7_gram63_run box29512_7_gram63_left_eq box29512_7_gram63_right_eq box29512_7_gram64_checked box29512_7_gram65_checked

def box29512_7_gram43 : Tree 12 := .split 0 0x0 4 8 (-90745389818229) box29512_7_gram44 box29512_7_gram63
private theorem box29512_7_gram43_checked : box29512_7_gram43.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram35_right = true :=
  Tree.checkToFrom_split_eq box29512_7_gram43_run box29512_7_gram43_left_eq box29512_7_gram43_right_eq box29512_7_gram44_checked box29512_7_gram63_checked

def box29512_7_gram35 : Tree 12 := .split 0 0x0 0 8 (161441581636485) box29512_7_gram36 box29512_7_gram43
private theorem box29512_7_gram35_checked : box29512_7_gram35.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram34_left = true :=
  Tree.checkToFrom_split_eq box29512_7_gram35_run box29512_7_gram35_left_eq box29512_7_gram35_right_eq box29512_7_gram36_checked box29512_7_gram43_checked

private theorem box29512_7_gram70_run : box29512_7_gram34_right.bind (run row29512Orientation.signs 0 0x0) = box29512_7_gram34_right :=
  run_from_zero row29512Orientation.signs 0 box29512_7_gram34_right

private def box29512_7_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram34_right 0 0 0 8 (161441581636485) false).map Grid.toRows)
private def box29512_7_gram70_left : Option (Grid 12) := box29512_7_gram70_leftRows.map Grid.ofRows
private theorem box29512_7_gram70_left_eq : splitChild? row29512Orientation.signs box29512_7_gram34_right 0 0 0 8 (161441581636485) false = box29512_7_gram70_left := by decide +kernel

private def box29512_7_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram34_right 0 0 0 8 (161441581636485) true).map Grid.toRows)
private def box29512_7_gram70_right : Option (Grid 12) := box29512_7_gram70_rightRows.map Grid.ofRows
private theorem box29512_7_gram70_right_eq : splitChild? row29512Orientation.signs box29512_7_gram34_right 0 0 0 8 (161441581636485) true = box29512_7_gram70_right := by decide +kernel

private def box29512_7_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram70_left.bind (run row29512Orientation.signs 3 0x847242808740))).map Grid.toRows)
private def box29512_7_gram71_run0 : Option (Grid 12) := box29512_7_gram71_run0Rows.map Grid.ofRows
private theorem box29512_7_gram71_run0_eq : (box29512_7_gram70_left.bind (run row29512Orientation.signs 3 0x847242808740)) = box29512_7_gram71_run0 := by decide +kernel

private theorem box29512_7_gram71_run : box29512_7_gram70_left.bind (run row29512Orientation.signs 3 0x847242808740) = box29512_7_gram71_run0 :=
  box29512_7_gram71_run0_eq

def box29512_7_gram71 : Tree 12 := .close 3 0x847242808740
private theorem box29512_7_gram71_checked : box29512_7_gram71.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram70_left = true :=
  Tree.checkToFrom_close_eq box29512_7_gram71_run (by decide +kernel)

private theorem box29512_7_gram72_run : box29512_7_gram70_right.bind (run row29512Orientation.signs 0 0x0) = box29512_7_gram70_right :=
  run_from_zero row29512Orientation.signs 0 box29512_7_gram70_right

private def box29512_7_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram70_right 0 0 4 8 (-44346197587930) false).map Grid.toRows)
private def box29512_7_gram72_left : Option (Grid 12) := box29512_7_gram72_leftRows.map Grid.ofRows
private theorem box29512_7_gram72_left_eq : splitChild? row29512Orientation.signs box29512_7_gram70_right 0 0 4 8 (-44346197587930) false = box29512_7_gram72_left := by decide +kernel

private def box29512_7_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram70_right 0 0 4 8 (-44346197587930) true).map Grid.toRows)
private def box29512_7_gram72_right : Option (Grid 12) := box29512_7_gram72_rightRows.map Grid.ofRows
private theorem box29512_7_gram72_right_eq : splitChild? row29512Orientation.signs box29512_7_gram70_right 0 0 4 8 (-44346197587930) true = box29512_7_gram72_right := by decide +kernel

private theorem box29512_7_gram73_run : box29512_7_gram72_left.bind (run row29512Orientation.signs 0 0x0) = box29512_7_gram72_left :=
  run_from_zero row29512Orientation.signs 0 box29512_7_gram72_left

private def box29512_7_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram72_left 0 0 0 8 (184092476015230) false).map Grid.toRows)
private def box29512_7_gram73_left : Option (Grid 12) := box29512_7_gram73_leftRows.map Grid.ofRows
private theorem box29512_7_gram73_left_eq : splitChild? row29512Orientation.signs box29512_7_gram72_left 0 0 0 8 (184092476015230) false = box29512_7_gram73_left := by decide +kernel

private def box29512_7_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram72_left 0 0 0 8 (184092476015230) true).map Grid.toRows)
private def box29512_7_gram73_right : Option (Grid 12) := box29512_7_gram73_rightRows.map Grid.ofRows
private theorem box29512_7_gram73_right_eq : splitChild? row29512Orientation.signs box29512_7_gram72_left 0 0 0 8 (184092476015230) true = box29512_7_gram73_right := by decide +kernel

private def box29512_7_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram73_left.bind (run row29512Orientation.signs 32 0x8672876287a186a17681a651a740a140814081a7a08761a5a165a184a653638163808470a740a18761876087a7847184a084708483747682a08287406320a2848742428081408130))).map Grid.toRows)
private def box29512_7_gram74_run0 : Option (Grid 12) := box29512_7_gram74_run0Rows.map Grid.ofRows
private theorem box29512_7_gram74_run0_eq : (box29512_7_gram73_left.bind (run row29512Orientation.signs 32 0x8672876287a186a17681a651a740a140814081a7a08761a5a165a184a653638163808470a740a18761876087a7847184a084708483747682a08287406320a2848742428081408130)) = box29512_7_gram74_run0 := by decide +kernel

private def box29512_7_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram74_run0.bind (run row29512Orientation.signs 4 0x8672876287a186a1))).map Grid.toRows)
private def box29512_7_gram74_run32 : Option (Grid 12) := box29512_7_gram74_run32Rows.map Grid.ofRows
private theorem box29512_7_gram74_run32_eq : (box29512_7_gram74_run0.bind (run row29512Orientation.signs 4 0x8672876287a186a1)) = box29512_7_gram74_run32 := by decide +kernel

private theorem box29512_7_gram74_run : box29512_7_gram73_left.bind (run row29512Orientation.signs 36 0x8672876287a186a17681a651a740a140814081a7a08761a5a165a184a653638163808470a740a18761876087a7847184a084708483747682a08287406320a2848742428081408130) = box29512_7_gram74_run32 :=
  run_from_eq row29512Orientation.signs 32 4 0x8672876287a186a17681a651a740a140814081a7a08761a5a165a184a653638163808470a740a18761876087a7847184a084708483747682a08287406320a2848742428081408130 box29512_7_gram74_run0_eq (box29512_7_gram74_run32_eq)

def box29512_7_gram74 : Tree 12 := .close 36 0x8672876287a186a17681a651a740a140814081a7a08761a5a165a184a653638163808470a740a18761876087a7847184a084708483747682a08287406320a2848742428081408130
private theorem box29512_7_gram74_checked : box29512_7_gram74.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram73_left = true :=
  Tree.checkToFrom_close_eq box29512_7_gram74_run (by decide +kernel)

private def box29512_7_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram73_right.bind (run row29512Orientation.signs 4 0x8742428081308320))).map Grid.toRows)
private def box29512_7_gram75_run0 : Option (Grid 12) := box29512_7_gram75_run0Rows.map Grid.ofRows
private theorem box29512_7_gram75_run0_eq : (box29512_7_gram73_right.bind (run row29512Orientation.signs 4 0x8742428081308320)) = box29512_7_gram75_run0 := by decide +kernel

private theorem box29512_7_gram75_run : box29512_7_gram73_right.bind (run row29512Orientation.signs 4 0x8742428081308320) = box29512_7_gram75_run0 :=
  box29512_7_gram75_run0_eq

private def box29512_7_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram75_run0 0 0 4 8 (-55945995645505) false).map Grid.toRows)
private def box29512_7_gram75_left : Option (Grid 12) := box29512_7_gram75_leftRows.map Grid.ofRows
private theorem box29512_7_gram75_left_eq : splitChild? row29512Orientation.signs box29512_7_gram75_run0 0 0 4 8 (-55945995645505) false = box29512_7_gram75_left := by decide +kernel

private def box29512_7_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram75_run0 0 0 4 8 (-55945995645505) true).map Grid.toRows)
private def box29512_7_gram75_right : Option (Grid 12) := box29512_7_gram75_rightRows.map Grid.ofRows
private theorem box29512_7_gram75_right_eq : splitChild? row29512Orientation.signs box29512_7_gram75_run0 0 0 4 8 (-55945995645505) true = box29512_7_gram75_right := by decide +kernel

private def box29512_7_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram75_left.bind (run row29512Orientation.signs 14 0x76b996b797b69681768161a5a1849781a187a685a784718487408140))).map Grid.toRows)
private def box29512_7_gram76_run0 : Option (Grid 12) := box29512_7_gram76_run0Rows.map Grid.ofRows
private theorem box29512_7_gram76_run0_eq : (box29512_7_gram75_left.bind (run row29512Orientation.signs 14 0x76b996b797b69681768161a5a1849781a187a685a784718487408140)) = box29512_7_gram76_run0 := by decide +kernel

private theorem box29512_7_gram76_run : box29512_7_gram75_left.bind (run row29512Orientation.signs 14 0x76b996b797b69681768161a5a1849781a187a685a784718487408140) = box29512_7_gram76_run0 :=
  box29512_7_gram76_run0_eq

def box29512_7_gram76 : Tree 12 := .close 14 0x76b996b797b69681768161a5a1849781a187a685a784718487408140
private theorem box29512_7_gram76_checked : box29512_7_gram76.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram75_left = true :=
  Tree.checkToFrom_close_eq box29512_7_gram76_run (by decide +kernel)

private def box29512_7_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram75_right.bind (run row29512Orientation.signs 16 0x918797b69681768196b761a5a165a1849781a1876187a7847184768287408140))).map Grid.toRows)
private def box29512_7_gram77_run0 : Option (Grid 12) := box29512_7_gram77_run0Rows.map Grid.ofRows
private theorem box29512_7_gram77_run0_eq : (box29512_7_gram75_right.bind (run row29512Orientation.signs 16 0x918797b69681768196b761a5a165a1849781a1876187a7847184768287408140)) = box29512_7_gram77_run0 := by decide +kernel

private theorem box29512_7_gram77_run : box29512_7_gram75_right.bind (run row29512Orientation.signs 16 0x918797b69681768196b761a5a165a1849781a1876187a7847184768287408140) = box29512_7_gram77_run0 :=
  box29512_7_gram77_run0_eq

def box29512_7_gram77 : Tree 12 := .close 16 0x918797b69681768196b761a5a165a1849781a1876187a7847184768287408140
private theorem box29512_7_gram77_checked : box29512_7_gram77.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram75_right = true :=
  Tree.checkToFrom_close_eq box29512_7_gram77_run (by decide +kernel)

def box29512_7_gram75 : Tree 12 := .split 4 0x8742428081308320 4 8 (-55945995645505) box29512_7_gram76 box29512_7_gram77
private theorem box29512_7_gram75_checked : box29512_7_gram75.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram73_right = true :=
  Tree.checkToFrom_split_eq box29512_7_gram75_run box29512_7_gram75_left_eq box29512_7_gram75_right_eq box29512_7_gram76_checked box29512_7_gram77_checked

def box29512_7_gram73 : Tree 12 := .split 0 0x0 0 8 (184092476015230) box29512_7_gram74 box29512_7_gram75
private theorem box29512_7_gram73_checked : box29512_7_gram73.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram72_left = true :=
  Tree.checkToFrom_split_eq box29512_7_gram73_run box29512_7_gram73_left_eq box29512_7_gram73_right_eq box29512_7_gram74_checked box29512_7_gram75_checked

private def box29512_7_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram72_right.bind (run row29512Orientation.signs 32 0x94b6b48696b486b49684947397b1b891b871b47073408140b197b165b0947184b06490839473b1436482b0726072b53291329781948192815321427081702170b497b3976487b276718470848374327452a394739132978194819281328084704270817021707340814071407620a287428761872187708460848374807476828470874087a4a3746481a7406184a074a0828140813064a8a784a2848374648287424280))).map Grid.toRows)
private def box29512_7_gram78_run0 : Option (Grid 12) := box29512_7_gram78_run0Rows.map Grid.ofRows
private theorem box29512_7_gram78_run0_eq : (box29512_7_gram72_right.bind (run row29512Orientation.signs 32 0x94b6b48696b486b49684947397b1b891b871b47073408140b197b165b0947184b06490839473b1436482b0726072b53291329781948192815321427081702170b497b3976487b276718470848374327452a394739132978194819281328084704270817021707340814071407620a287428761872187708460848374807476828470874087a4a3746481a7406184a074a0828140813064a8a784a2848374648287424280)) = box29512_7_gram78_run0 := by decide +kernel

private def box29512_7_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram78_run0.bind (run row29512Orientation.signs 32 0x94b6b48696b486b49684947397b1b891b871b47073408140b197b165b0947184b06490839473b1436482b0726072b53291329781948192815321427081702170b497b3976487b276718470848374327452a3947391329781948192813280847042708170))).map Grid.toRows)
private def box29512_7_gram78_run32 : Option (Grid 12) := box29512_7_gram78_run32Rows.map Grid.ofRows
private theorem box29512_7_gram78_run32_eq : (box29512_7_gram78_run0.bind (run row29512Orientation.signs 32 0x94b6b48696b486b49684947397b1b891b871b47073408140b197b165b0947184b06490839473b1436482b0726072b53291329781948192815321427081702170b497b3976487b276718470848374327452a3947391329781948192813280847042708170)) = box29512_7_gram78_run32 := by decide +kernel

private def box29512_7_gram78_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram78_run32.bind (run row29512Orientation.signs 18 0x94b6b48696b486b49684947397b1b891b871b47073408140b197b165b0947184b0649083))).map Grid.toRows)
private def box29512_7_gram78_run64 : Option (Grid 12) := box29512_7_gram78_run64Rows.map Grid.ofRows
private theorem box29512_7_gram78_run64_eq : (box29512_7_gram78_run32.bind (run row29512Orientation.signs 18 0x94b6b48696b486b49684947397b1b891b871b47073408140b197b165b0947184b0649083)) = box29512_7_gram78_run64 := by decide +kernel

private theorem box29512_7_gram78_run : box29512_7_gram72_right.bind (run row29512Orientation.signs 82 0x94b6b48696b486b49684947397b1b891b871b47073408140b197b165b0947184b06490839473b1436482b0726072b53291329781948192815321427081702170b497b3976487b276718470848374327452a394739132978194819281328084704270817021707340814071407620a287428761872187708460848374807476828470874087a4a3746481a7406184a074a0828140813064a8a784a2848374648287424280) = box29512_7_gram78_run64 :=
  run_from_eq row29512Orientation.signs 32 50 0x94b6b48696b486b49684947397b1b891b871b47073408140b197b165b0947184b06490839473b1436482b0726072b53291329781948192815321427081702170b497b3976487b276718470848374327452a394739132978194819281328084704270817021707340814071407620a287428761872187708460848374807476828470874087a4a3746481a7406184a074a0828140813064a8a784a2848374648287424280 box29512_7_gram78_run0_eq (run_from_eq row29512Orientation.signs 32 18 0x94b6b48696b486b49684947397b1b891b871b47073408140b197b165b0947184b06490839473b1436482b0726072b53291329781948192815321427081702170b497b3976487b276718470848374327452a3947391329781948192813280847042708170 box29512_7_gram78_run32_eq (box29512_7_gram78_run64_eq))

def box29512_7_gram78 : Tree 12 := .close 82 0x94b6b48696b486b49684947397b1b891b871b47073408140b197b165b0947184b06490839473b1436482b0726072b53291329781948192815321427081702170b497b3976487b276718470848374327452a394739132978194819281328084704270817021707340814071407620a287428761872187708460848374807476828470874087a4a3746481a7406184a074a0828140813064a8a784a2848374648287424280
private theorem box29512_7_gram78_checked : box29512_7_gram78.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram72_right = true :=
  Tree.checkToFrom_close_eq box29512_7_gram78_run (by decide +kernel)

def box29512_7_gram72 : Tree 12 := .split 0 0x0 4 8 (-44346197587930) box29512_7_gram73 box29512_7_gram78
private theorem box29512_7_gram72_checked : box29512_7_gram72.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram70_right = true :=
  Tree.checkToFrom_split_eq box29512_7_gram72_run box29512_7_gram72_left_eq box29512_7_gram72_right_eq box29512_7_gram73_checked box29512_7_gram78_checked

def box29512_7_gram70 : Tree 12 := .split 0 0x0 0 8 (161441581636485) box29512_7_gram71 box29512_7_gram72
private theorem box29512_7_gram70_checked : box29512_7_gram70.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram34_right = true :=
  Tree.checkToFrom_split_eq box29512_7_gram70_run box29512_7_gram70_left_eq box29512_7_gram70_right_eq box29512_7_gram71_checked box29512_7_gram72_checked

def box29512_7_gram34 : Tree 12 := .split 0 0x0 4 8 (-67545793703079) box29512_7_gram35 box29512_7_gram70
private theorem box29512_7_gram34_checked : box29512_7_gram34.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram32_right = true :=
  Tree.checkToFrom_split_eq box29512_7_gram34_run box29512_7_gram34_left_eq box29512_7_gram34_right_eq box29512_7_gram35_checked box29512_7_gram70_checked

def box29512_7_gram32 : Tree 12 := .split 0 0x0 0 8 (116139792878994) box29512_7_gram33 box29512_7_gram34
theorem box29512_7_gram32_checked : box29512_7_gram32.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box29512_7_gram32_run box29512_7_gram32_left_eq box29512_7_gram32_right_eq box29512_7_gram33_checked box29512_7_gram34_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
