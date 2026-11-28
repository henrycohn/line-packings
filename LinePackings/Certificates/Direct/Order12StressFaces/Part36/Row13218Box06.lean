module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13218Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13218Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13218 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13218_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13218Pattern row13218Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box13218_6_start : Option (Grid 12) := box13218_6_startRows.map Grid.ofRows
private theorem box13218_6_start_eq : (some (angleStart row13218Pattern row13218Cuts (206004498580110, 206373934487043))) = box13218_6_start := by decide +kernel

private def box13218_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_6_start.bind (run row13218Orientation.signs 8 0x849621303260b29564a37263a0636592))).map Grid.toRows)
private def box13218_6_gram0_run0 : Option (Grid 12) := box13218_6_gram0_run0Rows.map Grid.ofRows
private theorem box13218_6_gram0_run0_eq : (box13218_6_start.bind (run row13218Orientation.signs 8 0x849621303260b29564a37263a0636592)) = box13218_6_gram0_run0 := by decide +kernel

private theorem box13218_6_gram0_run : box13218_6_start.bind (run row13218Orientation.signs 8 0x849621303260b29564a37263a0636592) = box13218_6_gram0_run0 :=
  box13218_6_gram0_run0_eq

private def box13218_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_6_gram0_run0 0 0 1 8 (115447380884958) false).map Grid.toRows)
private def box13218_6_gram0_left : Option (Grid 12) := box13218_6_gram0_leftRows.map Grid.ofRows
private theorem box13218_6_gram0_left_eq : splitChild? row13218Orientation.signs box13218_6_gram0_run0 0 0 1 8 (115447380884958) false = box13218_6_gram0_left := by decide +kernel

private def box13218_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_6_gram0_run0 0 0 1 8 (115447380884958) true).map Grid.toRows)
private def box13218_6_gram0_right : Option (Grid 12) := box13218_6_gram0_rightRows.map Grid.ofRows
private theorem box13218_6_gram0_right_eq : splitChild? row13218Orientation.signs box13218_6_gram0_run0 0 0 1 8 (115447380884958) true = box13218_6_gram0_right := by decide +kernel

private theorem box13218_6_gram1_run : box13218_6_gram0_left.bind (run row13218Orientation.signs 0 0x0) = box13218_6_gram0_left :=
  run_from_zero row13218Orientation.signs 0 box13218_6_gram0_left

private def box13218_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_6_gram0_left 0 0 1 9 (135288904195386) false).map Grid.toRows)
private def box13218_6_gram1_left : Option (Grid 12) := box13218_6_gram1_leftRows.map Grid.ofRows
private theorem box13218_6_gram1_left_eq : splitChild? row13218Orientation.signs box13218_6_gram0_left 0 0 1 9 (135288904195386) false = box13218_6_gram1_left := by decide +kernel

private def box13218_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_6_gram0_left 0 0 1 9 (135288904195386) true).map Grid.toRows)
private def box13218_6_gram1_right : Option (Grid 12) := box13218_6_gram1_rightRows.map Grid.ofRows
private theorem box13218_6_gram1_right_eq : splitChild? row13218Orientation.signs box13218_6_gram0_left 0 0 1 9 (135288904195386) true = box13218_6_gram1_right := by decide +kernel

private def box13218_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_6_gram1_left.bind (run row13218Orientation.signs 3 0x312021b9b192))).map Grid.toRows)
private def box13218_6_gram2_run0 : Option (Grid 12) := box13218_6_gram2_run0Rows.map Grid.ofRows
private theorem box13218_6_gram2_run0_eq : (box13218_6_gram1_left.bind (run row13218Orientation.signs 3 0x312021b9b192)) = box13218_6_gram2_run0 := by decide +kernel

private theorem box13218_6_gram2_run : box13218_6_gram1_left.bind (run row13218Orientation.signs 3 0x312021b9b192) = box13218_6_gram2_run0 :=
  box13218_6_gram2_run0_eq

def box13218_6_gram2 : Tree 12 := .close 3 0x312021b9b192
private theorem box13218_6_gram2_checked : box13218_6_gram2.checkToFrom row13218Orientation.signs (fun _ => false) box13218_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box13218_6_gram2_run (by decide +kernel)

private theorem box13218_6_gram3_run : box13218_6_gram1_right.bind (run row13218Orientation.signs 0 0x0) = box13218_6_gram1_right :=
  run_from_zero row13218Orientation.signs 0 box13218_6_gram1_right

private def box13218_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_6_gram1_right 0 0 1 8 (69984104083915) false).map Grid.toRows)
private def box13218_6_gram3_left : Option (Grid 12) := box13218_6_gram3_leftRows.map Grid.ofRows
private theorem box13218_6_gram3_left_eq : splitChild? row13218Orientation.signs box13218_6_gram1_right 0 0 1 8 (69984104083915) false = box13218_6_gram3_left := by decide +kernel

private def box13218_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_6_gram1_right 0 0 1 8 (69984104083915) true).map Grid.toRows)
private def box13218_6_gram3_right : Option (Grid 12) := box13218_6_gram3_rightRows.map Grid.ofRows
private theorem box13218_6_gram3_right_eq : splitChild? row13218Orientation.signs box13218_6_gram1_right 0 0 1 8 (69984104083915) true = box13218_6_gram3_right := by decide +kernel

private def box13218_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_6_gram3_left.bind (run row13218Orientation.signs 12 0x918484314310403143104031431040316183a38193814381))).map Grid.toRows)
private def box13218_6_gram4_run0 : Option (Grid 12) := box13218_6_gram4_run0Rows.map Grid.ofRows
private theorem box13218_6_gram4_run0_eq : (box13218_6_gram3_left.bind (run row13218Orientation.signs 12 0x918484314310403143104031431040316183a38193814381)) = box13218_6_gram4_run0 := by decide +kernel

private theorem box13218_6_gram4_run : box13218_6_gram3_left.bind (run row13218Orientation.signs 12 0x918484314310403143104031431040316183a38193814381) = box13218_6_gram4_run0 :=
  box13218_6_gram4_run0_eq

private def box13218_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_6_gram4_run0 0 0 1 9 (168022116314643) false).map Grid.toRows)
private def box13218_6_gram4_left : Option (Grid 12) := box13218_6_gram4_leftRows.map Grid.ofRows
private theorem box13218_6_gram4_left_eq : splitChild? row13218Orientation.signs box13218_6_gram4_run0 0 0 1 9 (168022116314643) false = box13218_6_gram4_left := by decide +kernel

private def box13218_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_6_gram4_run0 0 0 1 9 (168022116314643) true).map Grid.toRows)
private def box13218_6_gram4_right : Option (Grid 12) := box13218_6_gram4_rightRows.map Grid.ofRows
private theorem box13218_6_gram4_right_eq : splitChild? row13218Orientation.signs box13218_6_gram4_run0 0 0 1 9 (168022116314643) true = box13218_6_gram4_right := by decide +kernel

private def box13218_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_6_gram4_left.bind (run row13218Orientation.signs 13 0xa261a23121306120321021b961986098a194b1926032a9819031))).map Grid.toRows)
private def box13218_6_gram5_run0 : Option (Grid 12) := box13218_6_gram5_run0Rows.map Grid.ofRows
private theorem box13218_6_gram5_run0_eq : (box13218_6_gram4_left.bind (run row13218Orientation.signs 13 0xa261a23121306120321021b961986098a194b1926032a9819031)) = box13218_6_gram5_run0 := by decide +kernel

private theorem box13218_6_gram5_run : box13218_6_gram4_left.bind (run row13218Orientation.signs 13 0xa261a23121306120321021b961986098a194b1926032a9819031) = box13218_6_gram5_run0 :=
  box13218_6_gram5_run0_eq

def box13218_6_gram5 : Tree 12 := .close 13 0xa261a23121306120321021b961986098a194b1926032a9819031
private theorem box13218_6_gram5_checked : box13218_6_gram5.checkToFrom row13218Orientation.signs (fun _ => false) box13218_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box13218_6_gram5_run (by decide +kernel)

private def box13218_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_6_gram4_right.bind (run row13218Orientation.signs 26 0x31202176726376a13260613072b96098a18497838073876360327081873190318490326063986098918460328491938190819031))).map Grid.toRows)
private def box13218_6_gram6_run0 : Option (Grid 12) := box13218_6_gram6_run0Rows.map Grid.ofRows
private theorem box13218_6_gram6_run0_eq : (box13218_6_gram4_right.bind (run row13218Orientation.signs 26 0x31202176726376a13260613072b96098a18497838073876360327081873190318490326063986098918460328491938190819031)) = box13218_6_gram6_run0 := by decide +kernel

private theorem box13218_6_gram6_run : box13218_6_gram4_right.bind (run row13218Orientation.signs 26 0x31202176726376a13260613072b96098a18497838073876360327081873190318490326063986098918460328491938190819031) = box13218_6_gram6_run0 :=
  box13218_6_gram6_run0_eq

def box13218_6_gram6 : Tree 12 := .close 26 0x31202176726376a13260613072b96098a18497838073876360327081873190318490326063986098918460328491938190819031
private theorem box13218_6_gram6_checked : box13218_6_gram6.checkToFrom row13218Orientation.signs (fun _ => false) box13218_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box13218_6_gram6_run (by decide +kernel)

def box13218_6_gram4 : Tree 12 := .split 12 0x918484314310403143104031431040316183a38193814381 1 9 (168022116314643) box13218_6_gram5 box13218_6_gram6
private theorem box13218_6_gram4_checked : box13218_6_gram4.checkToFrom row13218Orientation.signs (fun _ => false) box13218_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box13218_6_gram4_run box13218_6_gram4_left_eq box13218_6_gram4_right_eq box13218_6_gram5_checked box13218_6_gram6_checked

private def box13218_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_6_gram3_right.bind (run row13218Orientation.signs 8 0x213032606032603161a8619893818031))).map Grid.toRows)
private def box13218_6_gram7_run0 : Option (Grid 12) := box13218_6_gram7_run0Rows.map Grid.ofRows
private theorem box13218_6_gram7_run0_eq : (box13218_6_gram3_right.bind (run row13218Orientation.signs 8 0x213032606032603161a8619893818031)) = box13218_6_gram7_run0 := by decide +kernel

private theorem box13218_6_gram7_run : box13218_6_gram3_right.bind (run row13218Orientation.signs 8 0x213032606032603161a8619893818031) = box13218_6_gram7_run0 :=
  box13218_6_gram7_run0_eq

private def box13218_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_6_gram7_run0 0 0 1 9 (170831419341214) false).map Grid.toRows)
private def box13218_6_gram7_left : Option (Grid 12) := box13218_6_gram7_leftRows.map Grid.ofRows
private theorem box13218_6_gram7_left_eq : splitChild? row13218Orientation.signs box13218_6_gram7_run0 0 0 1 9 (170831419341214) false = box13218_6_gram7_left := by decide +kernel

private def box13218_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_6_gram7_run0 0 0 1 9 (170831419341214) true).map Grid.toRows)
private def box13218_6_gram7_right : Option (Grid 12) := box13218_6_gram7_rightRows.map Grid.ofRows
private theorem box13218_6_gram7_right_eq : splitChild? row13218Orientation.signs box13218_6_gram7_run0 0 0 1 9 (170831419341214) true = box13218_6_gram7_right := by decide +kernel

private def box13218_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_6_gram7_left.bind (run row13218Orientation.signs 12 0x60323261603121306120321021b961986098b19290819031))).map Grid.toRows)
private def box13218_6_gram8_run0 : Option (Grid 12) := box13218_6_gram8_run0Rows.map Grid.ofRows
private theorem box13218_6_gram8_run0_eq : (box13218_6_gram7_left.bind (run row13218Orientation.signs 12 0x60323261603121306120321021b961986098b19290819031)) = box13218_6_gram8_run0 := by decide +kernel

private theorem box13218_6_gram8_run : box13218_6_gram7_left.bind (run row13218Orientation.signs 12 0x60323261603121306120321021b961986098b19290819031) = box13218_6_gram8_run0 :=
  box13218_6_gram8_run0_eq

def box13218_6_gram8 : Tree 12 := .close 12 0x60323261603121306120321021b961986098b19290819031
private theorem box13218_6_gram8_checked : box13218_6_gram8.checkToFrom row13218Orientation.signs (fun _ => false) box13218_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box13218_6_gram8_run (by decide +kernel)

private def box13218_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_6_gram7_right.bind (run row13218Orientation.signs 12 0x603284902130609840819031326060988491938190819031))).map Grid.toRows)
private def box13218_6_gram9_run0 : Option (Grid 12) := box13218_6_gram9_run0Rows.map Grid.ofRows
private theorem box13218_6_gram9_run0_eq : (box13218_6_gram7_right.bind (run row13218Orientation.signs 12 0x603284902130609840819031326060988491938190819031)) = box13218_6_gram9_run0 := by decide +kernel

private theorem box13218_6_gram9_run : box13218_6_gram7_right.bind (run row13218Orientation.signs 12 0x603284902130609840819031326060988491938190819031) = box13218_6_gram9_run0 :=
  box13218_6_gram9_run0_eq

private def box13218_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_6_gram9_run0 0 0 1 8 (92715742484436) false).map Grid.toRows)
private def box13218_6_gram9_left : Option (Grid 12) := box13218_6_gram9_leftRows.map Grid.ofRows
private theorem box13218_6_gram9_left_eq : splitChild? row13218Orientation.signs box13218_6_gram9_run0 0 0 1 8 (92715742484436) false = box13218_6_gram9_left := by decide +kernel

private def box13218_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_6_gram9_run0 0 0 1 8 (92715742484436) true).map Grid.toRows)
private def box13218_6_gram9_right : Option (Grid 12) := box13218_6_gram9_rightRows.map Grid.ofRows
private theorem box13218_6_gram9_right_eq : splitChild? row13218Orientation.signs box13218_6_gram9_run0 0 0 1 8 (92715742484436) true = box13218_6_gram9_right := by decide +kernel

private def box13218_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_6_gram9_left.bind (run row13218Orientation.signs 23 0x326121306120321021a6a184603284906180a2603260a2306320619860989086a0848491a381a081908140818031))).map Grid.toRows)
private def box13218_6_gram10_run0 : Option (Grid 12) := box13218_6_gram10_run0Rows.map Grid.ofRows
private theorem box13218_6_gram10_run0_eq : (box13218_6_gram9_left.bind (run row13218Orientation.signs 23 0x326121306120321021a6a184603284906180a2603260a2306320619860989086a0848491a381a081908140818031)) = box13218_6_gram10_run0 := by decide +kernel

private theorem box13218_6_gram10_run : box13218_6_gram9_left.bind (run row13218Orientation.signs 23 0x326121306120321021a6a184603284906180a2603260a2306320619860989086a0848491a381a081908140818031) = box13218_6_gram10_run0 :=
  box13218_6_gram10_run0_eq

def box13218_6_gram10 : Tree 12 := .close 23 0x326121306120321021a6a184603284906180a2603260a2306320619860989086a0848491a381a081908140818031
private theorem box13218_6_gram10_checked : box13218_6_gram10.checkToFrom row13218Orientation.signs (fun _ => false) box13218_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box13218_6_gram10_run (by decide +kernel)

private def box13218_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_6_gram9_right.bind (run row13218Orientation.signs 8 0x31606130632061986098908690818031))).map Grid.toRows)
private def box13218_6_gram11_run0 : Option (Grid 12) := box13218_6_gram11_run0Rows.map Grid.ofRows
private theorem box13218_6_gram11_run0_eq : (box13218_6_gram9_right.bind (run row13218Orientation.signs 8 0x31606130632061986098908690818031)) = box13218_6_gram11_run0 := by decide +kernel

private theorem box13218_6_gram11_run : box13218_6_gram9_right.bind (run row13218Orientation.signs 8 0x31606130632061986098908690818031) = box13218_6_gram11_run0 :=
  box13218_6_gram11_run0_eq

def box13218_6_gram11 : Tree 12 := .close 8 0x31606130632061986098908690818031
private theorem box13218_6_gram11_checked : box13218_6_gram11.checkToFrom row13218Orientation.signs (fun _ => false) box13218_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box13218_6_gram11_run (by decide +kernel)

def box13218_6_gram9 : Tree 12 := .split 12 0x603284902130609840819031326060988491938190819031 1 8 (92715742484436) box13218_6_gram10 box13218_6_gram11
private theorem box13218_6_gram9_checked : box13218_6_gram9.checkToFrom row13218Orientation.signs (fun _ => false) box13218_6_gram7_right = true :=
  Tree.checkToFrom_split_eq box13218_6_gram9_run box13218_6_gram9_left_eq box13218_6_gram9_right_eq box13218_6_gram10_checked box13218_6_gram11_checked

def box13218_6_gram7 : Tree 12 := .split 8 0x213032606032603161a8619893818031 1 9 (170831419341214) box13218_6_gram8 box13218_6_gram9
private theorem box13218_6_gram7_checked : box13218_6_gram7.checkToFrom row13218Orientation.signs (fun _ => false) box13218_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box13218_6_gram7_run box13218_6_gram7_left_eq box13218_6_gram7_right_eq box13218_6_gram8_checked box13218_6_gram9_checked

def box13218_6_gram3 : Tree 12 := .split 0 0x0 1 8 (69984104083915) box13218_6_gram4 box13218_6_gram7
private theorem box13218_6_gram3_checked : box13218_6_gram3.checkToFrom row13218Orientation.signs (fun _ => false) box13218_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box13218_6_gram3_run box13218_6_gram3_left_eq box13218_6_gram3_right_eq box13218_6_gram4_checked box13218_6_gram7_checked

def box13218_6_gram1 : Tree 12 := .split 0 0x0 1 9 (135288904195386) box13218_6_gram2 box13218_6_gram3
private theorem box13218_6_gram1_checked : box13218_6_gram1.checkToFrom row13218Orientation.signs (fun _ => false) box13218_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box13218_6_gram1_run box13218_6_gram1_left_eq box13218_6_gram1_right_eq box13218_6_gram2_checked box13218_6_gram3_checked

private theorem box13218_6_gram12_run : box13218_6_gram0_right.bind (run row13218Orientation.signs 0 0x0) = box13218_6_gram0_right :=
  run_from_zero row13218Orientation.signs 0 box13218_6_gram0_right

private def box13218_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_6_gram0_right 0 0 1 9 (135288904195386) false).map Grid.toRows)
private def box13218_6_gram12_left : Option (Grid 12) := box13218_6_gram12_leftRows.map Grid.ofRows
private theorem box13218_6_gram12_left_eq : splitChild? row13218Orientation.signs box13218_6_gram0_right 0 0 1 9 (135288904195386) false = box13218_6_gram12_left := by decide +kernel

private def box13218_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_6_gram0_right 0 0 1 9 (135288904195386) true).map Grid.toRows)
private def box13218_6_gram12_right : Option (Grid 12) := box13218_6_gram12_rightRows.map Grid.ofRows
private theorem box13218_6_gram12_right_eq : splitChild? row13218Orientation.signs box13218_6_gram0_right 0 0 1 9 (135288904195386) true = box13218_6_gram12_right := by decide +kernel

private def box13218_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_6_gram12_left.bind (run row13218Orientation.signs 3 0x312021b9b192))).map Grid.toRows)
private def box13218_6_gram13_run0 : Option (Grid 12) := box13218_6_gram13_run0Rows.map Grid.ofRows
private theorem box13218_6_gram13_run0_eq : (box13218_6_gram12_left.bind (run row13218Orientation.signs 3 0x312021b9b192)) = box13218_6_gram13_run0 := by decide +kernel

private theorem box13218_6_gram13_run : box13218_6_gram12_left.bind (run row13218Orientation.signs 3 0x312021b9b192) = box13218_6_gram13_run0 :=
  box13218_6_gram13_run0_eq

def box13218_6_gram13 : Tree 12 := .close 3 0x312021b9b192
private theorem box13218_6_gram13_checked : box13218_6_gram13.checkToFrom row13218Orientation.signs (fun _ => false) box13218_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box13218_6_gram13_run (by decide +kernel)

private theorem box13218_6_gram14_run : box13218_6_gram12_right.bind (run row13218Orientation.signs 0 0x0) = box13218_6_gram12_right :=
  run_from_zero row13218Orientation.signs 0 box13218_6_gram12_right

private def box13218_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_6_gram12_right 0 0 1 8 (160910657686000) false).map Grid.toRows)
private def box13218_6_gram14_left : Option (Grid 12) := box13218_6_gram14_leftRows.map Grid.ofRows
private theorem box13218_6_gram14_left_eq : splitChild? row13218Orientation.signs box13218_6_gram12_right 0 0 1 8 (160910657686000) false = box13218_6_gram14_left := by decide +kernel

private def box13218_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_6_gram12_right 0 0 1 8 (160910657686000) true).map Grid.toRows)
private def box13218_6_gram14_right : Option (Grid 12) := box13218_6_gram14_rightRows.map Grid.ofRows
private theorem box13218_6_gram14_right_eq : splitChild? row13218Orientation.signs box13218_6_gram12_right 0 0 1 8 (160910657686000) true = box13218_6_gram14_right := by decide +kernel

private def box13218_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_6_gram14_left.bind (run row13218Orientation.signs 6 0x213032606032603161a86198))).map Grid.toRows)
private def box13218_6_gram15_run0 : Option (Grid 12) := box13218_6_gram15_run0Rows.map Grid.ofRows
private theorem box13218_6_gram15_run0_eq : (box13218_6_gram14_left.bind (run row13218Orientation.signs 6 0x213032606032603161a86198)) = box13218_6_gram15_run0 := by decide +kernel

private theorem box13218_6_gram15_run : box13218_6_gram14_left.bind (run row13218Orientation.signs 6 0x213032606032603161a86198) = box13218_6_gram15_run0 :=
  box13218_6_gram15_run0_eq

private def box13218_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_6_gram15_run0 0 0 1 9 (170831419341214) false).map Grid.toRows)
private def box13218_6_gram15_left : Option (Grid 12) := box13218_6_gram15_leftRows.map Grid.ofRows
private theorem box13218_6_gram15_left_eq : splitChild? row13218Orientation.signs box13218_6_gram15_run0 0 0 1 9 (170831419341214) false = box13218_6_gram15_left := by decide +kernel

private def box13218_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_6_gram15_run0 0 0 1 9 (170831419341214) true).map Grid.toRows)
private def box13218_6_gram15_right : Option (Grid 12) := box13218_6_gram15_rightRows.map Grid.ofRows
private theorem box13218_6_gram15_right_eq : splitChild? row13218Orientation.signs box13218_6_gram15_run0 0 0 1 9 (170831419341214) true = box13218_6_gram15_right := by decide +kernel

private def box13218_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_6_gram15_left.bind (run row13218Orientation.signs 10 0x326121306120321021b96198b183b392b1929381))).map Grid.toRows)
private def box13218_6_gram16_run0 : Option (Grid 12) := box13218_6_gram16_run0Rows.map Grid.ofRows
private theorem box13218_6_gram16_run0_eq : (box13218_6_gram15_left.bind (run row13218Orientation.signs 10 0x326121306120321021b96198b183b392b1929381)) = box13218_6_gram16_run0 := by decide +kernel

private theorem box13218_6_gram16_run : box13218_6_gram15_left.bind (run row13218Orientation.signs 10 0x326121306120321021b96198b183b392b1929381) = box13218_6_gram16_run0 :=
  box13218_6_gram16_run0_eq

def box13218_6_gram16 : Tree 12 := .close 10 0x326121306120321021b96198b183b392b1929381
private theorem box13218_6_gram16_checked : box13218_6_gram16.checkToFrom row13218Orientation.signs (fun _ => false) box13218_6_gram15_left = true :=
  Tree.checkToFrom_close_eq box13218_6_gram16_run (by decide +kernel)

private def box13218_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_6_gram15_right.bind (run row13218Orientation.signs 12 0x21303260b052603232605092506276a19031603161989341))).map Grid.toRows)
private def box13218_6_gram17_run0 : Option (Grid 12) := box13218_6_gram17_run0Rows.map Grid.ofRows
private theorem box13218_6_gram17_run0_eq : (box13218_6_gram15_right.bind (run row13218Orientation.signs 12 0x21303260b052603232605092506276a19031603161989341)) = box13218_6_gram17_run0 := by decide +kernel

private theorem box13218_6_gram17_run : box13218_6_gram15_right.bind (run row13218Orientation.signs 12 0x21303260b052603232605092506276a19031603161989341) = box13218_6_gram17_run0 :=
  box13218_6_gram17_run0_eq

private def box13218_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_6_gram17_run0 0 0 1 8 (138179019285479) false).map Grid.toRows)
private def box13218_6_gram17_left : Option (Grid 12) := box13218_6_gram17_leftRows.map Grid.ofRows
private theorem box13218_6_gram17_left_eq : splitChild? row13218Orientation.signs box13218_6_gram17_run0 0 0 1 8 (138179019285479) false = box13218_6_gram17_left := by decide +kernel

private def box13218_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_6_gram17_run0 0 0 1 8 (138179019285479) true).map Grid.toRows)
private def box13218_6_gram17_right : Option (Grid 12) := box13218_6_gram17_rightRows.map Grid.ofRows
private theorem box13218_6_gram17_right_eq : splitChild? row13218Orientation.signs box13218_6_gram17_run0 0 0 1 8 (138179019285479) true = box13218_6_gram17_right := by decide +kernel

private def box13218_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_6_gram17_left.bind (run row13218Orientation.signs 7 0x3160632061986098908690818031))).map Grid.toRows)
private def box13218_6_gram18_run0 : Option (Grid 12) := box13218_6_gram18_run0Rows.map Grid.ofRows
private theorem box13218_6_gram18_run0_eq : (box13218_6_gram17_left.bind (run row13218Orientation.signs 7 0x3160632061986098908690818031)) = box13218_6_gram18_run0 := by decide +kernel

private theorem box13218_6_gram18_run : box13218_6_gram17_left.bind (run row13218Orientation.signs 7 0x3160632061986098908690818031) = box13218_6_gram18_run0 :=
  box13218_6_gram18_run0_eq

def box13218_6_gram18 : Tree 12 := .close 7 0x3160632061986098908690818031
private theorem box13218_6_gram18_checked : box13218_6_gram18.checkToFrom row13218Orientation.signs (fun _ => false) box13218_6_gram17_left = true :=
  Tree.checkToFrom_close_eq box13218_6_gram18_run (by decide +kernel)

private def box13218_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_6_gram17_right.bind (run row13218Orientation.signs 28 0xb632b671b36132616321b690b1803260b850613021306320321021b9619860989086b095b1837183b673b392b092509287a1938190818031))).map Grid.toRows)
private def box13218_6_gram19_run0 : Option (Grid 12) := box13218_6_gram19_run0Rows.map Grid.ofRows
private theorem box13218_6_gram19_run0_eq : (box13218_6_gram17_right.bind (run row13218Orientation.signs 28 0xb632b671b36132616321b690b1803260b850613021306320321021b9619860989086b095b1837183b673b392b092509287a1938190818031)) = box13218_6_gram19_run0 := by decide +kernel

private theorem box13218_6_gram19_run : box13218_6_gram17_right.bind (run row13218Orientation.signs 28 0xb632b671b36132616321b690b1803260b850613021306320321021b9619860989086b095b1837183b673b392b092509287a1938190818031) = box13218_6_gram19_run0 :=
  box13218_6_gram19_run0_eq

def box13218_6_gram19 : Tree 12 := .close 28 0xb632b671b36132616321b690b1803260b850613021306320321021b9619860989086b095b1837183b673b392b092509287a1938190818031
private theorem box13218_6_gram19_checked : box13218_6_gram19.checkToFrom row13218Orientation.signs (fun _ => false) box13218_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box13218_6_gram19_run (by decide +kernel)

def box13218_6_gram17 : Tree 12 := .split 12 0x21303260b052603232605092506276a19031603161989341 1 8 (138179019285479) box13218_6_gram18 box13218_6_gram19
private theorem box13218_6_gram17_checked : box13218_6_gram17.checkToFrom row13218Orientation.signs (fun _ => false) box13218_6_gram15_right = true :=
  Tree.checkToFrom_split_eq box13218_6_gram17_run box13218_6_gram17_left_eq box13218_6_gram17_right_eq box13218_6_gram18_checked box13218_6_gram19_checked

def box13218_6_gram15 : Tree 12 := .split 6 0x213032606032603161a86198 1 9 (170831419341214) box13218_6_gram16 box13218_6_gram17
private theorem box13218_6_gram15_checked : box13218_6_gram15.checkToFrom row13218Orientation.signs (fun _ => false) box13218_6_gram14_left = true :=
  Tree.checkToFrom_split_eq box13218_6_gram15_run box13218_6_gram15_left_eq box13218_6_gram15_right_eq box13218_6_gram16_checked box13218_6_gram17_checked

private def box13218_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_6_gram14_right.bind (run row13218Orientation.signs 32 0x31203276217661946384726376a14361326072b964a861a86498849697a461946384a184a96481436032746143616031326064a861a86498a89684966194a9648143603276a14361603164a861a86498a89684966194a96464a86498849664a86498849664a86498849664a86498849664a864988431))).map Grid.toRows)
private def box13218_6_gram20_run0 : Option (Grid 12) := box13218_6_gram20_run0Rows.map Grid.ofRows
private theorem box13218_6_gram20_run0_eq : (box13218_6_gram14_right.bind (run row13218Orientation.signs 32 0x31203276217661946384726376a14361326072b964a861a86498849697a461946384a184a96481436032746143616031326064a861a86498a89684966194a9648143603276a14361603164a861a86498a89684966194a96464a86498849664a86498849664a86498849664a86498849664a864988431)) = box13218_6_gram20_run0 := by decide +kernel

private def box13218_6_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_6_gram20_run0.bind (run row13218Orientation.signs 27 0x31203276217661946384726376a14361326072b964a861a86498849697a461946384a184a96481436032746143616031326064a861a8))).map Grid.toRows)
private def box13218_6_gram20_run32 : Option (Grid 12) := box13218_6_gram20_run32Rows.map Grid.ofRows
private theorem box13218_6_gram20_run32_eq : (box13218_6_gram20_run0.bind (run row13218Orientation.signs 27 0x31203276217661946384726376a14361326072b964a861a86498849697a461946384a184a96481436032746143616031326064a861a8)) = box13218_6_gram20_run32 := by decide +kernel

private theorem box13218_6_gram20_run : box13218_6_gram14_right.bind (run row13218Orientation.signs 59 0x31203276217661946384726376a14361326072b964a861a86498849697a461946384a184a96481436032746143616031326064a861a86498a89684966194a9648143603276a14361603164a861a86498a89684966194a96464a86498849664a86498849664a86498849664a86498849664a864988431) = box13218_6_gram20_run32 :=
  run_from_eq row13218Orientation.signs 32 27 0x31203276217661946384726376a14361326072b964a861a86498849697a461946384a184a96481436032746143616031326064a861a86498a89684966194a9648143603276a14361603164a861a86498a89684966194a96464a86498849664a86498849664a86498849664a86498849664a864988431 box13218_6_gram20_run0_eq (box13218_6_gram20_run32_eq)

def box13218_6_gram20 : Tree 12 := .close 59 0x31203276217661946384726376a14361326072b964a861a86498849697a461946384a184a96481436032746143616031326064a861a86498a89684966194a9648143603276a14361603164a861a86498a89684966194a96464a86498849664a86498849664a86498849664a86498849664a864988431
private theorem box13218_6_gram20_checked : box13218_6_gram20.checkToFrom row13218Orientation.signs (fun _ => false) box13218_6_gram14_right = true :=
  Tree.checkToFrom_close_eq box13218_6_gram20_run (by decide +kernel)

def box13218_6_gram14 : Tree 12 := .split 0 0x0 1 8 (160910657686000) box13218_6_gram15 box13218_6_gram20
private theorem box13218_6_gram14_checked : box13218_6_gram14.checkToFrom row13218Orientation.signs (fun _ => false) box13218_6_gram12_right = true :=
  Tree.checkToFrom_split_eq box13218_6_gram14_run box13218_6_gram14_left_eq box13218_6_gram14_right_eq box13218_6_gram15_checked box13218_6_gram20_checked

def box13218_6_gram12 : Tree 12 := .split 0 0x0 1 9 (135288904195386) box13218_6_gram13 box13218_6_gram14
private theorem box13218_6_gram12_checked : box13218_6_gram12.checkToFrom row13218Orientation.signs (fun _ => false) box13218_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box13218_6_gram12_run box13218_6_gram12_left_eq box13218_6_gram12_right_eq box13218_6_gram13_checked box13218_6_gram14_checked

def box13218_6_gram0 : Tree 12 := .split 8 0x849621303260b29564a37263a0636592 1 8 (115447380884958) box13218_6_gram1 box13218_6_gram12
private theorem box13218_6_gram0_checked : box13218_6_gram0.checkToFrom row13218Orientation.signs (fun _ => false) box13218_6_start = true :=
  Tree.checkToFrom_split_eq box13218_6_gram0_run box13218_6_gram0_left_eq box13218_6_gram0_right_eq box13218_6_gram1_checked box13218_6_gram12_checked

def box13218_6 : CoherenceTree 12 := .box box13218_6_gram0

theorem box13218_6_checked : box13218_6.withAngles row13218Pattern row13218Orientation.signs row13218Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13218Pattern) (s := row13218Orientation.signs) (cuts := row13218Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box13218_6_gram0)
    box13218_6_start_eq box13218_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
