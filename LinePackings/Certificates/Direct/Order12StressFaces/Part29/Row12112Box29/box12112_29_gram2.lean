module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

/-! # Gram checks for row 12112 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_29_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1_left.bind (run row12112Orientation.signs 4 0x3260603232606032))).map Grid.toRows)
private def box12112_29_gram2_run0 : Option (Grid 12) := box12112_29_gram2_run0Rows.map Grid.ofRows
private theorem box12112_29_gram2_run0_eq : (box12112_29_gram1_left.bind (run row12112Orientation.signs 4 0x3260603232606032)) = box12112_29_gram2_run0 := by decide +kernel

private theorem box12112_29_gram2_run : box12112_29_gram1_left.bind (run row12112Orientation.signs 4 0x3260603232606032) = box12112_29_gram2_run0 :=
  box12112_29_gram2_run0_eq

private def box12112_29_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram2_run0 0 0 2 8 (-111735805977538) false).map Grid.toRows)
private def box12112_29_gram2_left : Option (Grid 12) := box12112_29_gram2_leftRows.map Grid.ofRows
private theorem box12112_29_gram2_left_eq : splitChild? row12112Orientation.signs box12112_29_gram2_run0 0 0 2 8 (-111735805977538) false = box12112_29_gram2_left := by decide +kernel

private def box12112_29_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram2_run0 0 0 2 8 (-111735805977538) true).map Grid.toRows)
private def box12112_29_gram2_right : Option (Grid 12) := box12112_29_gram2_rightRows.map Grid.ofRows
private theorem box12112_29_gram2_right_eq : splitChild? row12112Orientation.signs box12112_29_gram2_run0 0 0 2 8 (-111735805977538) true = box12112_29_gram2_right := by decide +kernel

private def box12112_29_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram2_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_29_gram3_run0 : Option (Grid 12) := box12112_29_gram3_run0Rows.map Grid.ofRows
private theorem box12112_29_gram3_run0_eq : (box12112_29_gram2_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_29_gram3_run0 := by decide +kernel

private theorem box12112_29_gram3_run : box12112_29_gram2_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_29_gram3_run0 :=
  box12112_29_gram3_run0_eq

private def box12112_29_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram3_run0 0 0 3 6 (-119579322235112) false).map Grid.toRows)
private def box12112_29_gram3_left : Option (Grid 12) := box12112_29_gram3_leftRows.map Grid.ofRows
private theorem box12112_29_gram3_left_eq : splitChild? row12112Orientation.signs box12112_29_gram3_run0 0 0 3 6 (-119579322235112) false = box12112_29_gram3_left := by decide +kernel

private def box12112_29_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram3_run0 0 0 3 6 (-119579322235112) true).map Grid.toRows)
private def box12112_29_gram3_right : Option (Grid 12) := box12112_29_gram3_rightRows.map Grid.ofRows
private theorem box12112_29_gram3_right_eq : splitChild? row12112Orientation.signs box12112_29_gram3_run0 0 0 3 6 (-119579322235112) true = box12112_29_gram3_right := by decide +kernel

private def box12112_29_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram3_left.bind (run row12112Orientation.signs 5 0x63989376768386738632))).map Grid.toRows)
private def box12112_29_gram4_run0 : Option (Grid 12) := box12112_29_gram4_run0Rows.map Grid.ofRows
private theorem box12112_29_gram4_run0_eq : (box12112_29_gram3_left.bind (run row12112Orientation.signs 5 0x63989376768386738632)) = box12112_29_gram4_run0 := by decide +kernel

private theorem box12112_29_gram4_run : box12112_29_gram3_left.bind (run row12112Orientation.signs 5 0x63989376768386738632) = box12112_29_gram4_run0 :=
  box12112_29_gram4_run0_eq

def box12112_29_gram4 : Tree 12 := .close 5 0x63989376768386738632
private theorem box12112_29_gram4_checked : box12112_29_gram4.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram3_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram4_run (by decide +kernel)

private def box12112_29_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram3_right.bind (run row12112Orientation.signs 2 0x86737263))).map Grid.toRows)
private def box12112_29_gram5_run0 : Option (Grid 12) := box12112_29_gram5_run0Rows.map Grid.ofRows
private theorem box12112_29_gram5_run0_eq : (box12112_29_gram3_right.bind (run row12112Orientation.signs 2 0x86737263)) = box12112_29_gram5_run0 := by decide +kernel

private theorem box12112_29_gram5_run : box12112_29_gram3_right.bind (run row12112Orientation.signs 2 0x86737263) = box12112_29_gram5_run0 :=
  box12112_29_gram5_run0_eq

private def box12112_29_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram5_run0 0 0 2 3 (71340347062144) false).map Grid.toRows)
private def box12112_29_gram5_left : Option (Grid 12) := box12112_29_gram5_leftRows.map Grid.ofRows
private theorem box12112_29_gram5_left_eq : splitChild? row12112Orientation.signs box12112_29_gram5_run0 0 0 2 3 (71340347062144) false = box12112_29_gram5_left := by decide +kernel

private def box12112_29_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram5_run0 0 0 2 3 (71340347062144) true).map Grid.toRows)
private def box12112_29_gram5_right : Option (Grid 12) := box12112_29_gram5_rightRows.map Grid.ofRows
private theorem box12112_29_gram5_right_eq : splitChild? row12112Orientation.signs box12112_29_gram5_run0 0 0 2 3 (71340347062144) true = box12112_29_gram5_right := by decide +kernel

private def box12112_29_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram5_left.bind (run row12112Orientation.signs 3 0x728382736532))).map Grid.toRows)
private def box12112_29_gram6_run0 : Option (Grid 12) := box12112_29_gram6_run0Rows.map Grid.ofRows
private theorem box12112_29_gram6_run0_eq : (box12112_29_gram5_left.bind (run row12112Orientation.signs 3 0x728382736532)) = box12112_29_gram6_run0 := by decide +kernel

private theorem box12112_29_gram6_run : box12112_29_gram5_left.bind (run row12112Orientation.signs 3 0x728382736532) = box12112_29_gram6_run0 :=
  box12112_29_gram6_run0_eq

private def box12112_29_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram6_run0 0 0 2 8 (-144265628877746) false).map Grid.toRows)
private def box12112_29_gram6_left : Option (Grid 12) := box12112_29_gram6_leftRows.map Grid.ofRows
private theorem box12112_29_gram6_left_eq : splitChild? row12112Orientation.signs box12112_29_gram6_run0 0 0 2 8 (-144265628877746) false = box12112_29_gram6_left := by decide +kernel

private def box12112_29_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram6_run0 0 0 2 8 (-144265628877746) true).map Grid.toRows)
private def box12112_29_gram6_right : Option (Grid 12) := box12112_29_gram6_rightRows.map Grid.ofRows
private theorem box12112_29_gram6_right_eq : splitChild? row12112Orientation.signs box12112_29_gram6_run0 0 0 2 8 (-144265628877746) true = box12112_29_gram6_right := by decide +kernel

private def box12112_29_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram6_left.bind (run row12112Orientation.signs 9 0x639886736398936595829372928665828632))).map Grid.toRows)
private def box12112_29_gram7_run0 : Option (Grid 12) := box12112_29_gram7_run0Rows.map Grid.ofRows
private theorem box12112_29_gram7_run0_eq : (box12112_29_gram6_left.bind (run row12112Orientation.signs 9 0x639886736398936595829372928665828632)) = box12112_29_gram7_run0 := by decide +kernel

private theorem box12112_29_gram7_run : box12112_29_gram6_left.bind (run row12112Orientation.signs 9 0x639886736398936595829372928665828632) = box12112_29_gram7_run0 :=
  box12112_29_gram7_run0_eq

def box12112_29_gram7 : Tree 12 := .close 9 0x639886736398936595829372928665828632
private theorem box12112_29_gram7_checked : box12112_29_gram7.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram6_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram7_run (by decide +kernel)

private theorem box12112_29_gram8_run : box12112_29_gram6_right.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram6_right :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram6_right

private def box12112_29_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram6_right 0 0 3 6 (-96085840522425) false).map Grid.toRows)
private def box12112_29_gram8_left : Option (Grid 12) := box12112_29_gram8_leftRows.map Grid.ofRows
private theorem box12112_29_gram8_left_eq : splitChild? row12112Orientation.signs box12112_29_gram6_right 0 0 3 6 (-96085840522425) false = box12112_29_gram8_left := by decide +kernel

private def box12112_29_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram6_right 0 0 3 6 (-96085840522425) true).map Grid.toRows)
private def box12112_29_gram8_right : Option (Grid 12) := box12112_29_gram8_rightRows.map Grid.ofRows
private theorem box12112_29_gram8_right_eq : splitChild? row12112Orientation.signs box12112_29_gram6_right 0 0 3 6 (-96085840522425) true = box12112_29_gram8_right := by decide +kernel

private def box12112_29_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram8_left.bind (run row12112Orientation.signs 8 0x63989365958265829372928686738632))).map Grid.toRows)
private def box12112_29_gram9_run0 : Option (Grid 12) := box12112_29_gram9_run0Rows.map Grid.ofRows
private theorem box12112_29_gram9_run0_eq : (box12112_29_gram8_left.bind (run row12112Orientation.signs 8 0x63989365958265829372928686738632)) = box12112_29_gram9_run0 := by decide +kernel

private theorem box12112_29_gram9_run : box12112_29_gram8_left.bind (run row12112Orientation.signs 8 0x63989365958265829372928686738632) = box12112_29_gram9_run0 :=
  box12112_29_gram9_run0_eq

def box12112_29_gram9 : Tree 12 := .close 8 0x63989365958265829372928686738632
private theorem box12112_29_gram9_checked : box12112_29_gram9.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram8_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram9_run (by decide +kernel)

private def box12112_29_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram8_right.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12112_29_gram10_run0 : Option (Grid 12) := box12112_29_gram10_run0Rows.map Grid.ofRows
private theorem box12112_29_gram10_run0_eq : (box12112_29_gram8_right.bind (run row12112Orientation.signs 1 0x8673)) = box12112_29_gram10_run0 := by decide +kernel

private theorem box12112_29_gram10_run : box12112_29_gram8_right.bind (run row12112Orientation.signs 1 0x8673) = box12112_29_gram10_run0 :=
  box12112_29_gram10_run0_eq

private def box12112_29_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram10_run0 0 0 2 3 (50333735862992) false).map Grid.toRows)
private def box12112_29_gram10_left : Option (Grid 12) := box12112_29_gram10_leftRows.map Grid.ofRows
private theorem box12112_29_gram10_left_eq : splitChild? row12112Orientation.signs box12112_29_gram10_run0 0 0 2 3 (50333735862992) false = box12112_29_gram10_left := by decide +kernel

private def box12112_29_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram10_run0 0 0 2 3 (50333735862992) true).map Grid.toRows)
private def box12112_29_gram10_right : Option (Grid 12) := box12112_29_gram10_rightRows.map Grid.ofRows
private theorem box12112_29_gram10_right_eq : splitChild? row12112Orientation.signs box12112_29_gram10_run0 0 0 2 3 (50333735862992) true = box12112_29_gram10_right := by decide +kernel

private def box12112_29_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram10_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_29_gram11_run0 : Option (Grid 12) := box12112_29_gram11_run0Rows.map Grid.ofRows
private theorem box12112_29_gram11_run0_eq : (box12112_29_gram10_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_29_gram11_run0 := by decide +kernel

private theorem box12112_29_gram11_run : box12112_29_gram10_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_29_gram11_run0 :=
  box12112_29_gram11_run0_eq

private def box12112_29_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram11_run0 0 0 2 8 (-128000717427642) false).map Grid.toRows)
private def box12112_29_gram11_left : Option (Grid 12) := box12112_29_gram11_leftRows.map Grid.ofRows
private theorem box12112_29_gram11_left_eq : splitChild? row12112Orientation.signs box12112_29_gram11_run0 0 0 2 8 (-128000717427642) false = box12112_29_gram11_left := by decide +kernel

private def box12112_29_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram11_run0 0 0 2 8 (-128000717427642) true).map Grid.toRows)
private def box12112_29_gram11_right : Option (Grid 12) := box12112_29_gram11_rightRows.map Grid.ofRows
private theorem box12112_29_gram11_right_eq : splitChild? row12112Orientation.signs box12112_29_gram11_run0 0 0 2 8 (-128000717427642) true = box12112_29_gram11_right := by decide +kernel

private def box12112_29_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram11_left.bind (run row12112Orientation.signs 28 0x3296639593656583867395639263653292716398729853969276768386737263958291729271639892769365958292867683728365828632))).map Grid.toRows)
private def box12112_29_gram12_run0 : Option (Grid 12) := box12112_29_gram12_run0Rows.map Grid.ofRows
private theorem box12112_29_gram12_run0_eq : (box12112_29_gram11_left.bind (run row12112Orientation.signs 28 0x3296639593656583867395639263653292716398729853969276768386737263958291729271639892769365958292867683728365828632)) = box12112_29_gram12_run0 := by decide +kernel

private theorem box12112_29_gram12_run : box12112_29_gram11_left.bind (run row12112Orientation.signs 28 0x3296639593656583867395639263653292716398729853969276768386737263958291729271639892769365958292867683728365828632) = box12112_29_gram12_run0 :=
  box12112_29_gram12_run0_eq

def box12112_29_gram12 : Tree 12 := .close 28 0x3296639593656583867395639263653292716398729853969276768386737263958291729271639892769365958292867683728365828632
private theorem box12112_29_gram12_checked : box12112_29_gram12.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram11_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram12_run (by decide +kernel)

private def box12112_29_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram11_right.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_29_gram13_run0 : Option (Grid 12) := box12112_29_gram13_run0Rows.map Grid.ofRows
private theorem box12112_29_gram13_run0_eq : (box12112_29_gram11_right.bind (run row12112Orientation.signs 1 0x7283)) = box12112_29_gram13_run0 := by decide +kernel

private theorem box12112_29_gram13_run : box12112_29_gram11_right.bind (run row12112Orientation.signs 1 0x7283) = box12112_29_gram13_run0 :=
  box12112_29_gram13_run0_eq

private def box12112_29_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram13_run0 0 0 3 6 (-84339099666082) false).map Grid.toRows)
private def box12112_29_gram13_left : Option (Grid 12) := box12112_29_gram13_leftRows.map Grid.ofRows
private theorem box12112_29_gram13_left_eq : splitChild? row12112Orientation.signs box12112_29_gram13_run0 0 0 3 6 (-84339099666082) false = box12112_29_gram13_left := by decide +kernel

private def box12112_29_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram13_run0 0 0 3 6 (-84339099666082) true).map Grid.toRows)
private def box12112_29_gram13_right : Option (Grid 12) := box12112_29_gram13_rightRows.map Grid.ofRows
private theorem box12112_29_gram13_right_eq : splitChild? row12112Orientation.signs box12112_29_gram13_run0 0 0 3 6 (-84339099666082) true = box12112_29_gram13_right := by decide +kernel

private def box12112_29_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram13_left.bind (run row12112Orientation.signs 17 0x95639582938253826532927121306398729832989276936595829286768386326532))).map Grid.toRows)
private def box12112_29_gram14_run0 : Option (Grid 12) := box12112_29_gram14_run0Rows.map Grid.ofRows
private theorem box12112_29_gram14_run0_eq : (box12112_29_gram13_left.bind (run row12112Orientation.signs 17 0x95639582938253826532927121306398729832989276936595829286768386326532)) = box12112_29_gram14_run0 := by decide +kernel

private theorem box12112_29_gram14_run : box12112_29_gram13_left.bind (run row12112Orientation.signs 17 0x95639582938253826532927121306398729832989276936595829286768386326532) = box12112_29_gram14_run0 :=
  box12112_29_gram14_run0_eq

def box12112_29_gram14 : Tree 12 := .close 17 0x95639582938253826532927121306398729832989276936595829286768386326532
private theorem box12112_29_gram14_checked : box12112_29_gram14.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram13_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram14_run (by decide +kernel)

private def box12112_29_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram13_right.bind (run row12112Orientation.signs 5 0x93659582928665828632))).map Grid.toRows)
private def box12112_29_gram15_run0 : Option (Grid 12) := box12112_29_gram15_run0Rows.map Grid.ofRows
private theorem box12112_29_gram15_run0_eq : (box12112_29_gram13_right.bind (run row12112Orientation.signs 5 0x93659582928665828632)) = box12112_29_gram15_run0 := by decide +kernel

private theorem box12112_29_gram15_run : box12112_29_gram13_right.bind (run row12112Orientation.signs 5 0x93659582928665828632) = box12112_29_gram15_run0 :=
  box12112_29_gram15_run0_eq

private def box12112_29_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram15_run0 0 0 2 3 (39830430263416) false).map Grid.toRows)
private def box12112_29_gram15_left : Option (Grid 12) := box12112_29_gram15_leftRows.map Grid.ofRows
private theorem box12112_29_gram15_left_eq : splitChild? row12112Orientation.signs box12112_29_gram15_run0 0 0 2 3 (39830430263416) false = box12112_29_gram15_left := by decide +kernel

private def box12112_29_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram15_run0 0 0 2 3 (39830430263416) true).map Grid.toRows)
private def box12112_29_gram15_right : Option (Grid 12) := box12112_29_gram15_rightRows.map Grid.ofRows
private theorem box12112_29_gram15_right_eq : splitChild? row12112Orientation.signs box12112_29_gram15_run0 0 0 2 3 (39830430263416) true = box12112_29_gram15_right := by decide +kernel

private def box12112_29_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram15_left.bind (run row12112Orientation.signs 7 0x9276928576839563658253828632))).map Grid.toRows)
private def box12112_29_gram16_run0 : Option (Grid 12) := box12112_29_gram16_run0Rows.map Grid.ofRows
private theorem box12112_29_gram16_run0_eq : (box12112_29_gram15_left.bind (run row12112Orientation.signs 7 0x9276928576839563658253828632)) = box12112_29_gram16_run0 := by decide +kernel

private theorem box12112_29_gram16_run : box12112_29_gram15_left.bind (run row12112Orientation.signs 7 0x9276928576839563658253828632) = box12112_29_gram16_run0 :=
  box12112_29_gram16_run0_eq

def box12112_29_gram16 : Tree 12 := .close 7 0x9276928576839563658253828632
private theorem box12112_29_gram16_checked : box12112_29_gram16.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram15_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram16_run (by decide +kernel)

private def box12112_29_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram15_right.bind (run row12112Orientation.signs 9 0x329693869276768392839362863292712130))).map Grid.toRows)
private def box12112_29_gram17_run0 : Option (Grid 12) := box12112_29_gram17_run0Rows.map Grid.ofRows
private theorem box12112_29_gram17_run0_eq : (box12112_29_gram15_right.bind (run row12112Orientation.signs 9 0x329693869276768392839362863292712130)) = box12112_29_gram17_run0 := by decide +kernel

private theorem box12112_29_gram17_run : box12112_29_gram15_right.bind (run row12112Orientation.signs 9 0x329693869276768392839362863292712130) = box12112_29_gram17_run0 :=
  box12112_29_gram17_run0_eq

def box12112_29_gram17 : Tree 12 := .close 9 0x329693869276768392839362863292712130
private theorem box12112_29_gram17_checked : box12112_29_gram17.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram15_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram17_run (by decide +kernel)

def box12112_29_gram15 : Tree 12 := .split 5 0x93659582928665828632 2 3 (39830430263416) box12112_29_gram16 box12112_29_gram17
private theorem box12112_29_gram15_checked : box12112_29_gram15.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram13_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram15_run box12112_29_gram15_left_eq box12112_29_gram15_right_eq box12112_29_gram16_checked box12112_29_gram17_checked

def box12112_29_gram13 : Tree 12 := .split 1 0x7283 3 6 (-84339099666082) box12112_29_gram14 box12112_29_gram15
private theorem box12112_29_gram13_checked : box12112_29_gram13.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram11_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram13_run box12112_29_gram13_left_eq box12112_29_gram13_right_eq box12112_29_gram14_checked box12112_29_gram15_checked

def box12112_29_gram11 : Tree 12 := .split 1 0x2130 2 8 (-128000717427642) box12112_29_gram12 box12112_29_gram13
private theorem box12112_29_gram11_checked : box12112_29_gram11.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram10_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram11_run box12112_29_gram11_left_eq box12112_29_gram11_right_eq box12112_29_gram12_checked box12112_29_gram13_checked

private def box12112_29_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram10_right.bind (run row12112Orientation.signs 14 0x92769285956276329271729692867683728372638632653292712130))).map Grid.toRows)
private def box12112_29_gram18_run0 : Option (Grid 12) := box12112_29_gram18_run0Rows.map Grid.ofRows
private theorem box12112_29_gram18_run0_eq : (box12112_29_gram10_right.bind (run row12112Orientation.signs 14 0x92769285956276329271729692867683728372638632653292712130)) = box12112_29_gram18_run0 := by decide +kernel

private theorem box12112_29_gram18_run : box12112_29_gram10_right.bind (run row12112Orientation.signs 14 0x92769285956276329271729692867683728372638632653292712130) = box12112_29_gram18_run0 :=
  box12112_29_gram18_run0_eq

def box12112_29_gram18 : Tree 12 := .close 14 0x92769285956276329271729692867683728372638632653292712130
private theorem box12112_29_gram18_checked : box12112_29_gram18.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram10_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram18_run (by decide +kernel)

def box12112_29_gram10 : Tree 12 := .split 1 0x8673 2 3 (50333735862992) box12112_29_gram11 box12112_29_gram18
private theorem box12112_29_gram10_checked : box12112_29_gram10.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram8_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram10_run box12112_29_gram10_left_eq box12112_29_gram10_right_eq box12112_29_gram11_checked box12112_29_gram18_checked

def box12112_29_gram8 : Tree 12 := .split 0 0x0 3 6 (-96085840522425) box12112_29_gram9 box12112_29_gram10
private theorem box12112_29_gram8_checked : box12112_29_gram8.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram6_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram8_run box12112_29_gram8_left_eq box12112_29_gram8_right_eq box12112_29_gram9_checked box12112_29_gram10_checked

def box12112_29_gram6 : Tree 12 := .split 3 0x728382736532 2 8 (-144265628877746) box12112_29_gram7 box12112_29_gram8
private theorem box12112_29_gram6_checked : box12112_29_gram6.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram5_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram6_run box12112_29_gram6_left_eq box12112_29_gram6_right_eq box12112_29_gram7_checked box12112_29_gram8_checked

private def box12112_29_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram5_right.bind (run row12112Orientation.signs 9 0x729692767683728372638632927121306320))).map Grid.toRows)
private def box12112_29_gram19_run0 : Option (Grid 12) := box12112_29_gram19_run0Rows.map Grid.ofRows
private theorem box12112_29_gram19_run0_eq : (box12112_29_gram5_right.bind (run row12112Orientation.signs 9 0x729692767683728372638632927121306320)) = box12112_29_gram19_run0 := by decide +kernel

private theorem box12112_29_gram19_run : box12112_29_gram5_right.bind (run row12112Orientation.signs 9 0x729692767683728372638632927121306320) = box12112_29_gram19_run0 :=
  box12112_29_gram19_run0_eq

def box12112_29_gram19 : Tree 12 := .close 9 0x729692767683728372638632927121306320
private theorem box12112_29_gram19_checked : box12112_29_gram19.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram5_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram19_run (by decide +kernel)

def box12112_29_gram5 : Tree 12 := .split 2 0x86737263 2 3 (71340347062144) box12112_29_gram6 box12112_29_gram19
private theorem box12112_29_gram5_checked : box12112_29_gram5.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram3_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram5_run box12112_29_gram5_left_eq box12112_29_gram5_right_eq box12112_29_gram6_checked box12112_29_gram19_checked

def box12112_29_gram3 : Tree 12 := .split 1 0x7283 3 6 (-119579322235112) box12112_29_gram4 box12112_29_gram5
private theorem box12112_29_gram3_checked : box12112_29_gram3.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram2_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram3_run box12112_29_gram3_left_eq box12112_29_gram3_right_eq box12112_29_gram4_checked box12112_29_gram5_checked

private theorem box12112_29_gram20_run : box12112_29_gram2_right.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram2_right :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram2_right

private def box12112_29_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram2_right 0 0 3 6 (-119579322235112) false).map Grid.toRows)
private def box12112_29_gram20_left : Option (Grid 12) := box12112_29_gram20_leftRows.map Grid.ofRows
private theorem box12112_29_gram20_left_eq : splitChild? row12112Orientation.signs box12112_29_gram2_right 0 0 3 6 (-119579322235112) false = box12112_29_gram20_left := by decide +kernel

private def box12112_29_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram2_right 0 0 3 6 (-119579322235112) true).map Grid.toRows)
private def box12112_29_gram20_right : Option (Grid 12) := box12112_29_gram20_rightRows.map Grid.ofRows
private theorem box12112_29_gram20_right_eq : splitChild? row12112Orientation.signs box12112_29_gram2_right 0 0 3 6 (-119579322235112) true = box12112_29_gram20_right := by decide +kernel

private def box12112_29_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram20_left.bind (run row12112Orientation.signs 15 0xb8738630b376a2b57683b5626532603232608673b263a362863260323260))).map Grid.toRows)
private def box12112_29_gram21_run0 : Option (Grid 12) := box12112_29_gram21_run0Rows.map Grid.ofRows
private theorem box12112_29_gram21_run0_eq : (box12112_29_gram20_left.bind (run row12112Orientation.signs 15 0xb8738630b376a2b57683b5626532603232608673b263a362863260323260)) = box12112_29_gram21_run0 := by decide +kernel

private theorem box12112_29_gram21_run : box12112_29_gram20_left.bind (run row12112Orientation.signs 15 0xb8738630b376a2b57683b5626532603232608673b263a362863260323260) = box12112_29_gram21_run0 :=
  box12112_29_gram21_run0_eq

private def box12112_29_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram21_run0 0 0 2 8 (-70531465320689) false).map Grid.toRows)
private def box12112_29_gram21_left : Option (Grid 12) := box12112_29_gram21_leftRows.map Grid.ofRows
private theorem box12112_29_gram21_left_eq : splitChild? row12112Orientation.signs box12112_29_gram21_run0 0 0 2 8 (-70531465320689) false = box12112_29_gram21_left := by decide +kernel

private def box12112_29_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram21_run0 0 0 2 8 (-70531465320689) true).map Grid.toRows)
private def box12112_29_gram21_right : Option (Grid 12) := box12112_29_gram21_rightRows.map Grid.ofRows
private theorem box12112_29_gram21_right_eq : splitChild? row12112Orientation.signs box12112_29_gram21_run0 0 0 2 8 (-70531465320689) true = box12112_29_gram21_right := by decide +kernel

private def box12112_29_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram21_left.bind (run row12112Orientation.signs 7 0x6398936292868673639893768632))).map Grid.toRows)
private def box12112_29_gram22_run0 : Option (Grid 12) := box12112_29_gram22_run0Rows.map Grid.ofRows
private theorem box12112_29_gram22_run0_eq : (box12112_29_gram21_left.bind (run row12112Orientation.signs 7 0x6398936292868673639893768632)) = box12112_29_gram22_run0 := by decide +kernel

private theorem box12112_29_gram22_run : box12112_29_gram21_left.bind (run row12112Orientation.signs 7 0x6398936292868673639893768632) = box12112_29_gram22_run0 :=
  box12112_29_gram22_run0_eq

def box12112_29_gram22 : Tree 12 := .close 7 0x6398936292868673639893768632
private theorem box12112_29_gram22_checked : box12112_29_gram22.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram21_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram22_run (by decide +kernel)

private def box12112_29_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram21_right.bind (run row12112Orientation.signs 27 0x639893a6a68565b386526398b38793b665b3b983b873a98286526398b38793b692b665b3b8736398b38793b6b9859582a382b852a852))).map Grid.toRows)
private def box12112_29_gram23_run0 : Option (Grid 12) := box12112_29_gram23_run0Rows.map Grid.ofRows
private theorem box12112_29_gram23_run0_eq : (box12112_29_gram21_right.bind (run row12112Orientation.signs 27 0x639893a6a68565b386526398b38793b665b3b983b873a98286526398b38793b692b665b3b8736398b38793b6b9859582a382b852a852)) = box12112_29_gram23_run0 := by decide +kernel

private theorem box12112_29_gram23_run : box12112_29_gram21_right.bind (run row12112Orientation.signs 27 0x639893a6a68565b386526398b38793b665b3b983b873a98286526398b38793b692b665b3b8736398b38793b6b9859582a382b852a852) = box12112_29_gram23_run0 :=
  box12112_29_gram23_run0_eq

def box12112_29_gram23 : Tree 12 := .close 27 0x639893a6a68565b386526398b38793b665b3b983b873a98286526398b38793b692b665b3b8736398b38793b6b9859582a382b852a852
private theorem box12112_29_gram23_checked : box12112_29_gram23.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram21_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram23_run (by decide +kernel)

def box12112_29_gram21 : Tree 12 := .split 15 0xb8738630b376a2b57683b5626532603232608673b263a362863260323260 2 8 (-70531465320689) box12112_29_gram22 box12112_29_gram23
private theorem box12112_29_gram21_checked : box12112_29_gram21.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram20_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram21_run box12112_29_gram21_left_eq box12112_29_gram21_right_eq box12112_29_gram22_checked box12112_29_gram23_checked

private def box12112_29_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram20_right.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_29_gram24_run0 : Option (Grid 12) := box12112_29_gram24_run0Rows.map Grid.ofRows
private theorem box12112_29_gram24_run0_eq : (box12112_29_gram20_right.bind (run row12112Orientation.signs 1 0x7263)) = box12112_29_gram24_run0 := by decide +kernel

private theorem box12112_29_gram24_run : box12112_29_gram20_right.bind (run row12112Orientation.signs 1 0x7263) = box12112_29_gram24_run0 :=
  box12112_29_gram24_run0_eq

private def box12112_29_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram24_run0 0 0 2 3 (71340347062144) false).map Grid.toRows)
private def box12112_29_gram24_left : Option (Grid 12) := box12112_29_gram24_leftRows.map Grid.ofRows
private theorem box12112_29_gram24_left_eq : splitChild? row12112Orientation.signs box12112_29_gram24_run0 0 0 2 3 (71340347062144) false = box12112_29_gram24_left := by decide +kernel

private def box12112_29_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram24_run0 0 0 2 3 (71340347062144) true).map Grid.toRows)
private def box12112_29_gram24_right : Option (Grid 12) := box12112_29_gram24_rightRows.map Grid.ofRows
private theorem box12112_29_gram24_right_eq : splitChild? row12112Orientation.signs box12112_29_gram24_run0 0 0 2 3 (71340347062144) true = box12112_29_gram24_right := by decide +kernel

private theorem box12112_29_gram25_run : box12112_29_gram24_left.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram24_left :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram24_left

private def box12112_29_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram24_left 0 0 2 8 (-70531465320689) false).map Grid.toRows)
private def box12112_29_gram25_left : Option (Grid 12) := box12112_29_gram25_leftRows.map Grid.ofRows
private theorem box12112_29_gram25_left_eq : splitChild? row12112Orientation.signs box12112_29_gram24_left 0 0 2 8 (-70531465320689) false = box12112_29_gram25_left := by decide +kernel

private def box12112_29_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram24_left 0 0 2 8 (-70531465320689) true).map Grid.toRows)
private def box12112_29_gram25_right : Option (Grid 12) := box12112_29_gram25_rightRows.map Grid.ofRows
private theorem box12112_29_gram25_right_eq : splitChild? row12112Orientation.signs box12112_29_gram24_left 0 0 2 8 (-70531465320689) true = box12112_29_gram25_right := by decide +kernel

private theorem box12112_29_gram26_run : box12112_29_gram25_left.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram25_left :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram25_left

private def box12112_29_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram25_left 0 0 3 6 (-96085840522425) false).map Grid.toRows)
private def box12112_29_gram26_left : Option (Grid 12) := box12112_29_gram26_leftRows.map Grid.ofRows
private theorem box12112_29_gram26_left_eq : splitChild? row12112Orientation.signs box12112_29_gram25_left 0 0 3 6 (-96085840522425) false = box12112_29_gram26_left := by decide +kernel

private def box12112_29_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram25_left 0 0 3 6 (-96085840522425) true).map Grid.toRows)
private def box12112_29_gram26_right : Option (Grid 12) := box12112_29_gram26_rightRows.map Grid.ofRows
private theorem box12112_29_gram26_right_eq : splitChild? row12112Orientation.signs box12112_29_gram25_left 0 0 3 6 (-96085840522425) true = box12112_29_gram26_right := by decide +kernel

private def box12112_29_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram26_left.bind (run row12112Orientation.signs 2 0x86736173))).map Grid.toRows)
private def box12112_29_gram27_run0 : Option (Grid 12) := box12112_29_gram27_run0Rows.map Grid.ofRows
private theorem box12112_29_gram27_run0_eq : (box12112_29_gram26_left.bind (run row12112Orientation.signs 2 0x86736173)) = box12112_29_gram27_run0 := by decide +kernel

private theorem box12112_29_gram27_run : box12112_29_gram26_left.bind (run row12112Orientation.signs 2 0x86736173) = box12112_29_gram27_run0 :=
  box12112_29_gram27_run0_eq

private def box12112_29_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram27_run0 0 0 2 3 (50333735862992) false).map Grid.toRows)
private def box12112_29_gram27_left : Option (Grid 12) := box12112_29_gram27_leftRows.map Grid.ofRows
private theorem box12112_29_gram27_left_eq : splitChild? row12112Orientation.signs box12112_29_gram27_run0 0 0 2 3 (50333735862992) false = box12112_29_gram27_left := by decide +kernel

private def box12112_29_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram27_run0 0 0 2 3 (50333735862992) true).map Grid.toRows)
private def box12112_29_gram27_right : Option (Grid 12) := box12112_29_gram27_rightRows.map Grid.ofRows
private theorem box12112_29_gram27_right_eq : splitChild? row12112Orientation.signs box12112_29_gram27_run0 0 0 2 3 (50333735862992) true = box12112_29_gram27_right := by decide +kernel

private def box12112_29_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram27_left.bind (run row12112Orientation.signs 3 0x613060322130))).map Grid.toRows)
private def box12112_29_gram28_run0 : Option (Grid 12) := box12112_29_gram28_run0Rows.map Grid.ofRows
private theorem box12112_29_gram28_run0_eq : (box12112_29_gram27_left.bind (run row12112Orientation.signs 3 0x613060322130)) = box12112_29_gram28_run0 := by decide +kernel

private theorem box12112_29_gram28_run : box12112_29_gram27_left.bind (run row12112Orientation.signs 3 0x613060322130) = box12112_29_gram28_run0 :=
  box12112_29_gram28_run0_eq

private def box12112_29_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram28_run0 0 0 2 8 (-91133635649114) false).map Grid.toRows)
private def box12112_29_gram28_left : Option (Grid 12) := box12112_29_gram28_leftRows.map Grid.ofRows
private theorem box12112_29_gram28_left_eq : splitChild? row12112Orientation.signs box12112_29_gram28_run0 0 0 2 8 (-91133635649114) false = box12112_29_gram28_left := by decide +kernel

private def box12112_29_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram28_run0 0 0 2 8 (-91133635649114) true).map Grid.toRows)
private def box12112_29_gram28_right : Option (Grid 12) := box12112_29_gram28_rightRows.map Grid.ofRows
private theorem box12112_29_gram28_right_eq : splitChild? row12112Orientation.signs box12112_29_gram28_run0 0 0 2 8 (-91133635649114) true = box12112_29_gram28_right := by decide +kernel

private def box12112_29_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram28_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_29_gram29_run0 : Option (Grid 12) := box12112_29_gram29_run0Rows.map Grid.ofRows
private theorem box12112_29_gram29_run0_eq : (box12112_29_gram28_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_29_gram29_run0 := by decide +kernel

private theorem box12112_29_gram29_run : box12112_29_gram28_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_29_gram29_run0 :=
  box12112_29_gram29_run0_eq

private def box12112_29_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram29_run0 0 0 3 6 (-107832581378769) false).map Grid.toRows)
private def box12112_29_gram29_left : Option (Grid 12) := box12112_29_gram29_leftRows.map Grid.ofRows
private theorem box12112_29_gram29_left_eq : splitChild? row12112Orientation.signs box12112_29_gram29_run0 0 0 3 6 (-107832581378769) false = box12112_29_gram29_left := by decide +kernel

private def box12112_29_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram29_run0 0 0 3 6 (-107832581378769) true).map Grid.toRows)
private def box12112_29_gram29_right : Option (Grid 12) := box12112_29_gram29_rightRows.map Grid.ofRows
private theorem box12112_29_gram29_right_eq : splitChild? row12112Orientation.signs box12112_29_gram29_run0 0 0 3 6 (-107832581378769) true = box12112_29_gram29_right := by decide +kernel

private def box12112_29_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram29_left.bind (run row12112Orientation.signs 10 0x3298927693659582658293729286768386738632))).map Grid.toRows)
private def box12112_29_gram30_run0 : Option (Grid 12) := box12112_29_gram30_run0Rows.map Grid.ofRows
private theorem box12112_29_gram30_run0_eq : (box12112_29_gram29_left.bind (run row12112Orientation.signs 10 0x3298927693659582658293729286768386738632)) = box12112_29_gram30_run0 := by decide +kernel

private theorem box12112_29_gram30_run : box12112_29_gram29_left.bind (run row12112Orientation.signs 10 0x3298927693659582658293729286768386738632) = box12112_29_gram30_run0 :=
  box12112_29_gram30_run0_eq

def box12112_29_gram30 : Tree 12 := .close 10 0x3298927693659582658293729286768386738632
private theorem box12112_29_gram30_checked : box12112_29_gram30.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram29_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram30_run (by decide +kernel)

private def box12112_29_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram29_right.bind (run row12112Orientation.signs 7 0x6398936595829372928686326532))).map Grid.toRows)
private def box12112_29_gram31_run0 : Option (Grid 12) := box12112_29_gram31_run0Rows.map Grid.ofRows
private theorem box12112_29_gram31_run0_eq : (box12112_29_gram29_right.bind (run row12112Orientation.signs 7 0x6398936595829372928686326532)) = box12112_29_gram31_run0 := by decide +kernel

private theorem box12112_29_gram31_run : box12112_29_gram29_right.bind (run row12112Orientation.signs 7 0x6398936595829372928686326532) = box12112_29_gram31_run0 :=
  box12112_29_gram31_run0_eq

def box12112_29_gram31 : Tree 12 := .close 7 0x6398936595829372928686326532
private theorem box12112_29_gram31_checked : box12112_29_gram31.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram29_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram31_run (by decide +kernel)

def box12112_29_gram29 : Tree 12 := .split 1 0x7283 3 6 (-107832581378769) box12112_29_gram30 box12112_29_gram31
private theorem box12112_29_gram29_checked : box12112_29_gram29.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram28_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram29_run box12112_29_gram29_left_eq box12112_29_gram29_right_eq box12112_29_gram30_checked box12112_29_gram31_checked

private def box12112_29_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram28_right.bind (run row12112Orientation.signs 28 0x4396938464824382843243104283438284524281843142314031431042104381403143108132403121804381813221808132428581638632))).map Grid.toRows)
private def box12112_29_gram32_run0 : Option (Grid 12) := box12112_29_gram32_run0Rows.map Grid.ofRows
private theorem box12112_29_gram32_run0_eq : (box12112_29_gram28_right.bind (run row12112Orientation.signs 28 0x4396938464824382843243104283438284524281843142314031431042104381403143108132403121804381813221808132428581638632)) = box12112_29_gram32_run0 := by decide +kernel

private theorem box12112_29_gram32_run : box12112_29_gram28_right.bind (run row12112Orientation.signs 28 0x4396938464824382843243104283438284524281843142314031431042104381403143108132403121804381813221808132428581638632) = box12112_29_gram32_run0 :=
  box12112_29_gram32_run0_eq

def box12112_29_gram32 : Tree 12 := .close 28 0x4396938464824382843243104283438284524281843142314031431042104381403143108132403121804381813221808132428581638632
private theorem box12112_29_gram32_checked : box12112_29_gram32.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram28_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram32_run (by decide +kernel)

def box12112_29_gram28 : Tree 12 := .split 3 0x613060322130 2 8 (-91133635649114) box12112_29_gram29 box12112_29_gram32
private theorem box12112_29_gram28_checked : box12112_29_gram28.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram27_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram28_run box12112_29_gram28_left_eq box12112_29_gram28_right_eq box12112_29_gram29_checked box12112_29_gram32_checked

private def box12112_29_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram27_right.bind (run row12112Orientation.signs 10 0x6398867393626398936292719286728386322130))).map Grid.toRows)
private def box12112_29_gram33_run0 : Option (Grid 12) := box12112_29_gram33_run0Rows.map Grid.ofRows
private theorem box12112_29_gram33_run0_eq : (box12112_29_gram27_right.bind (run row12112Orientation.signs 10 0x6398867393626398936292719286728386322130)) = box12112_29_gram33_run0 := by decide +kernel

private theorem box12112_29_gram33_run : box12112_29_gram27_right.bind (run row12112Orientation.signs 10 0x6398867393626398936292719286728386322130) = box12112_29_gram33_run0 :=
  box12112_29_gram33_run0_eq

def box12112_29_gram33 : Tree 12 := .close 10 0x6398867393626398936292719286728386322130
private theorem box12112_29_gram33_checked : box12112_29_gram33.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram27_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram33_run (by decide +kernel)

def box12112_29_gram27 : Tree 12 := .split 2 0x86736173 2 3 (50333735862992) box12112_29_gram28 box12112_29_gram33
private theorem box12112_29_gram27_checked : box12112_29_gram27.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram26_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram27_run box12112_29_gram27_left_eq box12112_29_gram27_right_eq box12112_29_gram28_checked box12112_29_gram33_checked

private def box12112_29_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram26_right.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12112_29_gram34_run0 : Option (Grid 12) := box12112_29_gram34_run0Rows.map Grid.ofRows
private theorem box12112_29_gram34_run0_eq : (box12112_29_gram26_right.bind (run row12112Orientation.signs 1 0x8673)) = box12112_29_gram34_run0 := by decide +kernel

private theorem box12112_29_gram34_run : box12112_29_gram26_right.bind (run row12112Orientation.signs 1 0x8673) = box12112_29_gram34_run0 :=
  box12112_29_gram34_run0_eq

private def box12112_29_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram34_run0 0 0 2 3 (50333735862992) false).map Grid.toRows)
private def box12112_29_gram34_left : Option (Grid 12) := box12112_29_gram34_leftRows.map Grid.ofRows
private theorem box12112_29_gram34_left_eq : splitChild? row12112Orientation.signs box12112_29_gram34_run0 0 0 2 3 (50333735862992) false = box12112_29_gram34_left := by decide +kernel

private def box12112_29_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram34_run0 0 0 2 3 (50333735862992) true).map Grid.toRows)
private def box12112_29_gram34_right : Option (Grid 12) := box12112_29_gram34_rightRows.map Grid.ofRows
private theorem box12112_29_gram34_right_eq : splitChild? row12112Orientation.signs box12112_29_gram34_run0 0 0 2 3 (50333735862992) true = box12112_29_gram34_right := by decide +kernel

private def box12112_29_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram34_left.bind (run row12112Orientation.signs 4 0x6132613060322130))).map Grid.toRows)
private def box12112_29_gram35_run0 : Option (Grid 12) := box12112_29_gram35_run0Rows.map Grid.ofRows
private theorem box12112_29_gram35_run0_eq : (box12112_29_gram34_left.bind (run row12112Orientation.signs 4 0x6132613060322130)) = box12112_29_gram35_run0 := by decide +kernel

private theorem box12112_29_gram35_run : box12112_29_gram34_left.bind (run row12112Orientation.signs 4 0x6132613060322130) = box12112_29_gram35_run0 :=
  box12112_29_gram35_run0_eq

private def box12112_29_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram35_run0 0 0 2 8 (-91133635649114) false).map Grid.toRows)
private def box12112_29_gram35_left : Option (Grid 12) := box12112_29_gram35_leftRows.map Grid.ofRows
private theorem box12112_29_gram35_left_eq : splitChild? row12112Orientation.signs box12112_29_gram35_run0 0 0 2 8 (-91133635649114) false = box12112_29_gram35_left := by decide +kernel

private def box12112_29_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram35_run0 0 0 2 8 (-91133635649114) true).map Grid.toRows)
private def box12112_29_gram35_right : Option (Grid 12) := box12112_29_gram35_rightRows.map Grid.ofRows
private theorem box12112_29_gram35_right_eq : splitChild? row12112Orientation.signs box12112_29_gram35_run0 0 0 2 8 (-91133635649114) true = box12112_29_gram35_right := by decide +kernel

private def box12112_29_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram35_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_29_gram36_run0 : Option (Grid 12) := box12112_29_gram36_run0Rows.map Grid.ofRows
private theorem box12112_29_gram36_run0_eq : (box12112_29_gram35_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_29_gram36_run0 := by decide +kernel

private theorem box12112_29_gram36_run : box12112_29_gram35_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_29_gram36_run0 :=
  box12112_29_gram36_run0_eq

private def box12112_29_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram36_run0 0 0 3 6 (-84339099666082) false).map Grid.toRows)
private def box12112_29_gram36_left : Option (Grid 12) := box12112_29_gram36_leftRows.map Grid.ofRows
private theorem box12112_29_gram36_left_eq : splitChild? row12112Orientation.signs box12112_29_gram36_run0 0 0 3 6 (-84339099666082) false = box12112_29_gram36_left := by decide +kernel

private def box12112_29_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram36_run0 0 0 3 6 (-84339099666082) true).map Grid.toRows)
private def box12112_29_gram36_right : Option (Grid 12) := box12112_29_gram36_rightRows.map Grid.ofRows
private theorem box12112_29_gram36_right_eq : splitChild? row12112Orientation.signs box12112_29_gram36_run0 0 0 3 6 (-84339099666082) true = box12112_29_gram36_right := by decide +kernel

private def box12112_29_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram36_left.bind (run row12112Orientation.signs 3 0x958292868632))).map Grid.toRows)
private def box12112_29_gram37_run0 : Option (Grid 12) := box12112_29_gram37_run0Rows.map Grid.ofRows
private theorem box12112_29_gram37_run0_eq : (box12112_29_gram36_left.bind (run row12112Orientation.signs 3 0x958292868632)) = box12112_29_gram37_run0 := by decide +kernel

private theorem box12112_29_gram37_run : box12112_29_gram36_left.bind (run row12112Orientation.signs 3 0x958292868632) = box12112_29_gram37_run0 :=
  box12112_29_gram37_run0_eq

private def box12112_29_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram37_run0 0 0 2 3 (39830430263416) false).map Grid.toRows)
private def box12112_29_gram37_left : Option (Grid 12) := box12112_29_gram37_leftRows.map Grid.ofRows
private theorem box12112_29_gram37_left_eq : splitChild? row12112Orientation.signs box12112_29_gram37_run0 0 0 2 3 (39830430263416) false = box12112_29_gram37_left := by decide +kernel

private def box12112_29_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram37_run0 0 0 2 3 (39830430263416) true).map Grid.toRows)
private def box12112_29_gram37_right : Option (Grid 12) := box12112_29_gram37_rightRows.map Grid.ofRows
private theorem box12112_29_gram37_right_eq : splitChild? row12112Orientation.signs box12112_29_gram37_run0 0 0 2 3 (39830430263416) true = box12112_29_gram37_right := by decide +kernel

private def box12112_29_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram37_left.bind (run row12112Orientation.signs 6 0x639893655382936286326532))).map Grid.toRows)
private def box12112_29_gram38_run0 : Option (Grid 12) := box12112_29_gram38_run0Rows.map Grid.ofRows
private theorem box12112_29_gram38_run0_eq : (box12112_29_gram37_left.bind (run row12112Orientation.signs 6 0x639893655382936286326532)) = box12112_29_gram38_run0 := by decide +kernel

private theorem box12112_29_gram38_run : box12112_29_gram37_left.bind (run row12112Orientation.signs 6 0x639893655382936286326532) = box12112_29_gram38_run0 :=
  box12112_29_gram38_run0_eq

def box12112_29_gram38 : Tree 12 := .close 6 0x639893655382936286326532
private theorem box12112_29_gram38_checked : box12112_29_gram38.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram37_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram38_run (by decide +kernel)

private def box12112_29_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram37_right.bind (run row12112Orientation.signs 8 0x92869276768392839362863292712130))).map Grid.toRows)
private def box12112_29_gram39_run0 : Option (Grid 12) := box12112_29_gram39_run0Rows.map Grid.ofRows
private theorem box12112_29_gram39_run0_eq : (box12112_29_gram37_right.bind (run row12112Orientation.signs 8 0x92869276768392839362863292712130)) = box12112_29_gram39_run0 := by decide +kernel

private theorem box12112_29_gram39_run : box12112_29_gram37_right.bind (run row12112Orientation.signs 8 0x92869276768392839362863292712130) = box12112_29_gram39_run0 :=
  box12112_29_gram39_run0_eq

def box12112_29_gram39 : Tree 12 := .close 8 0x92869276768392839362863292712130
private theorem box12112_29_gram39_checked : box12112_29_gram39.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram37_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram39_run (by decide +kernel)

def box12112_29_gram37 : Tree 12 := .split 3 0x958292868632 2 3 (39830430263416) box12112_29_gram38 box12112_29_gram39
private theorem box12112_29_gram37_checked : box12112_29_gram37.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram36_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram37_run box12112_29_gram37_left_eq box12112_29_gram37_right_eq box12112_29_gram38_checked box12112_29_gram39_checked

private theorem box12112_29_gram40_run : box12112_29_gram36_right.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram36_right :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram36_right

private def box12112_29_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram36_right 0 0 2 3 (39830430263416) false).map Grid.toRows)
private def box12112_29_gram40_left : Option (Grid 12) := box12112_29_gram40_leftRows.map Grid.ofRows
private theorem box12112_29_gram40_left_eq : splitChild? row12112Orientation.signs box12112_29_gram36_right 0 0 2 3 (39830430263416) false = box12112_29_gram40_left := by decide +kernel

private def box12112_29_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram36_right 0 0 2 3 (39830430263416) true).map Grid.toRows)
private def box12112_29_gram40_right : Option (Grid 12) := box12112_29_gram40_rightRows.map Grid.ofRows
private theorem box12112_29_gram40_right_eq : splitChild? row12112Orientation.signs box12112_29_gram36_right 0 0 2 3 (39830430263416) true = box12112_29_gram40_right := by decide +kernel

private def box12112_29_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram40_left.bind (run row12112Orientation.signs 14 0x98628652829692769285956395829362653292867683728353828632))).map Grid.toRows)
private def box12112_29_gram41_run0 : Option (Grid 12) := box12112_29_gram41_run0Rows.map Grid.ofRows
private theorem box12112_29_gram41_run0_eq : (box12112_29_gram40_left.bind (run row12112Orientation.signs 14 0x98628652829692769285956395829362653292867683728353828632)) = box12112_29_gram41_run0 := by decide +kernel

private theorem box12112_29_gram41_run : box12112_29_gram40_left.bind (run row12112Orientation.signs 14 0x98628652829692769285956395829362653292867683728353828632) = box12112_29_gram41_run0 :=
  box12112_29_gram41_run0_eq

def box12112_29_gram41 : Tree 12 := .close 14 0x98628652829692769285956395829362653292867683728353828632
private theorem box12112_29_gram41_checked : box12112_29_gram41.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram40_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram41_run (by decide +kernel)

private def box12112_29_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram40_right.bind (run row12112Orientation.signs 12 0x928692768693926393629286768392839362863292712130))).map Grid.toRows)
private def box12112_29_gram42_run0 : Option (Grid 12) := box12112_29_gram42_run0Rows.map Grid.ofRows
private theorem box12112_29_gram42_run0_eq : (box12112_29_gram40_right.bind (run row12112Orientation.signs 12 0x928692768693926393629286768392839362863292712130)) = box12112_29_gram42_run0 := by decide +kernel

private theorem box12112_29_gram42_run : box12112_29_gram40_right.bind (run row12112Orientation.signs 12 0x928692768693926393629286768392839362863292712130) = box12112_29_gram42_run0 :=
  box12112_29_gram42_run0_eq

def box12112_29_gram42 : Tree 12 := .close 12 0x928692768693926393629286768392839362863292712130
private theorem box12112_29_gram42_checked : box12112_29_gram42.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram40_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram42_run (by decide +kernel)

def box12112_29_gram40 : Tree 12 := .split 0 0x0 2 3 (39830430263416) box12112_29_gram41 box12112_29_gram42
private theorem box12112_29_gram40_checked : box12112_29_gram40.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram36_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram40_run box12112_29_gram40_left_eq box12112_29_gram40_right_eq box12112_29_gram41_checked box12112_29_gram42_checked

def box12112_29_gram36 : Tree 12 := .split 1 0x7283 3 6 (-84339099666082) box12112_29_gram37 box12112_29_gram40
private theorem box12112_29_gram36_checked : box12112_29_gram36.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram35_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram36_run box12112_29_gram36_left_eq box12112_29_gram36_right_eq box12112_29_gram37_checked box12112_29_gram40_checked

private def box12112_29_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram35_right.bind (run row12112Orientation.signs 32 0x21866194918482648164648342838463426386436482438284324310428342634382843142314031648043104210843140314310403143106132438140318132438121808132428581638632))).map Grid.toRows)
private def box12112_29_gram43_run0 : Option (Grid 12) := box12112_29_gram43_run0Rows.map Grid.ofRows
private theorem box12112_29_gram43_run0_eq : (box12112_29_gram35_right.bind (run row12112Orientation.signs 32 0x21866194918482648164648342838463426386436482438284324310428342634382843142314031648043104210843140314310403143106132438140318132438121808132428581638632)) = box12112_29_gram43_run0 := by decide +kernel

private def box12112_29_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram43_run0.bind (run row12112Orientation.signs 6 0x218661949184826481646483))).map Grid.toRows)
private def box12112_29_gram43_run32 : Option (Grid 12) := box12112_29_gram43_run32Rows.map Grid.ofRows
private theorem box12112_29_gram43_run32_eq : (box12112_29_gram43_run0.bind (run row12112Orientation.signs 6 0x218661949184826481646483)) = box12112_29_gram43_run32 := by decide +kernel

private theorem box12112_29_gram43_run : box12112_29_gram35_right.bind (run row12112Orientation.signs 38 0x21866194918482648164648342838463426386436482438284324310428342634382843142314031648043104210843140314310403143106132438140318132438121808132428581638632) = box12112_29_gram43_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x21866194918482648164648342838463426386436482438284324310428342634382843142314031648043104210843140314310403143106132438140318132438121808132428581638632 box12112_29_gram43_run0_eq (box12112_29_gram43_run32_eq)

def box12112_29_gram43 : Tree 12 := .close 38 0x21866194918482648164648342838463426386436482438284324310428342634382843142314031648043104210843140314310403143106132438140318132438121808132428581638632
private theorem box12112_29_gram43_checked : box12112_29_gram43.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram35_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram43_run (by decide +kernel)

def box12112_29_gram35 : Tree 12 := .split 4 0x6132613060322130 2 8 (-91133635649114) box12112_29_gram36 box12112_29_gram43
private theorem box12112_29_gram35_checked : box12112_29_gram35.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram34_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram35_run box12112_29_gram35_left_eq box12112_29_gram35_right_eq box12112_29_gram36_checked box12112_29_gram43_checked

private def box12112_29_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram34_right.bind (run row12112Orientation.signs 4 0x6132613060322130))).map Grid.toRows)
private def box12112_29_gram44_run0 : Option (Grid 12) := box12112_29_gram44_run0Rows.map Grid.ofRows
private theorem box12112_29_gram44_run0_eq : (box12112_29_gram34_right.bind (run row12112Orientation.signs 4 0x6132613060322130)) = box12112_29_gram44_run0 := by decide +kernel

private theorem box12112_29_gram44_run : box12112_29_gram34_right.bind (run row12112Orientation.signs 4 0x6132613060322130) = box12112_29_gram44_run0 :=
  box12112_29_gram44_run0_eq

private def box12112_29_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram44_run0 0 0 2 8 (-91133635649114) false).map Grid.toRows)
private def box12112_29_gram44_left : Option (Grid 12) := box12112_29_gram44_leftRows.map Grid.ofRows
private theorem box12112_29_gram44_left_eq : splitChild? row12112Orientation.signs box12112_29_gram44_run0 0 0 2 8 (-91133635649114) false = box12112_29_gram44_left := by decide +kernel

private def box12112_29_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram44_run0 0 0 2 8 (-91133635649114) true).map Grid.toRows)
private def box12112_29_gram44_right : Option (Grid 12) := box12112_29_gram44_rightRows.map Grid.ofRows
private theorem box12112_29_gram44_right_eq : splitChild? row12112Orientation.signs box12112_29_gram44_run0 0 0 2 8 (-91133635649114) true = box12112_29_gram44_right := by decide +kernel

private def box12112_29_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram44_left.bind (run row12112Orientation.signs 8 0x92719182813271329271728381638632))).map Grid.toRows)
private def box12112_29_gram45_run0 : Option (Grid 12) := box12112_29_gram45_run0Rows.map Grid.ofRows
private theorem box12112_29_gram45_run0_eq : (box12112_29_gram44_left.bind (run row12112Orientation.signs 8 0x92719182813271329271728381638632)) = box12112_29_gram45_run0 := by decide +kernel

private theorem box12112_29_gram45_run : box12112_29_gram44_left.bind (run row12112Orientation.signs 8 0x92719182813271329271728381638632) = box12112_29_gram45_run0 :=
  box12112_29_gram45_run0_eq

private def box12112_29_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram45_run0 0 0 3 6 (-84339099666082) false).map Grid.toRows)
private def box12112_29_gram45_left : Option (Grid 12) := box12112_29_gram45_leftRows.map Grid.ofRows
private theorem box12112_29_gram45_left_eq : splitChild? row12112Orientation.signs box12112_29_gram45_run0 0 0 3 6 (-84339099666082) false = box12112_29_gram45_left := by decide +kernel

private def box12112_29_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram45_run0 0 0 3 6 (-84339099666082) true).map Grid.toRows)
private def box12112_29_gram45_right : Option (Grid 12) := box12112_29_gram45_rightRows.map Grid.ofRows
private theorem box12112_29_gram45_right_eq : splitChild? row12112Orientation.signs box12112_29_gram45_run0 0 0 3 6 (-84339099666082) true = box12112_29_gram45_right := by decide +kernel

private def box12112_29_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram45_left.bind (run row12112Orientation.signs 13 0x2197729671969276917676839182613092868673863261326032))).map Grid.toRows)
private def box12112_29_gram46_run0 : Option (Grid 12) := box12112_29_gram46_run0Rows.map Grid.ofRows
private theorem box12112_29_gram46_run0_eq : (box12112_29_gram45_left.bind (run row12112Orientation.signs 13 0x2197729671969276917676839182613092868673863261326032)) = box12112_29_gram46_run0 := by decide +kernel

private theorem box12112_29_gram46_run : box12112_29_gram45_left.bind (run row12112Orientation.signs 13 0x2197729671969276917676839182613092868673863261326032) = box12112_29_gram46_run0 :=
  box12112_29_gram46_run0_eq

def box12112_29_gram46 : Tree 12 := .close 13 0x2197729671969276917676839182613092868673863261326032
private theorem box12112_29_gram46_checked : box12112_29_gram46.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram45_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram46_run (by decide +kernel)

private def box12112_29_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram45_right.bind (run row12112Orientation.signs 2 0x92868632))).map Grid.toRows)
private def box12112_29_gram47_run0 : Option (Grid 12) := box12112_29_gram47_run0Rows.map Grid.ofRows
private theorem box12112_29_gram47_run0_eq : (box12112_29_gram45_right.bind (run row12112Orientation.signs 2 0x92868632)) = box12112_29_gram47_run0 := by decide +kernel

private theorem box12112_29_gram47_run : box12112_29_gram45_right.bind (run row12112Orientation.signs 2 0x92868632) = box12112_29_gram47_run0 :=
  box12112_29_gram47_run0_eq

private def box12112_29_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram47_run0 0 0 2 3 (60837041462568) false).map Grid.toRows)
private def box12112_29_gram47_left : Option (Grid 12) := box12112_29_gram47_leftRows.map Grid.ofRows
private theorem box12112_29_gram47_left_eq : splitChild? row12112Orientation.signs box12112_29_gram47_run0 0 0 2 3 (60837041462568) false = box12112_29_gram47_left := by decide +kernel

private def box12112_29_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram47_run0 0 0 2 3 (60837041462568) true).map Grid.toRows)
private def box12112_29_gram47_right : Option (Grid 12) := box12112_29_gram47_rightRows.map Grid.ofRows
private theorem box12112_29_gram47_right_eq : splitChild? row12112Orientation.signs box12112_29_gram47_run0 0 0 2 3 (60837041462568) true = box12112_29_gram47_right := by decide +kernel

private def box12112_29_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram47_left.bind (run row12112Orientation.signs 12 0x928692859563958265825382956293628632653292712130))).map Grid.toRows)
private def box12112_29_gram48_run0 : Option (Grid 12) := box12112_29_gram48_run0Rows.map Grid.ofRows
private theorem box12112_29_gram48_run0_eq : (box12112_29_gram47_left.bind (run row12112Orientation.signs 12 0x928692859563958265825382956293628632653292712130)) = box12112_29_gram48_run0 := by decide +kernel

private theorem box12112_29_gram48_run : box12112_29_gram47_left.bind (run row12112Orientation.signs 12 0x928692859563958265825382956293628632653292712130) = box12112_29_gram48_run0 :=
  box12112_29_gram48_run0_eq

def box12112_29_gram48 : Tree 12 := .close 12 0x928692859563958265825382956293628632653292712130
private theorem box12112_29_gram48_checked : box12112_29_gram48.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram47_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram48_run (by decide +kernel)

private def box12112_29_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram47_right.bind (run row12112Orientation.signs 12 0x927692857683728395635382956293628632653292712130))).map Grid.toRows)
private def box12112_29_gram49_run0 : Option (Grid 12) := box12112_29_gram49_run0Rows.map Grid.ofRows
private theorem box12112_29_gram49_run0_eq : (box12112_29_gram47_right.bind (run row12112Orientation.signs 12 0x927692857683728395635382956293628632653292712130)) = box12112_29_gram49_run0 := by decide +kernel

private theorem box12112_29_gram49_run : box12112_29_gram47_right.bind (run row12112Orientation.signs 12 0x927692857683728395635382956293628632653292712130) = box12112_29_gram49_run0 :=
  box12112_29_gram49_run0_eq

def box12112_29_gram49 : Tree 12 := .close 12 0x927692857683728395635382956293628632653292712130
private theorem box12112_29_gram49_checked : box12112_29_gram49.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram47_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram49_run (by decide +kernel)

def box12112_29_gram47 : Tree 12 := .split 2 0x92868632 2 3 (60837041462568) box12112_29_gram48 box12112_29_gram49
private theorem box12112_29_gram47_checked : box12112_29_gram47.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram45_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram47_run box12112_29_gram47_left_eq box12112_29_gram47_right_eq box12112_29_gram48_checked box12112_29_gram49_checked

def box12112_29_gram45 : Tree 12 := .split 8 0x92719182813271329271728381638632 3 6 (-84339099666082) box12112_29_gram46 box12112_29_gram47
private theorem box12112_29_gram45_checked : box12112_29_gram45.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram44_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram45_run box12112_29_gram45_left_eq box12112_29_gram45_right_eq box12112_29_gram46_checked box12112_29_gram47_checked

private def box12112_29_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram44_right.bind (run row12112Orientation.signs 11 0x92719182518251329286428572835183538286328132))).map Grid.toRows)
private def box12112_29_gram50_run0 : Option (Grid 12) := box12112_29_gram50_run0Rows.map Grid.ofRows
private theorem box12112_29_gram50_run0_eq : (box12112_29_gram44_right.bind (run row12112Orientation.signs 11 0x92719182518251329286428572835183538286328132)) = box12112_29_gram50_run0 := by decide +kernel

private theorem box12112_29_gram50_run : box12112_29_gram44_right.bind (run row12112Orientation.signs 11 0x92719182518251329286428572835183538286328132) = box12112_29_gram50_run0 :=
  box12112_29_gram50_run0_eq

private def box12112_29_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram50_run0 0 0 3 6 (-84339099666082) false).map Grid.toRows)
private def box12112_29_gram50_left : Option (Grid 12) := box12112_29_gram50_leftRows.map Grid.ofRows
private theorem box12112_29_gram50_left_eq : splitChild? row12112Orientation.signs box12112_29_gram50_run0 0 0 3 6 (-84339099666082) false = box12112_29_gram50_left := by decide +kernel

private def box12112_29_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram50_run0 0 0 3 6 (-84339099666082) true).map Grid.toRows)
private def box12112_29_gram50_right : Option (Grid 12) := box12112_29_gram50_rightRows.map Grid.ofRows
private theorem box12112_29_gram50_right_eq : splitChild? row12112Orientation.signs box12112_29_gram50_run0 0 0 3 6 (-84339099666082) true = box12112_29_gram50_right := by decide +kernel

private def box12112_29_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram50_left.bind (run row12112Orientation.signs 11 0x82969285956395829562928393829362928686326532))).map Grid.toRows)
private def box12112_29_gram51_run0 : Option (Grid 12) := box12112_29_gram51_run0Rows.map Grid.ofRows
private theorem box12112_29_gram51_run0_eq : (box12112_29_gram50_left.bind (run row12112Orientation.signs 11 0x82969285956395829562928393829362928686326532)) = box12112_29_gram51_run0 := by decide +kernel

private theorem box12112_29_gram51_run : box12112_29_gram50_left.bind (run row12112Orientation.signs 11 0x82969285956395829562928393829362928686326532) = box12112_29_gram51_run0 :=
  box12112_29_gram51_run0_eq

def box12112_29_gram51 : Tree 12 := .close 11 0x82969285956395829562928393829362928686326532
private theorem box12112_29_gram51_checked : box12112_29_gram51.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram50_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram51_run (by decide +kernel)

private def box12112_29_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram50_right.bind (run row12112Orientation.signs 13 0x4251549895639382956292839362928393629286658286326532))).map Grid.toRows)
private def box12112_29_gram52_run0 : Option (Grid 12) := box12112_29_gram52_run0Rows.map Grid.ofRows
private theorem box12112_29_gram52_run0_eq : (box12112_29_gram50_right.bind (run row12112Orientation.signs 13 0x4251549895639382956292839362928393629286658286326532)) = box12112_29_gram52_run0 := by decide +kernel

private theorem box12112_29_gram52_run : box12112_29_gram50_right.bind (run row12112Orientation.signs 13 0x4251549895639382956292839362928393629286658286326532) = box12112_29_gram52_run0 :=
  box12112_29_gram52_run0_eq

private def box12112_29_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram52_run0 0 0 2 3 (60837041462568) false).map Grid.toRows)
private def box12112_29_gram52_left : Option (Grid 12) := box12112_29_gram52_leftRows.map Grid.ofRows
private theorem box12112_29_gram52_left_eq : splitChild? row12112Orientation.signs box12112_29_gram52_run0 0 0 2 3 (60837041462568) false = box12112_29_gram52_left := by decide +kernel

private def box12112_29_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram52_run0 0 0 2 3 (60837041462568) true).map Grid.toRows)
private def box12112_29_gram52_right : Option (Grid 12) := box12112_29_gram52_rightRows.map Grid.ofRows
private theorem box12112_29_gram52_right_eq : splitChild? row12112Orientation.signs box12112_29_gram52_run0 0 0 2 3 (60837041462568) true = box12112_29_gram52_right := by decide +kernel

private def box12112_29_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram52_left.bind (run row12112Orientation.signs 5 0x84324281843143212130))).map Grid.toRows)
private def box12112_29_gram53_run0 : Option (Grid 12) := box12112_29_gram53_run0Rows.map Grid.ofRows
private theorem box12112_29_gram53_run0_eq : (box12112_29_gram52_left.bind (run row12112Orientation.signs 5 0x84324281843143212130)) = box12112_29_gram53_run0 := by decide +kernel

private theorem box12112_29_gram53_run : box12112_29_gram52_left.bind (run row12112Orientation.signs 5 0x84324281843143212130) = box12112_29_gram53_run0 :=
  box12112_29_gram53_run0_eq

def box12112_29_gram53 : Tree 12 := .close 5 0x84324281843143212130
private theorem box12112_29_gram53_checked : box12112_29_gram53.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram52_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram53_run (by decide +kernel)

private def box12112_29_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram52_right.bind (run row12112Orientation.signs 4 0x8194918284212130))).map Grid.toRows)
private def box12112_29_gram54_run0 : Option (Grid 12) := box12112_29_gram54_run0Rows.map Grid.ofRows
private theorem box12112_29_gram54_run0_eq : (box12112_29_gram52_right.bind (run row12112Orientation.signs 4 0x8194918284212130)) = box12112_29_gram54_run0 := by decide +kernel

private theorem box12112_29_gram54_run : box12112_29_gram52_right.bind (run row12112Orientation.signs 4 0x8194918284212130) = box12112_29_gram54_run0 :=
  box12112_29_gram54_run0_eq

def box12112_29_gram54 : Tree 12 := .close 4 0x8194918284212130
private theorem box12112_29_gram54_checked : box12112_29_gram54.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram52_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram54_run (by decide +kernel)

def box12112_29_gram52 : Tree 12 := .split 13 0x4251549895639382956292839362928393629286658286326532 2 3 (60837041462568) box12112_29_gram53 box12112_29_gram54
private theorem box12112_29_gram52_checked : box12112_29_gram52.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram50_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram52_run box12112_29_gram52_left_eq box12112_29_gram52_right_eq box12112_29_gram53_checked box12112_29_gram54_checked

def box12112_29_gram50 : Tree 12 := .split 11 0x92719182518251329286428572835183538286328132 3 6 (-84339099666082) box12112_29_gram51 box12112_29_gram52
private theorem box12112_29_gram50_checked : box12112_29_gram50.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram44_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram50_run box12112_29_gram50_left_eq box12112_29_gram50_right_eq box12112_29_gram51_checked box12112_29_gram52_checked

def box12112_29_gram44 : Tree 12 := .split 4 0x6132613060322130 2 8 (-91133635649114) box12112_29_gram45 box12112_29_gram50
private theorem box12112_29_gram44_checked : box12112_29_gram44.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram34_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram44_run box12112_29_gram44_left_eq box12112_29_gram44_right_eq box12112_29_gram45_checked box12112_29_gram50_checked

def box12112_29_gram34 : Tree 12 := .split 1 0x8673 2 3 (50333735862992) box12112_29_gram35 box12112_29_gram44
private theorem box12112_29_gram34_checked : box12112_29_gram34.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram26_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram34_run box12112_29_gram34_left_eq box12112_29_gram34_right_eq box12112_29_gram35_checked box12112_29_gram44_checked

def box12112_29_gram26 : Tree 12 := .split 0 0x0 3 6 (-96085840522425) box12112_29_gram27 box12112_29_gram34
private theorem box12112_29_gram26_checked : box12112_29_gram26.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram25_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram26_run box12112_29_gram26_left_eq box12112_29_gram26_right_eq box12112_29_gram27_checked box12112_29_gram34_checked

private def box12112_29_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram25_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_29_gram55_run0 : Option (Grid 12) := box12112_29_gram55_run0Rows.map Grid.ofRows
private theorem box12112_29_gram55_run0_eq : (box12112_29_gram25_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_29_gram55_run0 := by decide +kernel

private theorem box12112_29_gram55_run : box12112_29_gram25_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_29_gram55_run0 :=
  box12112_29_gram55_run0_eq

private def box12112_29_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram55_run0 0 0 3 6 (-96085840522425) false).map Grid.toRows)
private def box12112_29_gram55_left : Option (Grid 12) := box12112_29_gram55_leftRows.map Grid.ofRows
private theorem box12112_29_gram55_left_eq : splitChild? row12112Orientation.signs box12112_29_gram55_run0 0 0 3 6 (-96085840522425) false = box12112_29_gram55_left := by decide +kernel

private def box12112_29_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram55_run0 0 0 3 6 (-96085840522425) true).map Grid.toRows)
private def box12112_29_gram55_right : Option (Grid 12) := box12112_29_gram55_rightRows.map Grid.ofRows
private theorem box12112_29_gram55_right_eq : splitChild? row12112Orientation.signs box12112_29_gram55_run0 0 0 3 6 (-96085840522425) true = box12112_29_gram55_right := by decide +kernel

private theorem box12112_29_gram56_run : box12112_29_gram55_left.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram55_left :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram55_left

private def box12112_29_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram55_left 0 0 2 3 (50333735862992) false).map Grid.toRows)
private def box12112_29_gram56_left : Option (Grid 12) := box12112_29_gram56_leftRows.map Grid.ofRows
private theorem box12112_29_gram56_left_eq : splitChild? row12112Orientation.signs box12112_29_gram55_left 0 0 2 3 (50333735862992) false = box12112_29_gram56_left := by decide +kernel

private def box12112_29_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram55_left 0 0 2 3 (50333735862992) true).map Grid.toRows)
private def box12112_29_gram56_right : Option (Grid 12) := box12112_29_gram56_rightRows.map Grid.ofRows
private theorem box12112_29_gram56_right_eq : splitChild? row12112Orientation.signs box12112_29_gram55_left 0 0 2 3 (50333735862992) true = box12112_29_gram56_right := by decide +kernel

private def box12112_29_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram56_left.bind (run row12112Orientation.signs 8 0x93757532613072838652653260322130))).map Grid.toRows)
private def box12112_29_gram57_run0 : Option (Grid 12) := box12112_29_gram57_run0Rows.map Grid.ofRows
private theorem box12112_29_gram57_run0_eq : (box12112_29_gram56_left.bind (run row12112Orientation.signs 8 0x93757532613072838652653260322130)) = box12112_29_gram57_run0 := by decide +kernel

private theorem box12112_29_gram57_run : box12112_29_gram56_left.bind (run row12112Orientation.signs 8 0x93757532613072838652653260322130) = box12112_29_gram57_run0 :=
  box12112_29_gram57_run0_eq

private def box12112_29_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram57_run0 0 0 2 8 (-49929294992265) false).map Grid.toRows)
private def box12112_29_gram57_left : Option (Grid 12) := box12112_29_gram57_leftRows.map Grid.ofRows
private theorem box12112_29_gram57_left_eq : splitChild? row12112Orientation.signs box12112_29_gram57_run0 0 0 2 8 (-49929294992265) false = box12112_29_gram57_left := by decide +kernel

private def box12112_29_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram57_run0 0 0 2 8 (-49929294992265) true).map Grid.toRows)
private def box12112_29_gram57_right : Option (Grid 12) := box12112_29_gram57_rightRows.map Grid.ofRows
private theorem box12112_29_gram57_right_eq : splitChild? row12112Orientation.signs box12112_29_gram57_run0 0 0 2 8 (-49929294992265) true = box12112_29_gram57_right := by decide +kernel

private def box12112_29_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram57_left.bind (run row12112Orientation.signs 13 0x8431842143212180429892839381918281322180928681638632))).map Grid.toRows)
private def box12112_29_gram58_run0 : Option (Grid 12) := box12112_29_gram58_run0Rows.map Grid.ofRows
private theorem box12112_29_gram58_run0_eq : (box12112_29_gram57_left.bind (run row12112Orientation.signs 13 0x8431842143212180429892839381918281322180928681638632)) = box12112_29_gram58_run0 := by decide +kernel

private theorem box12112_29_gram58_run : box12112_29_gram57_left.bind (run row12112Orientation.signs 13 0x8431842143212180429892839381918281322180928681638632) = box12112_29_gram58_run0 :=
  box12112_29_gram58_run0_eq

def box12112_29_gram58 : Tree 12 := .close 13 0x8431842143212180429892839381918281322180928681638632
private theorem box12112_29_gram58_checked : box12112_29_gram58.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram57_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram58_run (by decide +kernel)

private def box12112_29_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram57_right.bind (run row12112Orientation.signs 6 0x843143212180429892838132))).map Grid.toRows)
private def box12112_29_gram59_run0 : Option (Grid 12) := box12112_29_gram59_run0Rows.map Grid.ofRows
private theorem box12112_29_gram59_run0_eq : (box12112_29_gram57_right.bind (run row12112Orientation.signs 6 0x843143212180429892838132)) = box12112_29_gram59_run0 := by decide +kernel

private theorem box12112_29_gram59_run : box12112_29_gram57_right.bind (run row12112Orientation.signs 6 0x843143212180429892838132) = box12112_29_gram59_run0 :=
  box12112_29_gram59_run0_eq

def box12112_29_gram59 : Tree 12 := .close 6 0x843143212180429892838132
private theorem box12112_29_gram59_checked : box12112_29_gram59.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram57_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram59_run (by decide +kernel)

def box12112_29_gram57 : Tree 12 := .split 8 0x93757532613072838652653260322130 2 8 (-49929294992265) box12112_29_gram58 box12112_29_gram59
private theorem box12112_29_gram57_checked : box12112_29_gram57.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram56_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram57_run box12112_29_gram57_left_eq box12112_29_gram57_right_eq box12112_29_gram58_checked box12112_29_gram59_checked

private def box12112_29_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram56_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130))).map Grid.toRows)
private def box12112_29_gram60_run0 : Option (Grid 12) := box12112_29_gram60_run0Rows.map Grid.ofRows
private theorem box12112_29_gram60_run0_eq : (box12112_29_gram56_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130)) = box12112_29_gram60_run0 := by decide +kernel

private theorem box12112_29_gram60_run : box12112_29_gram56_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130) = box12112_29_gram60_run0 :=
  box12112_29_gram60_run0_eq

def box12112_29_gram60 : Tree 12 := .close 6 0x843184214321421081322130
private theorem box12112_29_gram60_checked : box12112_29_gram60.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram56_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram60_run (by decide +kernel)

def box12112_29_gram56 : Tree 12 := .split 0 0x0 2 3 (50333735862992) box12112_29_gram57 box12112_29_gram60
private theorem box12112_29_gram56_checked : box12112_29_gram56.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram55_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram56_run box12112_29_gram56_left_eq box12112_29_gram56_right_eq box12112_29_gram57_checked box12112_29_gram60_checked

private theorem box12112_29_gram61_run : box12112_29_gram55_right.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram55_right :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram55_right

private def box12112_29_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram55_right 0 0 2 3 (50333735862992) false).map Grid.toRows)
private def box12112_29_gram61_left : Option (Grid 12) := box12112_29_gram61_leftRows.map Grid.ofRows
private theorem box12112_29_gram61_left_eq : splitChild? row12112Orientation.signs box12112_29_gram55_right 0 0 2 3 (50333735862992) false = box12112_29_gram61_left := by decide +kernel

private def box12112_29_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram55_right 0 0 2 3 (50333735862992) true).map Grid.toRows)
private def box12112_29_gram61_right : Option (Grid 12) := box12112_29_gram61_rightRows.map Grid.ofRows
private theorem box12112_29_gram61_right_eq : splitChild? row12112Orientation.signs box12112_29_gram55_right 0 0 2 3 (50333735862992) true = box12112_29_gram61_right := by decide +kernel

private def box12112_29_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram61_left.bind (run row12112Orientation.signs 17 0x84318421432121804298928381322180938692868163863261326130865265322130))).map Grid.toRows)
private def box12112_29_gram62_run0 : Option (Grid 12) := box12112_29_gram62_run0Rows.map Grid.ofRows
private theorem box12112_29_gram62_run0_eq : (box12112_29_gram61_left.bind (run row12112Orientation.signs 17 0x84318421432121804298928381322180938692868163863261326130865265322130)) = box12112_29_gram62_run0 := by decide +kernel

private theorem box12112_29_gram62_run : box12112_29_gram61_left.bind (run row12112Orientation.signs 17 0x84318421432121804298928381322180938692868163863261326130865265322130) = box12112_29_gram62_run0 :=
  box12112_29_gram62_run0_eq

def box12112_29_gram62 : Tree 12 := .close 17 0x84318421432121804298928381322180938692868163863261326130865265322130
private theorem box12112_29_gram62_checked : box12112_29_gram62.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram61_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram62_run (by decide +kernel)

private def box12112_29_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram61_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130))).map Grid.toRows)
private def box12112_29_gram63_run0 : Option (Grid 12) := box12112_29_gram63_run0Rows.map Grid.ofRows
private theorem box12112_29_gram63_run0_eq : (box12112_29_gram61_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130)) = box12112_29_gram63_run0 := by decide +kernel

private theorem box12112_29_gram63_run : box12112_29_gram61_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130) = box12112_29_gram63_run0 :=
  box12112_29_gram63_run0_eq

def box12112_29_gram63 : Tree 12 := .close 6 0x843184214321421081322130
private theorem box12112_29_gram63_checked : box12112_29_gram63.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram61_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram63_run (by decide +kernel)

def box12112_29_gram61 : Tree 12 := .split 0 0x0 2 3 (50333735862992) box12112_29_gram62 box12112_29_gram63
private theorem box12112_29_gram61_checked : box12112_29_gram61.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram55_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram61_run box12112_29_gram61_left_eq box12112_29_gram61_right_eq box12112_29_gram62_checked box12112_29_gram63_checked

def box12112_29_gram55 : Tree 12 := .split 1 0x4285 3 6 (-96085840522425) box12112_29_gram56 box12112_29_gram61
private theorem box12112_29_gram55_checked : box12112_29_gram55.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram25_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram55_run box12112_29_gram55_left_eq box12112_29_gram55_right_eq box12112_29_gram56_checked box12112_29_gram61_checked

def box12112_29_gram25 : Tree 12 := .split 0 0x0 2 8 (-70531465320689) box12112_29_gram26 box12112_29_gram55
private theorem box12112_29_gram25_checked : box12112_29_gram25.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram24_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram25_run box12112_29_gram25_left_eq box12112_29_gram25_right_eq box12112_29_gram26_checked box12112_29_gram55_checked

private def box12112_29_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram24_right.bind (run row12112Orientation.signs 7 0x6532213042103260213086736032))).map Grid.toRows)
private def box12112_29_gram64_run0 : Option (Grid 12) := box12112_29_gram64_run0Rows.map Grid.ofRows
private theorem box12112_29_gram64_run0_eq : (box12112_29_gram24_right.bind (run row12112Orientation.signs 7 0x6532213042103260213086736032)) = box12112_29_gram64_run0 := by decide +kernel

private theorem box12112_29_gram64_run : box12112_29_gram24_right.bind (run row12112Orientation.signs 7 0x6532213042103260213086736032) = box12112_29_gram64_run0 :=
  box12112_29_gram64_run0_eq

private def box12112_29_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram64_run0 0 0 2 8 (-70531465320689) false).map Grid.toRows)
private def box12112_29_gram64_left : Option (Grid 12) := box12112_29_gram64_leftRows.map Grid.ofRows
private theorem box12112_29_gram64_left_eq : splitChild? row12112Orientation.signs box12112_29_gram64_run0 0 0 2 8 (-70531465320689) false = box12112_29_gram64_left := by decide +kernel

private def box12112_29_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram64_run0 0 0 2 8 (-70531465320689) true).map Grid.toRows)
private def box12112_29_gram64_right : Option (Grid 12) := box12112_29_gram64_rightRows.map Grid.ofRows
private theorem box12112_29_gram64_right_eq : splitChild? row12112Orientation.signs box12112_29_gram64_run0 0 0 2 8 (-70531465320689) true = box12112_29_gram64_right := by decide +kernel

private def box12112_29_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram64_left.bind (run row12112Orientation.signs 2 0x72838632))).map Grid.toRows)
private def box12112_29_gram65_run0 : Option (Grid 12) := box12112_29_gram65_run0Rows.map Grid.ofRows
private theorem box12112_29_gram65_run0_eq : (box12112_29_gram64_left.bind (run row12112Orientation.signs 2 0x72838632)) = box12112_29_gram65_run0 := by decide +kernel

private theorem box12112_29_gram65_run : box12112_29_gram64_left.bind (run row12112Orientation.signs 2 0x72838632) = box12112_29_gram65_run0 :=
  box12112_29_gram65_run0_eq

private def box12112_29_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram65_run0 0 0 2 8 (-91133635649114) false).map Grid.toRows)
private def box12112_29_gram65_left : Option (Grid 12) := box12112_29_gram65_leftRows.map Grid.ofRows
private theorem box12112_29_gram65_left_eq : splitChild? row12112Orientation.signs box12112_29_gram65_run0 0 0 2 8 (-91133635649114) false = box12112_29_gram65_left := by decide +kernel

private def box12112_29_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram65_run0 0 0 2 8 (-91133635649114) true).map Grid.toRows)
private def box12112_29_gram65_right : Option (Grid 12) := box12112_29_gram65_rightRows.map Grid.ofRows
private theorem box12112_29_gram65_right_eq : splitChild? row12112Orientation.signs box12112_29_gram65_run0 0 0 2 8 (-91133635649114) true = box12112_29_gram65_right := by decide +kernel

private def box12112_29_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram65_left.bind (run row12112Orientation.signs 9 0x829692858692956292719286728365828632))).map Grid.toRows)
private def box12112_29_gram66_run0 : Option (Grid 12) := box12112_29_gram66_run0Rows.map Grid.ofRows
private theorem box12112_29_gram66_run0_eq : (box12112_29_gram65_left.bind (run row12112Orientation.signs 9 0x829692858692956292719286728365828632)) = box12112_29_gram66_run0 := by decide +kernel

private theorem box12112_29_gram66_run : box12112_29_gram65_left.bind (run row12112Orientation.signs 9 0x829692858692956292719286728365828632) = box12112_29_gram66_run0 :=
  box12112_29_gram66_run0_eq

def box12112_29_gram66 : Tree 12 := .close 9 0x829692858692956292719286728365828632
private theorem box12112_29_gram66_checked : box12112_29_gram66.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram65_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram66_run (by decide +kernel)

private def box12112_29_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram65_right.bind (run row12112Orientation.signs 1 0x9286))).map Grid.toRows)
private def box12112_29_gram67_run0 : Option (Grid 12) := box12112_29_gram67_run0Rows.map Grid.ofRows
private theorem box12112_29_gram67_run0_eq : (box12112_29_gram65_right.bind (run row12112Orientation.signs 1 0x9286)) = box12112_29_gram67_run0 := by decide +kernel

private theorem box12112_29_gram67_run : box12112_29_gram65_right.bind (run row12112Orientation.signs 1 0x9286) = box12112_29_gram67_run0 :=
  box12112_29_gram67_run0_eq

private def box12112_29_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram67_run0 0 0 2 3 (89964456018160) false).map Grid.toRows)
private def box12112_29_gram67_left : Option (Grid 12) := box12112_29_gram67_leftRows.map Grid.ofRows
private theorem box12112_29_gram67_left_eq : splitChild? row12112Orientation.signs box12112_29_gram67_run0 0 0 2 3 (89964456018160) false = box12112_29_gram67_left := by decide +kernel

private def box12112_29_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram67_run0 0 0 2 3 (89964456018160) true).map Grid.toRows)
private def box12112_29_gram67_right : Option (Grid 12) := box12112_29_gram67_rightRows.map Grid.ofRows
private theorem box12112_29_gram67_right_eq : splitChild? row12112Orientation.signs box12112_29_gram67_run0 0 0 2 3 (89964456018160) true = box12112_29_gram67_right := by decide +kernel

private def box12112_29_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram67_left.bind (run row12112Orientation.signs 10 0x8296863282969271918281328173713272832130))).map Grid.toRows)
private def box12112_29_gram68_run0 : Option (Grid 12) := box12112_29_gram68_run0Rows.map Grid.ofRows
private theorem box12112_29_gram68_run0_eq : (box12112_29_gram67_left.bind (run row12112Orientation.signs 10 0x8296863282969271918281328173713272832130)) = box12112_29_gram68_run0 := by decide +kernel

private theorem box12112_29_gram68_run : box12112_29_gram67_left.bind (run row12112Orientation.signs 10 0x8296863282969271918281328173713272832130) = box12112_29_gram68_run0 :=
  box12112_29_gram68_run0_eq

def box12112_29_gram68 : Tree 12 := .close 10 0x8296863282969271918281328173713272832130
private theorem box12112_29_gram68_checked : box12112_29_gram68.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram67_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram68_run (by decide +kernel)

private def box12112_29_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram67_right.bind (run row12112Orientation.signs 11 0x92769285768372837263956286326532927121306320))).map Grid.toRows)
private def box12112_29_gram69_run0 : Option (Grid 12) := box12112_29_gram69_run0Rows.map Grid.ofRows
private theorem box12112_29_gram69_run0_eq : (box12112_29_gram67_right.bind (run row12112Orientation.signs 11 0x92769285768372837263956286326532927121306320)) = box12112_29_gram69_run0 := by decide +kernel

private theorem box12112_29_gram69_run : box12112_29_gram67_right.bind (run row12112Orientation.signs 11 0x92769285768372837263956286326532927121306320) = box12112_29_gram69_run0 :=
  box12112_29_gram69_run0_eq

def box12112_29_gram69 : Tree 12 := .close 11 0x92769285768372837263956286326532927121306320
private theorem box12112_29_gram69_checked : box12112_29_gram69.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram67_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram69_run (by decide +kernel)

def box12112_29_gram67 : Tree 12 := .split 1 0x9286 2 3 (89964456018160) box12112_29_gram68 box12112_29_gram69
private theorem box12112_29_gram67_checked : box12112_29_gram67.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram65_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram67_run box12112_29_gram67_left_eq box12112_29_gram67_right_eq box12112_29_gram68_checked box12112_29_gram69_checked

def box12112_29_gram65 : Tree 12 := .split 2 0x72838632 2 8 (-91133635649114) box12112_29_gram66 box12112_29_gram67
private theorem box12112_29_gram65_checked : box12112_29_gram65.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram64_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram65_run box12112_29_gram65_left_eq box12112_29_gram65_right_eq box12112_29_gram66_checked box12112_29_gram67_checked

private def box12112_29_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram64_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_29_gram70_run0 : Option (Grid 12) := box12112_29_gram70_run0Rows.map Grid.ofRows
private theorem box12112_29_gram70_run0_eq : (box12112_29_gram64_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_29_gram70_run0 := by decide +kernel

private theorem box12112_29_gram70_run : box12112_29_gram64_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_29_gram70_run0 :=
  box12112_29_gram70_run0_eq

private def box12112_29_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram70_run0 0 0 2 8 (-49929294992265) false).map Grid.toRows)
private def box12112_29_gram70_left : Option (Grid 12) := box12112_29_gram70_leftRows.map Grid.ofRows
private theorem box12112_29_gram70_left_eq : splitChild? row12112Orientation.signs box12112_29_gram70_run0 0 0 2 8 (-49929294992265) false = box12112_29_gram70_left := by decide +kernel

private def box12112_29_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram70_run0 0 0 2 8 (-49929294992265) true).map Grid.toRows)
private def box12112_29_gram70_right : Option (Grid 12) := box12112_29_gram70_rightRows.map Grid.ofRows
private theorem box12112_29_gram70_right_eq : splitChild? row12112Orientation.signs box12112_29_gram70_run0 0 0 2 8 (-49929294992265) true = box12112_29_gram70_right := by decide +kernel

private theorem box12112_29_gram71_run : box12112_29_gram70_left.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram70_left :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram70_left

private def box12112_29_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram70_left 0 0 2 3 (89964456018160) false).map Grid.toRows)
private def box12112_29_gram71_left : Option (Grid 12) := box12112_29_gram71_leftRows.map Grid.ofRows
private theorem box12112_29_gram71_left_eq : splitChild? row12112Orientation.signs box12112_29_gram70_left 0 0 2 3 (89964456018160) false = box12112_29_gram71_left := by decide +kernel

private def box12112_29_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram70_left 0 0 2 3 (89964456018160) true).map Grid.toRows)
private def box12112_29_gram71_right : Option (Grid 12) := box12112_29_gram71_rightRows.map Grid.ofRows
private theorem box12112_29_gram71_right_eq : splitChild? row12112Orientation.signs box12112_29_gram70_left 0 0 2 3 (89964456018160) true = box12112_29_gram71_right := by decide +kernel

private def box12112_29_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram71_left.bind (run row12112Orientation.signs 11 0x84214280423042108453538281328032403143212130))).map Grid.toRows)
private def box12112_29_gram72_run0 : Option (Grid 12) := box12112_29_gram72_run0Rows.map Grid.ofRows
private theorem box12112_29_gram72_run0_eq : (box12112_29_gram71_left.bind (run row12112Orientation.signs 11 0x84214280423042108453538281328032403143212130)) = box12112_29_gram72_run0 := by decide +kernel

private theorem box12112_29_gram72_run : box12112_29_gram71_left.bind (run row12112Orientation.signs 11 0x84214280423042108453538281328032403143212130) = box12112_29_gram72_run0 :=
  box12112_29_gram72_run0_eq

def box12112_29_gram72 : Tree 12 := .close 11 0x84214280423042108453538281328032403143212130
private theorem box12112_29_gram72_checked : box12112_29_gram72.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram71_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram72_run (by decide +kernel)

private def box12112_29_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram71_right.bind (run row12112Orientation.signs 9 0x843184214321326042108132603221306320))).map Grid.toRows)
private def box12112_29_gram73_run0 : Option (Grid 12) := box12112_29_gram73_run0Rows.map Grid.ofRows
private theorem box12112_29_gram73_run0_eq : (box12112_29_gram71_right.bind (run row12112Orientation.signs 9 0x843184214321326042108132603221306320)) = box12112_29_gram73_run0 := by decide +kernel

private theorem box12112_29_gram73_run : box12112_29_gram71_right.bind (run row12112Orientation.signs 9 0x843184214321326042108132603221306320) = box12112_29_gram73_run0 :=
  box12112_29_gram73_run0_eq

def box12112_29_gram73 : Tree 12 := .close 9 0x843184214321326042108132603221306320
private theorem box12112_29_gram73_checked : box12112_29_gram73.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram71_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram73_run (by decide +kernel)

def box12112_29_gram71 : Tree 12 := .split 0 0x0 2 3 (89964456018160) box12112_29_gram72 box12112_29_gram73
private theorem box12112_29_gram71_checked : box12112_29_gram71.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram70_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram71_run box12112_29_gram71_left_eq box12112_29_gram71_right_eq box12112_29_gram72_checked box12112_29_gram73_checked

private def box12112_29_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram70_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132))).map Grid.toRows)
private def box12112_29_gram74_run0 : Option (Grid 12) := box12112_29_gram74_run0Rows.map Grid.ofRows
private theorem box12112_29_gram74_run0_eq : (box12112_29_gram70_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132)) = box12112_29_gram74_run0 := by decide +kernel

private theorem box12112_29_gram74_run : box12112_29_gram70_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132) = box12112_29_gram74_run0 :=
  box12112_29_gram74_run0_eq

def box12112_29_gram74 : Tree 12 := .close 8 0x80418431403184214321402142858132
private theorem box12112_29_gram74_checked : box12112_29_gram74.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram70_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram74_run (by decide +kernel)

def box12112_29_gram70 : Tree 12 := .split 1 0x4285 2 8 (-49929294992265) box12112_29_gram71 box12112_29_gram74
private theorem box12112_29_gram70_checked : box12112_29_gram70.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram64_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram70_run box12112_29_gram70_left_eq box12112_29_gram70_right_eq box12112_29_gram71_checked box12112_29_gram74_checked

def box12112_29_gram64 : Tree 12 := .split 7 0x6532213042103260213086736032 2 8 (-70531465320689) box12112_29_gram65 box12112_29_gram70
private theorem box12112_29_gram64_checked : box12112_29_gram64.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram24_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram64_run box12112_29_gram64_left_eq box12112_29_gram64_right_eq box12112_29_gram65_checked box12112_29_gram70_checked

def box12112_29_gram24 : Tree 12 := .split 1 0x7263 2 3 (71340347062144) box12112_29_gram25 box12112_29_gram64
private theorem box12112_29_gram24_checked : box12112_29_gram24.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram20_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram24_run box12112_29_gram24_left_eq box12112_29_gram24_right_eq box12112_29_gram25_checked box12112_29_gram64_checked

def box12112_29_gram20 : Tree 12 := .split 0 0x0 3 6 (-119579322235112) box12112_29_gram21 box12112_29_gram24
private theorem box12112_29_gram20_checked : box12112_29_gram20.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram2_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram20_run box12112_29_gram20_left_eq box12112_29_gram20_right_eq box12112_29_gram21_checked box12112_29_gram24_checked

def box12112_29_gram2 : Tree 12 := .split 4 0x3260603232606032 2 8 (-111735805977538) box12112_29_gram3 box12112_29_gram20
theorem box12112_29_gram2_checked : box12112_29_gram2.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram2_run box12112_29_gram2_left_eq box12112_29_gram2_right_eq box12112_29_gram3_checked box12112_29_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
