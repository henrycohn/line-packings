module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11156 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11156_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11156Pattern row11156Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box11156_5_start : Option (Grid 12) := box11156_5_startRows.map Grid.ofRows
private theorem box11156_5_start_eq : (some (angleStart row11156Pattern row11156Cuts (205635062673177, 206004498580110))) = box11156_5_start := by decide +kernel

private def box11156_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_5_start.bind (run row11156Orientation.signs 1 0xa042))).map Grid.toRows)
private def box11156_5_gram0_run0 : Option (Grid 12) := box11156_5_gram0_run0Rows.map Grid.ofRows
private theorem box11156_5_gram0_run0_eq : (box11156_5_start.bind (run row11156Orientation.signs 1 0xa042)) = box11156_5_gram0_run0 := by decide +kernel

private theorem box11156_5_gram0_run : box11156_5_start.bind (run row11156Orientation.signs 1 0xa042) = box11156_5_gram0_run0 :=
  box11156_5_gram0_run0_eq

private def box11156_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_5_gram0_run0 0 0 3 6 (112494026408898) false).map Grid.toRows)
private def box11156_5_gram0_left : Option (Grid 12) := box11156_5_gram0_leftRows.map Grid.ofRows
private theorem box11156_5_gram0_left_eq : splitChild? row11156Orientation.signs box11156_5_gram0_run0 0 0 3 6 (112494026408898) false = box11156_5_gram0_left := by decide +kernel

private def box11156_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_5_gram0_run0 0 0 3 6 (112494026408898) true).map Grid.toRows)
private def box11156_5_gram0_right : Option (Grid 12) := box11156_5_gram0_rightRows.map Grid.ofRows
private theorem box11156_5_gram0_right_eq : splitChild? row11156Orientation.signs box11156_5_gram0_run0 0 0 3 6 (112494026408898) true = box11156_5_gram0_right := by decide +kernel

private theorem box11156_5_gram1_run : box11156_5_gram0_left.bind (run row11156Orientation.signs 0 0x0) = box11156_5_gram0_left :=
  run_from_zero row11156Orientation.signs 0 box11156_5_gram0_left

private def box11156_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_5_gram0_left 0 0 3 4 (101186307127954) false).map Grid.toRows)
private def box11156_5_gram1_left : Option (Grid 12) := box11156_5_gram1_leftRows.map Grid.ofRows
private theorem box11156_5_gram1_left_eq : splitChild? row11156Orientation.signs box11156_5_gram0_left 0 0 3 4 (101186307127954) false = box11156_5_gram1_left := by decide +kernel

private def box11156_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_5_gram0_left 0 0 3 4 (101186307127954) true).map Grid.toRows)
private def box11156_5_gram1_right : Option (Grid 12) := box11156_5_gram1_rightRows.map Grid.ofRows
private theorem box11156_5_gram1_right_eq : splitChild? row11156Orientation.signs box11156_5_gram0_left 0 0 3 4 (101186307127954) true = box11156_5_gram1_right := by decide +kernel

private def box11156_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_5_gram1_left.bind (run row11156Orientation.signs 1 0x3210))).map Grid.toRows)
private def box11156_5_gram2_run0 : Option (Grid 12) := box11156_5_gram2_run0Rows.map Grid.ofRows
private theorem box11156_5_gram2_run0_eq : (box11156_5_gram1_left.bind (run row11156Orientation.signs 1 0x3210)) = box11156_5_gram2_run0 := by decide +kernel

private theorem box11156_5_gram2_run : box11156_5_gram1_left.bind (run row11156Orientation.signs 1 0x3210) = box11156_5_gram2_run0 :=
  box11156_5_gram2_run0_eq

private def box11156_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_5_gram2_run0 0 0 3 6 (65738790323292) false).map Grid.toRows)
private def box11156_5_gram2_left : Option (Grid 12) := box11156_5_gram2_leftRows.map Grid.ofRows
private theorem box11156_5_gram2_left_eq : splitChild? row11156Orientation.signs box11156_5_gram2_run0 0 0 3 6 (65738790323292) false = box11156_5_gram2_left := by decide +kernel

private def box11156_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_5_gram2_run0 0 0 3 6 (65738790323292) true).map Grid.toRows)
private def box11156_5_gram2_right : Option (Grid 12) := box11156_5_gram2_rightRows.map Grid.ofRows
private theorem box11156_5_gram2_right_eq : splitChild? row11156Orientation.signs box11156_5_gram2_run0 0 0 3 6 (65738790323292) true = box11156_5_gram2_right := by decide +kernel

private theorem box11156_5_gram3_run : box11156_5_gram2_left.bind (run row11156Orientation.signs 0 0x0) = box11156_5_gram2_left :=
  run_from_zero row11156Orientation.signs 0 box11156_5_gram2_left

private def box11156_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_5_gram2_left 0 0 3 4 (60084930682820) false).map Grid.toRows)
private def box11156_5_gram3_left : Option (Grid 12) := box11156_5_gram3_leftRows.map Grid.ofRows
private theorem box11156_5_gram3_left_eq : splitChild? row11156Orientation.signs box11156_5_gram2_left 0 0 3 4 (60084930682820) false = box11156_5_gram3_left := by decide +kernel

private def box11156_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_5_gram2_left 0 0 3 4 (60084930682820) true).map Grid.toRows)
private def box11156_5_gram3_right : Option (Grid 12) := box11156_5_gram3_rightRows.map Grid.ofRows
private theorem box11156_5_gram3_right_eq : splitChild? row11156Orientation.signs box11156_5_gram2_left 0 0 3 4 (60084930682820) true = box11156_5_gram3_right := by decide +kernel

private def box11156_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_5_gram3_left.bind (run row11156Orientation.signs 3 0x324021404031))).map Grid.toRows)
private def box11156_5_gram4_run0 : Option (Grid 12) := box11156_5_gram4_run0Rows.map Grid.ofRows
private theorem box11156_5_gram4_run0_eq : (box11156_5_gram3_left.bind (run row11156Orientation.signs 3 0x324021404031)) = box11156_5_gram4_run0 := by decide +kernel

private theorem box11156_5_gram4_run : box11156_5_gram3_left.bind (run row11156Orientation.signs 3 0x324021404031) = box11156_5_gram4_run0 :=
  box11156_5_gram4_run0_eq

private def box11156_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_5_gram4_run0 0 0 3 6 (42361172280489) false).map Grid.toRows)
private def box11156_5_gram4_left : Option (Grid 12) := box11156_5_gram4_leftRows.map Grid.ofRows
private theorem box11156_5_gram4_left_eq : splitChild? row11156Orientation.signs box11156_5_gram4_run0 0 0 3 6 (42361172280489) false = box11156_5_gram4_left := by decide +kernel

private def box11156_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_5_gram4_run0 0 0 3 6 (42361172280489) true).map Grid.toRows)
private def box11156_5_gram4_right : Option (Grid 12) := box11156_5_gram4_rightRows.map Grid.ofRows
private theorem box11156_5_gram4_right_eq : splitChild? row11156Orientation.signs box11156_5_gram4_run0 0 0 3 6 (42361172280489) true = box11156_5_gram4_right := by decide +kernel

private def box11156_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_5_gram4_left.bind (run row11156Orientation.signs 32 0x43a2a341a23143baa398a3b5b4a5a2544263b3425342a142321054bab4a542632163b4322130321054ba42632163b43221303210426321632130321093642163))).map Grid.toRows)
private def box11156_5_gram5_run0 : Option (Grid 12) := box11156_5_gram5_run0Rows.map Grid.ofRows
private theorem box11156_5_gram5_run0_eq : (box11156_5_gram4_left.bind (run row11156Orientation.signs 32 0x43a2a341a23143baa398a3b5b4a5a2544263b3425342a142321054bab4a542632163b4322130321054ba42632163b43221303210426321632130321093642163)) = box11156_5_gram5_run0 := by decide +kernel

private theorem box11156_5_gram5_run : box11156_5_gram4_left.bind (run row11156Orientation.signs 32 0x43a2a341a23143baa398a3b5b4a5a2544263b3425342a142321054bab4a542632163b4322130321054ba42632163b43221303210426321632130321093642163) = box11156_5_gram5_run0 :=
  box11156_5_gram5_run0_eq

def box11156_5_gram5 : Tree 12 := .close 32 0x43a2a341a23143baa398a3b5b4a5a2544263b3425342a142321054bab4a542632163b4322130321054ba42632163b43221303210426321632130321093642163
private theorem box11156_5_gram5_checked : box11156_5_gram5.checkToFrom row11156Orientation.signs (fun _ => false) box11156_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box11156_5_gram5_run (by decide +kernel)

private def box11156_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_5_gram4_right.bind (run row11156Orientation.signs 1 0x9364))).map Grid.toRows)
private def box11156_5_gram6_run0 : Option (Grid 12) := box11156_5_gram6_run0Rows.map Grid.ofRows
private theorem box11156_5_gram6_run0_eq : (box11156_5_gram4_right.bind (run row11156Orientation.signs 1 0x9364)) = box11156_5_gram6_run0 := by decide +kernel

private theorem box11156_5_gram6_run : box11156_5_gram4_right.bind (run row11156Orientation.signs 1 0x9364) = box11156_5_gram6_run0 :=
  box11156_5_gram6_run0_eq

private def box11156_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_5_gram6_run0 0 0 3 4 (39534242460253) false).map Grid.toRows)
private def box11156_5_gram6_left : Option (Grid 12) := box11156_5_gram6_leftRows.map Grid.ofRows
private theorem box11156_5_gram6_left_eq : splitChild? row11156Orientation.signs box11156_5_gram6_run0 0 0 3 4 (39534242460253) false = box11156_5_gram6_left := by decide +kernel

private def box11156_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_5_gram6_run0 0 0 3 4 (39534242460253) true).map Grid.toRows)
private def box11156_5_gram6_right : Option (Grid 12) := box11156_5_gram6_rightRows.map Grid.ofRows
private theorem box11156_5_gram6_right_eq : splitChild? row11156Orientation.signs box11156_5_gram6_run0 0 0 3 4 (39534242460253) true = box11156_5_gram6_right := by decide +kernel

private def box11156_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_5_gram6_left.bind (run row11156Orientation.signs 14 0xa643a631a398a310a198a09881939031a39493649164914381436143))).map Grid.toRows)
private def box11156_5_gram7_run0 : Option (Grid 12) := box11156_5_gram7_run0Rows.map Grid.ofRows
private theorem box11156_5_gram7_run0_eq : (box11156_5_gram6_left.bind (run row11156Orientation.signs 14 0xa643a631a398a310a198a09881939031a39493649164914381436143)) = box11156_5_gram7_run0 := by decide +kernel

private theorem box11156_5_gram7_run : box11156_5_gram6_left.bind (run row11156Orientation.signs 14 0xa643a631a398a310a198a09881939031a39493649164914381436143) = box11156_5_gram7_run0 :=
  box11156_5_gram7_run0_eq

def box11156_5_gram7 : Tree 12 := .close 14 0xa643a631a398a310a198a09881939031a39493649164914381436143
private theorem box11156_5_gram7_checked : box11156_5_gram7.checkToFrom row11156Orientation.signs (fun _ => false) box11156_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box11156_5_gram7_run (by decide +kernel)

private def box11156_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_5_gram6_right.bind (run row11156Orientation.signs 9 0xa398a341a340a140a0989364904390414031))).map Grid.toRows)
private def box11156_5_gram8_run0 : Option (Grid 12) := box11156_5_gram8_run0Rows.map Grid.ofRows
private theorem box11156_5_gram8_run0_eq : (box11156_5_gram6_right.bind (run row11156Orientation.signs 9 0xa398a341a340a140a0989364904390414031)) = box11156_5_gram8_run0 := by decide +kernel

private theorem box11156_5_gram8_run : box11156_5_gram6_right.bind (run row11156Orientation.signs 9 0xa398a341a340a140a0989364904390414031) = box11156_5_gram8_run0 :=
  box11156_5_gram8_run0_eq

def box11156_5_gram8 : Tree 12 := .close 9 0xa398a341a340a140a0989364904390414031
private theorem box11156_5_gram8_checked : box11156_5_gram8.checkToFrom row11156Orientation.signs (fun _ => false) box11156_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box11156_5_gram8_run (by decide +kernel)

def box11156_5_gram6 : Tree 12 := .split 1 0x9364 3 4 (39534242460253) box11156_5_gram7 box11156_5_gram8
private theorem box11156_5_gram6_checked : box11156_5_gram6.checkToFrom row11156Orientation.signs (fun _ => false) box11156_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box11156_5_gram6_run box11156_5_gram6_left_eq box11156_5_gram6_right_eq box11156_5_gram7_checked box11156_5_gram8_checked

def box11156_5_gram4 : Tree 12 := .split 3 0x324021404031 3 6 (42361172280489) box11156_5_gram5 box11156_5_gram6
private theorem box11156_5_gram4_checked : box11156_5_gram4.checkToFrom row11156Orientation.signs (fun _ => false) box11156_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box11156_5_gram4_run box11156_5_gram4_left_eq box11156_5_gram4_right_eq box11156_5_gram5_checked box11156_5_gram6_checked

private def box11156_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_5_gram3_right.bind (run row11156Orientation.signs 6 0xa142213032409364a3424031))).map Grid.toRows)
private def box11156_5_gram9_run0 : Option (Grid 12) := box11156_5_gram9_run0Rows.map Grid.ofRows
private theorem box11156_5_gram9_run0_eq : (box11156_5_gram3_right.bind (run row11156Orientation.signs 6 0xa142213032409364a3424031)) = box11156_5_gram9_run0 := by decide +kernel

private theorem box11156_5_gram9_run : box11156_5_gram3_right.bind (run row11156Orientation.signs 6 0xa142213032409364a3424031) = box11156_5_gram9_run0 :=
  box11156_5_gram9_run0_eq

private def box11156_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_5_gram9_run0 0 0 3 6 (42361172280489) false).map Grid.toRows)
private def box11156_5_gram9_left : Option (Grid 12) := box11156_5_gram9_leftRows.map Grid.ofRows
private theorem box11156_5_gram9_left_eq : splitChild? row11156Orientation.signs box11156_5_gram9_run0 0 0 3 6 (42361172280489) false = box11156_5_gram9_left := by decide +kernel

private def box11156_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_5_gram9_run0 0 0 3 6 (42361172280489) true).map Grid.toRows)
private def box11156_5_gram9_right : Option (Grid 12) := box11156_5_gram9_rightRows.map Grid.ofRows
private theorem box11156_5_gram9_right_eq : splitChild? row11156Orientation.signs box11156_5_gram9_run0 0 0 3 6 (42361172280489) true = box11156_5_gram9_right := by decide +kernel

private def box11156_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_5_gram9_left.bind (run row11156Orientation.signs 3 0xa14293642163))).map Grid.toRows)
private def box11156_5_gram10_run0 : Option (Grid 12) := box11156_5_gram10_run0Rows.map Grid.ofRows
private theorem box11156_5_gram10_run0_eq : (box11156_5_gram9_left.bind (run row11156Orientation.signs 3 0xa14293642163)) = box11156_5_gram10_run0 := by decide +kernel

private theorem box11156_5_gram10_run : box11156_5_gram9_left.bind (run row11156Orientation.signs 3 0xa14293642163) = box11156_5_gram10_run0 :=
  box11156_5_gram10_run0_eq

private def box11156_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_5_gram10_run0 0 0 3 4 (80635618905387) false).map Grid.toRows)
private def box11156_5_gram10_left : Option (Grid 12) := box11156_5_gram10_leftRows.map Grid.ofRows
private theorem box11156_5_gram10_left_eq : splitChild? row11156Orientation.signs box11156_5_gram10_run0 0 0 3 4 (80635618905387) false = box11156_5_gram10_left := by decide +kernel

private def box11156_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_5_gram10_run0 0 0 3 4 (80635618905387) true).map Grid.toRows)
private def box11156_5_gram10_right : Option (Grid 12) := box11156_5_gram10_rightRows.map Grid.ofRows
private theorem box11156_5_gram10_right_eq : splitChild? row11156Orientation.signs box11156_5_gram10_run0 0 0 3 4 (80635618905387) true = box11156_5_gram10_right := by decide +kernel

private def box11156_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_5_gram10_left.bind (run row11156Orientation.signs 11 0x30a993a890a8a398a09893649043a341a04190414031))).map Grid.toRows)
private def box11156_5_gram11_run0 : Option (Grid 12) := box11156_5_gram11_run0Rows.map Grid.ofRows
private theorem box11156_5_gram11_run0_eq : (box11156_5_gram10_left.bind (run row11156Orientation.signs 11 0x30a993a890a8a398a09893649043a341a04190414031)) = box11156_5_gram11_run0 := by decide +kernel

private theorem box11156_5_gram11_run : box11156_5_gram10_left.bind (run row11156Orientation.signs 11 0x30a993a890a8a398a09893649043a341a04190414031) = box11156_5_gram11_run0 :=
  box11156_5_gram11_run0_eq

def box11156_5_gram11 : Tree 12 := .close 11 0x30a993a890a8a398a09893649043a341a04190414031
private theorem box11156_5_gram11_checked : box11156_5_gram11.checkToFrom row11156Orientation.signs (fun _ => false) box11156_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box11156_5_gram11_run (by decide +kernel)

private def box11156_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_5_gram10_right.bind (run row11156Orientation.signs 6 0x906393a89364a342a3414231))).map Grid.toRows)
private def box11156_5_gram12_run0 : Option (Grid 12) := box11156_5_gram12_run0Rows.map Grid.ofRows
private theorem box11156_5_gram12_run0_eq : (box11156_5_gram10_right.bind (run row11156Orientation.signs 6 0x906393a89364a342a3414231)) = box11156_5_gram12_run0 := by decide +kernel

private theorem box11156_5_gram12_run : box11156_5_gram10_right.bind (run row11156Orientation.signs 6 0x906393a89364a342a3414231) = box11156_5_gram12_run0 :=
  box11156_5_gram12_run0_eq

def box11156_5_gram12 : Tree 12 := .close 6 0x906393a89364a342a3414231
private theorem box11156_5_gram12_checked : box11156_5_gram12.checkToFrom row11156Orientation.signs (fun _ => false) box11156_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box11156_5_gram12_run (by decide +kernel)

def box11156_5_gram10 : Tree 12 := .split 3 0xa14293642163 3 4 (80635618905387) box11156_5_gram11 box11156_5_gram12
private theorem box11156_5_gram10_checked : box11156_5_gram10.checkToFrom row11156Orientation.signs (fun _ => false) box11156_5_gram9_left = true :=
  Tree.checkToFrom_split_eq box11156_5_gram10_run box11156_5_gram10_left_eq box11156_5_gram10_right_eq box11156_5_gram11_checked box11156_5_gram12_checked

private def box11156_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_5_gram9_right.bind (run row11156Orientation.signs 7 0x9243936292439362924393626031))).map Grid.toRows)
private def box11156_5_gram13_run0 : Option (Grid 12) := box11156_5_gram13_run0Rows.map Grid.ofRows
private theorem box11156_5_gram13_run0_eq : (box11156_5_gram9_right.bind (run row11156Orientation.signs 7 0x9243936292439362924393626031)) = box11156_5_gram13_run0 := by decide +kernel

private theorem box11156_5_gram13_run : box11156_5_gram9_right.bind (run row11156Orientation.signs 7 0x9243936292439362924393626031) = box11156_5_gram13_run0 :=
  box11156_5_gram13_run0_eq

private def box11156_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_5_gram13_run0 0 0 3 4 (80635618905387) false).map Grid.toRows)
private def box11156_5_gram13_left : Option (Grid 12) := box11156_5_gram13_leftRows.map Grid.ofRows
private theorem box11156_5_gram13_left_eq : splitChild? row11156Orientation.signs box11156_5_gram13_run0 0 0 3 4 (80635618905387) false = box11156_5_gram13_left := by decide +kernel

private def box11156_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_5_gram13_run0 0 0 3 4 (80635618905387) true).map Grid.toRows)
private def box11156_5_gram13_right : Option (Grid 12) := box11156_5_gram13_rightRows.map Grid.ofRows
private theorem box11156_5_gram13_right_eq : splitChild? row11156Orientation.signs box11156_5_gram13_run0 0 0 3 4 (80635618905387) true = box11156_5_gram13_right := by decide +kernel

private def box11156_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_5_gram13_left.bind (run row11156Orientation.signs 11 0xa398a341a340a140a098936490439062603290414031))).map Grid.toRows)
private def box11156_5_gram14_run0 : Option (Grid 12) := box11156_5_gram14_run0Rows.map Grid.ofRows
private theorem box11156_5_gram14_run0_eq : (box11156_5_gram13_left.bind (run row11156Orientation.signs 11 0xa398a341a340a140a098936490439062603290414031)) = box11156_5_gram14_run0 := by decide +kernel

private theorem box11156_5_gram14_run : box11156_5_gram13_left.bind (run row11156Orientation.signs 11 0xa398a341a340a140a098936490439062603290414031) = box11156_5_gram14_run0 :=
  box11156_5_gram14_run0_eq

def box11156_5_gram14 : Tree 12 := .close 11 0xa398a341a340a140a098936490439062603290414031
private theorem box11156_5_gram14_checked : box11156_5_gram14.checkToFrom row11156Orientation.signs (fun _ => false) box11156_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box11156_5_gram14_run (by decide +kernel)

private def box11156_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_5_gram13_right.bind (run row11156Orientation.signs 17 0xa341a130a398a098a19793649143904393629062a3426032a341a041904140313240))).map Grid.toRows)
private def box11156_5_gram15_run0 : Option (Grid 12) := box11156_5_gram15_run0Rows.map Grid.ofRows
private theorem box11156_5_gram15_run0_eq : (box11156_5_gram13_right.bind (run row11156Orientation.signs 17 0xa341a130a398a098a19793649143904393629062a3426032a341a041904140313240)) = box11156_5_gram15_run0 := by decide +kernel

private theorem box11156_5_gram15_run : box11156_5_gram13_right.bind (run row11156Orientation.signs 17 0xa341a130a398a098a19793649143904393629062a3426032a341a041904140313240) = box11156_5_gram15_run0 :=
  box11156_5_gram15_run0_eq

def box11156_5_gram15 : Tree 12 := .close 17 0xa341a130a398a098a19793649143904393629062a3426032a341a041904140313240
private theorem box11156_5_gram15_checked : box11156_5_gram15.checkToFrom row11156Orientation.signs (fun _ => false) box11156_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box11156_5_gram15_run (by decide +kernel)

def box11156_5_gram13 : Tree 12 := .split 7 0x9243936292439362924393626031 3 4 (80635618905387) box11156_5_gram14 box11156_5_gram15
private theorem box11156_5_gram13_checked : box11156_5_gram13.checkToFrom row11156Orientation.signs (fun _ => false) box11156_5_gram9_right = true :=
  Tree.checkToFrom_split_eq box11156_5_gram13_run box11156_5_gram13_left_eq box11156_5_gram13_right_eq box11156_5_gram14_checked box11156_5_gram15_checked

def box11156_5_gram9 : Tree 12 := .split 6 0xa142213032409364a3424031 3 6 (42361172280489) box11156_5_gram10 box11156_5_gram13
private theorem box11156_5_gram9_checked : box11156_5_gram9.checkToFrom row11156Orientation.signs (fun _ => false) box11156_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box11156_5_gram9_run box11156_5_gram9_left_eq box11156_5_gram9_right_eq box11156_5_gram10_checked box11156_5_gram13_checked

def box11156_5_gram3 : Tree 12 := .split 0 0x0 3 4 (60084930682820) box11156_5_gram4 box11156_5_gram9
private theorem box11156_5_gram3_checked : box11156_5_gram3.checkToFrom row11156Orientation.signs (fun _ => false) box11156_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box11156_5_gram3_run box11156_5_gram3_left_eq box11156_5_gram3_right_eq box11156_5_gram4_checked box11156_5_gram9_checked

private theorem box11156_5_gram16_run : box11156_5_gram2_right.bind (run row11156Orientation.signs 0 0x0) = box11156_5_gram2_right :=
  run_from_zero row11156Orientation.signs 0 box11156_5_gram2_right

private def box11156_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_5_gram2_right 0 0 3 4 (60084930682820) false).map Grid.toRows)
private def box11156_5_gram16_left : Option (Grid 12) := box11156_5_gram16_leftRows.map Grid.ofRows
private theorem box11156_5_gram16_left_eq : splitChild? row11156Orientation.signs box11156_5_gram2_right 0 0 3 4 (60084930682820) false = box11156_5_gram16_left := by decide +kernel

private def box11156_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_5_gram2_right 0 0 3 4 (60084930682820) true).map Grid.toRows)
private def box11156_5_gram16_right : Option (Grid 12) := box11156_5_gram16_rightRows.map Grid.ofRows
private theorem box11156_5_gram16_right_eq : splitChild? row11156Orientation.signs box11156_5_gram2_right 0 0 3 4 (60084930682820) true = box11156_5_gram16_right := by decide +kernel

private theorem box11156_5_gram17_run : box11156_5_gram16_left.bind (run row11156Orientation.signs 0 0x0) = box11156_5_gram16_left :=
  run_from_zero row11156Orientation.signs 0 box11156_5_gram16_left

private def box11156_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_5_gram16_left 0 0 3 6 (89116408366095) false).map Grid.toRows)
private def box11156_5_gram17_left : Option (Grid 12) := box11156_5_gram17_leftRows.map Grid.ofRows
private theorem box11156_5_gram17_left_eq : splitChild? row11156Orientation.signs box11156_5_gram16_left 0 0 3 6 (89116408366095) false = box11156_5_gram17_left := by decide +kernel

private def box11156_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_5_gram16_left 0 0 3 6 (89116408366095) true).map Grid.toRows)
private def box11156_5_gram17_right : Option (Grid 12) := box11156_5_gram17_rightRows.map Grid.ofRows
private theorem box11156_5_gram17_right_eq : splitChild? row11156Orientation.signs box11156_5_gram16_left 0 0 3 6 (89116408366095) true = box11156_5_gram17_right := by decide +kernel

private def box11156_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_5_gram17_left.bind (run row11156Orientation.signs 2 0x91439364))).map Grid.toRows)
private def box11156_5_gram18_run0 : Option (Grid 12) := box11156_5_gram18_run0Rows.map Grid.ofRows
private theorem box11156_5_gram18_run0_eq : (box11156_5_gram17_left.bind (run row11156Orientation.signs 2 0x91439364)) = box11156_5_gram18_run0 := by decide +kernel

private theorem box11156_5_gram18_run : box11156_5_gram17_left.bind (run row11156Orientation.signs 2 0x91439364) = box11156_5_gram18_run0 :=
  box11156_5_gram18_run0_eq

private def box11156_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_5_gram18_run0 0 0 3 4 (39534242460253) false).map Grid.toRows)
private def box11156_5_gram18_left : Option (Grid 12) := box11156_5_gram18_leftRows.map Grid.ofRows
private theorem box11156_5_gram18_left_eq : splitChild? row11156Orientation.signs box11156_5_gram18_run0 0 0 3 4 (39534242460253) false = box11156_5_gram18_left := by decide +kernel

private def box11156_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_5_gram18_run0 0 0 3 4 (39534242460253) true).map Grid.toRows)
private def box11156_5_gram18_right : Option (Grid 12) := box11156_5_gram18_rightRows.map Grid.ofRows
private theorem box11156_5_gram18_right_eq : splitChild? row11156Orientation.signs box11156_5_gram18_run0 0 0 3 4 (39534242460253) true = box11156_5_gram18_right := by decide +kernel

private def box11156_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_5_gram18_left.bind (run row11156Orientation.signs 10 0xa380a08484933240a09893649043a34190414031))).map Grid.toRows)
private def box11156_5_gram19_run0 : Option (Grid 12) := box11156_5_gram19_run0Rows.map Grid.ofRows
private theorem box11156_5_gram19_run0_eq : (box11156_5_gram18_left.bind (run row11156Orientation.signs 10 0xa380a08484933240a09893649043a34190414031)) = box11156_5_gram19_run0 := by decide +kernel

private theorem box11156_5_gram19_run : box11156_5_gram18_left.bind (run row11156Orientation.signs 10 0xa380a08484933240a09893649043a34190414031) = box11156_5_gram19_run0 :=
  box11156_5_gram19_run0_eq

private def box11156_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_5_gram19_run0 0 0 3 6 (77427599344693) false).map Grid.toRows)
private def box11156_5_gram19_left : Option (Grid 12) := box11156_5_gram19_leftRows.map Grid.ofRows
private theorem box11156_5_gram19_left_eq : splitChild? row11156Orientation.signs box11156_5_gram19_run0 0 0 3 6 (77427599344693) false = box11156_5_gram19_left := by decide +kernel

private def box11156_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_5_gram19_run0 0 0 3 6 (77427599344693) true).map Grid.toRows)
private def box11156_5_gram19_right : Option (Grid 12) := box11156_5_gram19_rightRows.map Grid.ofRows
private theorem box11156_5_gram19_right_eq : splitChild? row11156Orientation.signs box11156_5_gram19_run0 0 0 3 6 (77427599344693) true = box11156_5_gram19_right := by decide +kernel

private def box11156_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_5_gram19_left.bind (run row11156Orientation.signs 24 0xa28682a5a285825486a3a8638463a263a6438243a361326054ba86a9b4a68493a163a943a6436031a398936461436043))).map Grid.toRows)
private def box11156_5_gram20_run0 : Option (Grid 12) := box11156_5_gram20_run0Rows.map Grid.ofRows
private theorem box11156_5_gram20_run0_eq : (box11156_5_gram19_left.bind (run row11156Orientation.signs 24 0xa28682a5a285825486a3a8638463a263a6438243a361326054ba86a9b4a68493a163a943a6436031a398936461436043)) = box11156_5_gram20_run0 := by decide +kernel

private theorem box11156_5_gram20_run : box11156_5_gram19_left.bind (run row11156Orientation.signs 24 0xa28682a5a285825486a3a8638463a263a6438243a361326054ba86a9b4a68493a163a943a6436031a398936461436043) = box11156_5_gram20_run0 :=
  box11156_5_gram20_run0_eq

def box11156_5_gram20 : Tree 12 := .close 24 0xa28682a5a285825486a3a8638463a263a6438243a361326054ba86a9b4a68493a163a943a6436031a398936461436043
private theorem box11156_5_gram20_checked : box11156_5_gram20.checkToFrom row11156Orientation.signs (fun _ => false) box11156_5_gram19_left = true :=
  Tree.checkToFrom_close_eq box11156_5_gram20_run (by decide +kernel)

private def box11156_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_5_gram19_right.bind (run row11156Orientation.signs 31 0x32b6b376b2a5a254b673a263b342b632a361324054bab4a6b4a5b2a542a5a254a263a643a36154baa163a643b432b3a46194a6939143a398b4a593645463))).map Grid.toRows)
private def box11156_5_gram21_run0 : Option (Grid 12) := box11156_5_gram21_run0Rows.map Grid.ofRows
private theorem box11156_5_gram21_run0_eq : (box11156_5_gram19_right.bind (run row11156Orientation.signs 31 0x32b6b376b2a5a254b673a263b342b632a361324054bab4a6b4a5b2a542a5a254a263a643a36154baa163a643b432b3a46194a6939143a398b4a593645463)) = box11156_5_gram21_run0 := by decide +kernel

private theorem box11156_5_gram21_run : box11156_5_gram19_right.bind (run row11156Orientation.signs 31 0x32b6b376b2a5a254b673a263b342b632a361324054bab4a6b4a5b2a542a5a254a263a643a36154baa163a643b432b3a46194a6939143a398b4a593645463) = box11156_5_gram21_run0 :=
  box11156_5_gram21_run0_eq

def box11156_5_gram21 : Tree 12 := .close 31 0x32b6b376b2a5a254b673a263b342b632a361324054bab4a6b4a5b2a542a5a254a263a643a36154baa163a643b432b3a46194a6939143a398b4a593645463
private theorem box11156_5_gram21_checked : box11156_5_gram21.checkToFrom row11156Orientation.signs (fun _ => false) box11156_5_gram19_right = true :=
  Tree.checkToFrom_close_eq box11156_5_gram21_run (by decide +kernel)

def box11156_5_gram19 : Tree 12 := .split 10 0xa380a08484933240a09893649043a34190414031 3 6 (77427599344693) box11156_5_gram20 box11156_5_gram21
private theorem box11156_5_gram19_checked : box11156_5_gram19.checkToFrom row11156Orientation.signs (fun _ => false) box11156_5_gram18_left = true :=
  Tree.checkToFrom_split_eq box11156_5_gram19_run box11156_5_gram19_left_eq box11156_5_gram19_right_eq box11156_5_gram20_checked box11156_5_gram21_checked

private def box11156_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_5_gram18_right.bind (run row11156Orientation.signs 25 0x42a5a2b342b3b273b372b342a341a340a14032b7b376a0848493b6737263b342b6323240a098b4a593645463904390414031))).map Grid.toRows)
private def box11156_5_gram22_run0 : Option (Grid 12) := box11156_5_gram22_run0Rows.map Grid.ofRows
private theorem box11156_5_gram22_run0_eq : (box11156_5_gram18_right.bind (run row11156Orientation.signs 25 0x42a5a2b342b3b273b372b342a341a340a14032b7b376a0848493b6737263b342b6323240a098b4a593645463904390414031)) = box11156_5_gram22_run0 := by decide +kernel

private theorem box11156_5_gram22_run : box11156_5_gram18_right.bind (run row11156Orientation.signs 25 0x42a5a2b342b3b273b372b342a341a340a14032b7b376a0848493b6737263b342b6323240a098b4a593645463904390414031) = box11156_5_gram22_run0 :=
  box11156_5_gram22_run0_eq

def box11156_5_gram22 : Tree 12 := .close 25 0x42a5a2b342b3b273b372b342a341a340a14032b7b376a0848493b6737263b342b6323240a098b4a593645463904390414031
private theorem box11156_5_gram22_checked : box11156_5_gram22.checkToFrom row11156Orientation.signs (fun _ => false) box11156_5_gram18_right = true :=
  Tree.checkToFrom_close_eq box11156_5_gram22_run (by decide +kernel)

def box11156_5_gram18 : Tree 12 := .split 2 0x91439364 3 4 (39534242460253) box11156_5_gram19 box11156_5_gram22
private theorem box11156_5_gram18_checked : box11156_5_gram18.checkToFrom row11156Orientation.signs (fun _ => false) box11156_5_gram17_left = true :=
  Tree.checkToFrom_split_eq box11156_5_gram18_run box11156_5_gram18_left_eq box11156_5_gram18_right_eq box11156_5_gram19_checked box11156_5_gram22_checked

private theorem box11156_5_gram23_run : box11156_5_gram17_right.bind (run row11156Orientation.signs 0 0x0) = box11156_5_gram17_right :=
  run_from_zero row11156Orientation.signs 0 box11156_5_gram17_right

private def box11156_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_5_gram17_right 0 0 3 4 (39534242460253) false).map Grid.toRows)
private def box11156_5_gram23_left : Option (Grid 12) := box11156_5_gram23_leftRows.map Grid.ofRows
private theorem box11156_5_gram23_left_eq : splitChild? row11156Orientation.signs box11156_5_gram17_right 0 0 3 4 (39534242460253) false = box11156_5_gram23_left := by decide +kernel

private def box11156_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_5_gram17_right 0 0 3 4 (39534242460253) true).map Grid.toRows)
private def box11156_5_gram23_right : Option (Grid 12) := box11156_5_gram23_rightRows.map Grid.ofRows
private theorem box11156_5_gram23_right_eq : splitChild? row11156Orientation.signs box11156_5_gram17_right 0 0 3 4 (39534242460253) true = box11156_5_gram23_right := by decide +kernel

private def box11156_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_5_gram23_left.bind (run row11156Orientation.signs 10 0x7432a09872639043324093646543a34190414031))).map Grid.toRows)
private def box11156_5_gram24_run0 : Option (Grid 12) := box11156_5_gram24_run0Rows.map Grid.ofRows
private theorem box11156_5_gram24_run0_eq : (box11156_5_gram23_left.bind (run row11156Orientation.signs 10 0x7432a09872639043324093646543a34190414031)) = box11156_5_gram24_run0 := by decide +kernel

private theorem box11156_5_gram24_run : box11156_5_gram23_left.bind (run row11156Orientation.signs 10 0x7432a09872639043324093646543a34190414031) = box11156_5_gram24_run0 :=
  box11156_5_gram24_run0_eq

private def box11156_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_5_gram24_run0 0 0 3 6 (100805217387496) false).map Grid.toRows)
private def box11156_5_gram24_left : Option (Grid 12) := box11156_5_gram24_leftRows.map Grid.ofRows
private theorem box11156_5_gram24_left_eq : splitChild? row11156Orientation.signs box11156_5_gram24_run0 0 0 3 6 (100805217387496) false = box11156_5_gram24_left := by decide +kernel

private def box11156_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_5_gram24_run0 0 0 3 6 (100805217387496) true).map Grid.toRows)
private def box11156_5_gram24_right : Option (Grid 12) := box11156_5_gram24_rightRows.map Grid.ofRows
private theorem box11156_5_gram24_right_eq : splitChild? row11156Orientation.signs box11156_5_gram24_run0 0 0 3 6 (100805217387496) true = box11156_5_gram24_right := by decide +kernel

private def box11156_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_5_gram24_left.bind (run row11156Orientation.signs 32 0xb085806550a4b873b0735463a0637063406360b2b3625362b06270625062b052605272b1b62165213240213065ba32b6b1a6b186b2a540a551a450a4a254b1837183b873b673b0735163b36253625062b67165ba54bab4a6b1a681a6a186b4a5b2a5a254b1837183b873b67387638163a643a043b34254bab4a6b4a5b2a5a254b673b342a36154ba86a9b4a6b4a5b2a5a254b673a643a243b342a36154bab4a681a6a186b4a5b6738163a643b3428761a36154ba86a9b4a681a6a186b4a58163a643a36154ba86a9b4a6a163a643a143a39870636031a3806194a0848493b6739143b342b4a5a6749364746354636043))).map Grid.toRows)
private def box11156_5_gram25_run0 : Option (Grid 12) := box11156_5_gram25_run0Rows.map Grid.ofRows
private theorem box11156_5_gram25_run0_eq : (box11156_5_gram24_left.bind (run row11156Orientation.signs 32 0xb085806550a4b873b0735463a0637063406360b2b3625362b06270625062b052605272b1b62165213240213065ba32b6b1a6b186b2a540a551a450a4a254b1837183b873b673b0735163b36253625062b67165ba54bab4a6b1a681a6a186b4a5b2a5a254b1837183b873b67387638163a643a043b34254bab4a6b4a5b2a5a254b673b342a36154ba86a9b4a6b4a5b2a5a254b673a643a243b342a36154bab4a681a6a186b4a5b6738163a643b3428761a36154ba86a9b4a681a6a186b4a58163a643a36154ba86a9b4a6a163a643a143a39870636031a3806194a0848493b6739143b342b4a5a6749364746354636043)) = box11156_5_gram25_run0 := by decide +kernel

private def box11156_5_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_5_gram25_run0.bind (run row11156Orientation.signs 32 0xb085806550a4b873b0735463a0637063406360b2b3625362b06270625062b052605272b1b62165213240213065ba32b6b1a6b186b2a540a551a450a4a254b1837183b873b673b0735163b36253625062b67165ba54bab4a6b1a681a6a186b4a5b2a5a254b1837183b873b67387638163a643a043b34254bab4a6b4a5b2a5a254b673b342a36154ba86a9b4a6b4a5b2a5a254b673a643a243b342a36154bab4a681a6a186b4a5b6738163a643b3428761))).map Grid.toRows)
private def box11156_5_gram25_run32 : Option (Grid 12) := box11156_5_gram25_run32Rows.map Grid.ofRows
private theorem box11156_5_gram25_run32_eq : (box11156_5_gram25_run0.bind (run row11156Orientation.signs 32 0xb085806550a4b873b0735463a0637063406360b2b3625362b06270625062b052605272b1b62165213240213065ba32b6b1a6b186b2a540a551a450a4a254b1837183b873b673b0735163b36253625062b67165ba54bab4a6b1a681a6a186b4a5b2a5a254b1837183b873b67387638163a643a043b34254bab4a6b4a5b2a5a254b673b342a36154ba86a9b4a6b4a5b2a5a254b673a643a243b342a36154bab4a681a6a186b4a5b6738163a643b3428761)) = box11156_5_gram25_run32 := by decide +kernel

private def box11156_5_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_5_gram25_run32.bind (run row11156Orientation.signs 32 0xb085806550a4b873b0735463a0637063406360b2b3625362b06270625062b052605272b1b62165213240213065ba32b6b1a6b186b2a540a551a450a4a254b1837183b873b673b0735163b36253625062b67165ba54bab4a6b1a681a6a186b4a5b2a5a254b1837183b873b67387638163))).map Grid.toRows)
private def box11156_5_gram25_run64 : Option (Grid 12) := box11156_5_gram25_run64Rows.map Grid.ofRows
private theorem box11156_5_gram25_run64_eq : (box11156_5_gram25_run32.bind (run row11156Orientation.signs 32 0xb085806550a4b873b0735463a0637063406360b2b3625362b06270625062b052605272b1b62165213240213065ba32b6b1a6b186b2a540a551a450a4a254b1837183b873b673b0735163b36253625062b67165ba54bab4a6b1a681a6a186b4a5b2a5a254b1837183b873b67387638163)) = box11156_5_gram25_run64 := by decide +kernel

private def box11156_5_gram25_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_5_gram25_run64.bind (run row11156Orientation.signs 24 0xb085806550a4b873b0735463a0637063406360b2b3625362b06270625062b052605272b1b62165213240213065ba32b6))).map Grid.toRows)
private def box11156_5_gram25_run96 : Option (Grid 12) := box11156_5_gram25_run96Rows.map Grid.ofRows
private theorem box11156_5_gram25_run96_eq : (box11156_5_gram25_run64.bind (run row11156Orientation.signs 24 0xb085806550a4b873b0735463a0637063406360b2b3625362b06270625062b052605272b1b62165213240213065ba32b6)) = box11156_5_gram25_run96 := by decide +kernel

private theorem box11156_5_gram25_run : box11156_5_gram24_left.bind (run row11156Orientation.signs 120 0xb085806550a4b873b0735463a0637063406360b2b3625362b06270625062b052605272b1b62165213240213065ba32b6b1a6b186b2a540a551a450a4a254b1837183b873b673b0735163b36253625062b67165ba54bab4a6b1a681a6a186b4a5b2a5a254b1837183b873b67387638163a643a043b34254bab4a6b4a5b2a5a254b673b342a36154ba86a9b4a6b4a5b2a5a254b673a643a243b342a36154bab4a681a6a186b4a5b6738163a643b3428761a36154ba86a9b4a681a6a186b4a58163a643a36154ba86a9b4a6a163a643a143a39870636031a3806194a0848493b6739143b342b4a5a6749364746354636043) = box11156_5_gram25_run96 :=
  run_from_eq row11156Orientation.signs 32 88 0xb085806550a4b873b0735463a0637063406360b2b3625362b06270625062b052605272b1b62165213240213065ba32b6b1a6b186b2a540a551a450a4a254b1837183b873b673b0735163b36253625062b67165ba54bab4a6b1a681a6a186b4a5b2a5a254b1837183b873b67387638163a643a043b34254bab4a6b4a5b2a5a254b673b342a36154ba86a9b4a6b4a5b2a5a254b673a643a243b342a36154bab4a681a6a186b4a5b6738163a643b3428761a36154ba86a9b4a681a6a186b4a58163a643a36154ba86a9b4a6a163a643a143a39870636031a3806194a0848493b6739143b342b4a5a6749364746354636043 box11156_5_gram25_run0_eq (run_from_eq row11156Orientation.signs 32 56 0xb085806550a4b873b0735463a0637063406360b2b3625362b06270625062b052605272b1b62165213240213065ba32b6b1a6b186b2a540a551a450a4a254b1837183b873b673b0735163b36253625062b67165ba54bab4a6b1a681a6a186b4a5b2a5a254b1837183b873b67387638163a643a043b34254bab4a6b4a5b2a5a254b673b342a36154ba86a9b4a6b4a5b2a5a254b673a643a243b342a36154bab4a681a6a186b4a5b6738163a643b3428761 box11156_5_gram25_run32_eq (run_from_eq row11156Orientation.signs 32 24 0xb085806550a4b873b0735463a0637063406360b2b3625362b06270625062b052605272b1b62165213240213065ba32b6b1a6b186b2a540a551a450a4a254b1837183b873b673b0735163b36253625062b67165ba54bab4a6b1a681a6a186b4a5b2a5a254b1837183b873b67387638163 box11156_5_gram25_run64_eq (box11156_5_gram25_run96_eq)))

def box11156_5_gram25 : Tree 12 := .close 120 0xb085806550a4b873b0735463a0637063406360b2b3625362b06270625062b052605272b1b62165213240213065ba32b6b1a6b186b2a540a551a450a4a254b1837183b873b673b0735163b36253625062b67165ba54bab4a6b1a681a6a186b4a5b2a5a254b1837183b873b67387638163a643a043b34254bab4a6b4a5b2a5a254b673b342a36154ba86a9b4a6b4a5b2a5a254b673a643a243b342a36154bab4a681a6a186b4a5b6738163a643b3428761a36154ba86a9b4a681a6a186b4a58163a643a36154ba86a9b4a6a163a643a143a39870636031a3806194a0848493b6739143b342b4a5a6749364746354636043
private theorem box11156_5_gram25_checked : box11156_5_gram25.checkToFrom row11156Orientation.signs (fun _ => false) box11156_5_gram24_left = true :=
  Tree.checkToFrom_close_eq box11156_5_gram25_run (by decide +kernel)

private def box11156_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_5_gram24_right.bind (run row11156Orientation.signs 3 0x8493b4a55463))).map Grid.toRows)
private def box11156_5_gram26_run0 : Option (Grid 12) := box11156_5_gram26_run0Rows.map Grid.ofRows
private theorem box11156_5_gram26_run0_eq : (box11156_5_gram24_right.bind (run row11156Orientation.signs 3 0x8493b4a55463)) = box11156_5_gram26_run0 := by decide +kernel

private theorem box11156_5_gram26_run : box11156_5_gram24_right.bind (run row11156Orientation.signs 3 0x8493b4a55463) = box11156_5_gram26_run0 :=
  box11156_5_gram26_run0_eq

private def box11156_5_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_5_gram26_run0 0 0 3 4 (29258898348969) false).map Grid.toRows)
private def box11156_5_gram26_left : Option (Grid 12) := box11156_5_gram26_leftRows.map Grid.ofRows
private theorem box11156_5_gram26_left_eq : splitChild? row11156Orientation.signs box11156_5_gram26_run0 0 0 3 4 (29258898348969) false = box11156_5_gram26_left := by decide +kernel

private def box11156_5_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_5_gram26_run0 0 0 3 4 (29258898348969) true).map Grid.toRows)
private def box11156_5_gram26_right : Option (Grid 12) := box11156_5_gram26_rightRows.map Grid.ofRows
private theorem box11156_5_gram26_right_eq : splitChild? row11156Orientation.signs box11156_5_gram26_run0 0 0 3 4 (29258898348969) true = box11156_5_gram26_right := by decide +kernel

private def box11156_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_5_gram26_left.bind (run row11156Orientation.signs 32 0x3261213032b732b6b376b2a5b685a254b873b67387635463b34265218790217065ba86a95186b4a5b2a551a4a164a254a643a2438143726154ba86a9a3986194a684a3648493b673726391439043b342b4323240a674a764936474637063864365436043a3414031))).map Grid.toRows)
private def box11156_5_gram27_run0 : Option (Grid 12) := box11156_5_gram27_run0Rows.map Grid.ofRows
private theorem box11156_5_gram27_run0_eq : (box11156_5_gram26_left.bind (run row11156Orientation.signs 32 0x3261213032b732b6b376b2a5b685a254b873b67387635463b34265218790217065ba86a95186b4a5b2a551a4a164a254a643a2438143726154ba86a9a3986194a684a3648493b673726391439043b342b4323240a674a764936474637063864365436043a3414031)) = box11156_5_gram27_run0 := by decide +kernel

private def box11156_5_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_5_gram27_run0.bind (run row11156Orientation.signs 20 0x3261213032b732b6b376b2a5b685a254b873b67387635463b34265218790217065ba86a95186b4a5))).map Grid.toRows)
private def box11156_5_gram27_run32 : Option (Grid 12) := box11156_5_gram27_run32Rows.map Grid.ofRows
private theorem box11156_5_gram27_run32_eq : (box11156_5_gram27_run0.bind (run row11156Orientation.signs 20 0x3261213032b732b6b376b2a5b685a254b873b67387635463b34265218790217065ba86a95186b4a5)) = box11156_5_gram27_run32 := by decide +kernel

private theorem box11156_5_gram27_run : box11156_5_gram26_left.bind (run row11156Orientation.signs 52 0x3261213032b732b6b376b2a5b685a254b873b67387635463b34265218790217065ba86a95186b4a5b2a551a4a164a254a643a2438143726154ba86a9a3986194a684a3648493b673726391439043b342b4323240a674a764936474637063864365436043a3414031) = box11156_5_gram27_run32 :=
  run_from_eq row11156Orientation.signs 32 20 0x3261213032b732b6b376b2a5b685a254b873b67387635463b34265218790217065ba86a95186b4a5b2a551a4a164a254a643a2438143726154ba86a9a3986194a684a3648493b673726391439043b342b4323240a674a764936474637063864365436043a3414031 box11156_5_gram27_run0_eq (box11156_5_gram27_run32_eq)

def box11156_5_gram27 : Tree 12 := .close 52 0x3261213032b732b6b376b2a5b685a254b873b67387635463b34265218790217065ba86a95186b4a5b2a551a4a164a254a643a2438143726154ba86a9a3986194a684a3648493b673726391439043b342b4323240a674a764936474637063864365436043a3414031
private theorem box11156_5_gram27_checked : box11156_5_gram27.checkToFrom row11156Orientation.signs (fun _ => false) box11156_5_gram26_left = true :=
  Tree.checkToFrom_close_eq box11156_5_gram27_run (by decide +kernel)

private def box11156_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_5_gram26_right.bind (run row11156Orientation.signs 6 0xb2737263b342324032644031))).map Grid.toRows)
private def box11156_5_gram28_run0 : Option (Grid 12) := box11156_5_gram28_run0Rows.map Grid.ofRows
private theorem box11156_5_gram28_run0_eq : (box11156_5_gram26_right.bind (run row11156Orientation.signs 6 0xb2737263b342324032644031)) = box11156_5_gram28_run0 := by decide +kernel

private theorem box11156_5_gram28_run : box11156_5_gram26_right.bind (run row11156Orientation.signs 6 0xb2737263b342324032644031) = box11156_5_gram28_run0 :=
  box11156_5_gram28_run0_eq

def box11156_5_gram28 : Tree 12 := .close 6 0xb2737263b342324032644031
private theorem box11156_5_gram28_checked : box11156_5_gram28.checkToFrom row11156Orientation.signs (fun _ => false) box11156_5_gram26_right = true :=
  Tree.checkToFrom_close_eq box11156_5_gram28_run (by decide +kernel)

def box11156_5_gram26 : Tree 12 := .split 3 0x8493b4a55463 3 4 (29258898348969) box11156_5_gram27 box11156_5_gram28
private theorem box11156_5_gram26_checked : box11156_5_gram26.checkToFrom row11156Orientation.signs (fun _ => false) box11156_5_gram24_right = true :=
  Tree.checkToFrom_split_eq box11156_5_gram26_run box11156_5_gram26_left_eq box11156_5_gram26_right_eq box11156_5_gram27_checked box11156_5_gram28_checked

def box11156_5_gram24 : Tree 12 := .split 10 0x7432a09872639043324093646543a34190414031 3 6 (100805217387496) box11156_5_gram25 box11156_5_gram26
private theorem box11156_5_gram24_checked : box11156_5_gram24.checkToFrom row11156Orientation.signs (fun _ => false) box11156_5_gram23_left = true :=
  Tree.checkToFrom_split_eq box11156_5_gram24_run box11156_5_gram24_left_eq box11156_5_gram24_right_eq box11156_5_gram25_checked box11156_5_gram26_checked

private def box11156_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_5_gram23_right.bind (run row11156Orientation.signs 7 0x32b77263b3423240b4a554634031))).map Grid.toRows)
private def box11156_5_gram29_run0 : Option (Grid 12) := box11156_5_gram29_run0Rows.map Grid.ofRows
private theorem box11156_5_gram29_run0_eq : (box11156_5_gram23_right.bind (run row11156Orientation.signs 7 0x32b77263b3423240b4a554634031)) = box11156_5_gram29_run0 := by decide +kernel

private theorem box11156_5_gram29_run : box11156_5_gram23_right.bind (run row11156Orientation.signs 7 0x32b77263b3423240b4a554634031) = box11156_5_gram29_run0 :=
  box11156_5_gram29_run0_eq

def box11156_5_gram29 : Tree 12 := .close 7 0x32b77263b3423240b4a554634031
private theorem box11156_5_gram29_checked : box11156_5_gram29.checkToFrom row11156Orientation.signs (fun _ => false) box11156_5_gram23_right = true :=
  Tree.checkToFrom_close_eq box11156_5_gram29_run (by decide +kernel)

def box11156_5_gram23 : Tree 12 := .split 0 0x0 3 4 (39534242460253) box11156_5_gram24 box11156_5_gram29
private theorem box11156_5_gram23_checked : box11156_5_gram23.checkToFrom row11156Orientation.signs (fun _ => false) box11156_5_gram17_right = true :=
  Tree.checkToFrom_split_eq box11156_5_gram23_run box11156_5_gram23_left_eq box11156_5_gram23_right_eq box11156_5_gram24_checked box11156_5_gram29_checked

def box11156_5_gram17 : Tree 12 := .split 0 0x0 3 6 (89116408366095) box11156_5_gram18 box11156_5_gram23
private theorem box11156_5_gram17_checked : box11156_5_gram17.checkToFrom row11156Orientation.signs (fun _ => false) box11156_5_gram16_left = true :=
  Tree.checkToFrom_split_eq box11156_5_gram17_run box11156_5_gram17_left_eq box11156_5_gram17_right_eq box11156_5_gram18_checked box11156_5_gram23_checked

private def box11156_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_5_gram16_right.bind (run row11156Orientation.signs 32 0xb2a5a254b27372634263a243a3b243b2b372b342324054ba63b7b376b4a5a25472634263b342b632b43254ba63b7b376b4a5b673b342a342b632b432a34154bab376b4a5b673b63254bab376b673b342b632b4a5b34254bab4a554bab4a54263b432324054ba4263b4323240b4a554634031))).map Grid.toRows)
private def box11156_5_gram30_run0 : Option (Grid 12) := box11156_5_gram30_run0Rows.map Grid.ofRows
private theorem box11156_5_gram30_run0_eq : (box11156_5_gram16_right.bind (run row11156Orientation.signs 32 0xb2a5a254b27372634263a243a3b243b2b372b342324054ba63b7b376b4a5a25472634263b342b632b43254ba63b7b376b4a5b673b342a342b632b432a34154bab376b4a5b673b63254bab376b673b342b632b4a5b34254bab4a554bab4a54263b432324054ba4263b4323240b4a554634031)) = box11156_5_gram30_run0 := by decide +kernel

private def box11156_5_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_5_gram30_run0.bind (run row11156Orientation.signs 25 0xb2a5a254b27372634263a243a3b243b2b372b342324054ba63b7b376b4a5a25472634263b342b632b43254ba63b7b376b4a5))).map Grid.toRows)
private def box11156_5_gram30_run32 : Option (Grid 12) := box11156_5_gram30_run32Rows.map Grid.ofRows
private theorem box11156_5_gram30_run32_eq : (box11156_5_gram30_run0.bind (run row11156Orientation.signs 25 0xb2a5a254b27372634263a243a3b243b2b372b342324054ba63b7b376b4a5a25472634263b342b632b43254ba63b7b376b4a5)) = box11156_5_gram30_run32 := by decide +kernel

private theorem box11156_5_gram30_run : box11156_5_gram16_right.bind (run row11156Orientation.signs 57 0xb2a5a254b27372634263a243a3b243b2b372b342324054ba63b7b376b4a5a25472634263b342b632b43254ba63b7b376b4a5b673b342a342b632b432a34154bab376b4a5b673b63254bab376b673b342b632b4a5b34254bab4a554bab4a54263b432324054ba4263b4323240b4a554634031) = box11156_5_gram30_run32 :=
  run_from_eq row11156Orientation.signs 32 25 0xb2a5a254b27372634263a243a3b243b2b372b342324054ba63b7b376b4a5a25472634263b342b632b43254ba63b7b376b4a5b673b342a342b632b432a34154bab376b4a5b673b63254bab376b673b342b632b4a5b34254bab4a554bab4a54263b432324054ba4263b4323240b4a554634031 box11156_5_gram30_run0_eq (box11156_5_gram30_run32_eq)

def box11156_5_gram30 : Tree 12 := .close 57 0xb2a5a254b27372634263a243a3b243b2b372b342324054ba63b7b376b4a5a25472634263b342b632b43254ba63b7b376b4a5b673b342a342b632b432a34154bab376b4a5b673b63254bab376b673b342b632b4a5b34254bab4a554bab4a54263b432324054ba4263b4323240b4a554634031
private theorem box11156_5_gram30_checked : box11156_5_gram30.checkToFrom row11156Orientation.signs (fun _ => false) box11156_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box11156_5_gram30_run (by decide +kernel)

def box11156_5_gram16 : Tree 12 := .split 0 0x0 3 4 (60084930682820) box11156_5_gram17 box11156_5_gram30
private theorem box11156_5_gram16_checked : box11156_5_gram16.checkToFrom row11156Orientation.signs (fun _ => false) box11156_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box11156_5_gram16_run box11156_5_gram16_left_eq box11156_5_gram16_right_eq box11156_5_gram17_checked box11156_5_gram30_checked

def box11156_5_gram2 : Tree 12 := .split 1 0x3210 3 6 (65738790323292) box11156_5_gram3 box11156_5_gram16
private theorem box11156_5_gram2_checked : box11156_5_gram2.checkToFrom row11156Orientation.signs (fun _ => false) box11156_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box11156_5_gram2_run box11156_5_gram2_left_eq box11156_5_gram2_right_eq box11156_5_gram3_checked box11156_5_gram16_checked

private def box11156_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_5_gram1_right.bind (run row11156Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11156_5_gram31_run0 : Option (Grid 12) := box11156_5_gram31_run0Rows.map Grid.ofRows
private theorem box11156_5_gram31_run0_eq : (box11156_5_gram1_right.bind (run row11156Orientation.signs 1 0x3041)) = box11156_5_gram31_run0 := by decide +kernel

private theorem box11156_5_gram31_run : box11156_5_gram1_right.bind (run row11156Orientation.signs 1 0x3041) = box11156_5_gram31_run0 :=
  box11156_5_gram31_run0_eq

def box11156_5_gram31 : Tree 12 := .close 1 0x3041
private theorem box11156_5_gram31_checked : box11156_5_gram31.checkToFrom row11156Orientation.signs (fun _ => false) box11156_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box11156_5_gram31_run (by decide +kernel)

def box11156_5_gram1 : Tree 12 := .split 0 0x0 3 4 (101186307127954) box11156_5_gram2 box11156_5_gram31
private theorem box11156_5_gram1_checked : box11156_5_gram1.checkToFrom row11156Orientation.signs (fun _ => false) box11156_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box11156_5_gram1_run box11156_5_gram1_left_eq box11156_5_gram1_right_eq box11156_5_gram2_checked box11156_5_gram31_checked

private def box11156_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_5_gram0_right.bind (run row11156Orientation.signs 3 0x436565434361))).map Grid.toRows)
private def box11156_5_gram32_run0 : Option (Grid 12) := box11156_5_gram32_run0Rows.map Grid.ofRows
private theorem box11156_5_gram32_run0_eq : (box11156_5_gram0_right.bind (run row11156Orientation.signs 3 0x436565434361)) = box11156_5_gram32_run0 := by decide +kernel

private theorem box11156_5_gram32_run : box11156_5_gram0_right.bind (run row11156Orientation.signs 3 0x436565434361) = box11156_5_gram32_run0 :=
  box11156_5_gram32_run0_eq

private def box11156_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_5_gram32_run0 0 0 3 4 (70371611478352) false).map Grid.toRows)
private def box11156_5_gram32_left : Option (Grid 12) := box11156_5_gram32_leftRows.map Grid.ofRows
private theorem box11156_5_gram32_left_eq : splitChild? row11156Orientation.signs box11156_5_gram32_run0 0 0 3 4 (70371611478352) false = box11156_5_gram32_left := by decide +kernel

private def box11156_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_5_gram32_run0 0 0 3 4 (70371611478352) true).map Grid.toRows)
private def box11156_5_gram32_right : Option (Grid 12) := box11156_5_gram32_rightRows.map Grid.ofRows
private theorem box11156_5_gram32_right_eq : splitChild? row11156Orientation.signs box11156_5_gram32_run0 0 0 3 4 (70371611478352) true = box11156_5_gram32_right := by decide +kernel

private def box11156_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_5_gram32_left.bind (run row11156Orientation.signs 4 0x3210726121306394))).map Grid.toRows)
private def box11156_5_gram33_run0 : Option (Grid 12) := box11156_5_gram33_run0Rows.map Grid.ofRows
private theorem box11156_5_gram33_run0_eq : (box11156_5_gram32_left.bind (run row11156Orientation.signs 4 0x3210726121306394)) = box11156_5_gram33_run0 := by decide +kernel

private theorem box11156_5_gram33_run : box11156_5_gram32_left.bind (run row11156Orientation.signs 4 0x3210726121306394) = box11156_5_gram33_run0 :=
  box11156_5_gram33_run0_eq

private def box11156_5_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_5_gram33_run0 0 0 3 6 (143714379613592) false).map Grid.toRows)
private def box11156_5_gram33_left : Option (Grid 12) := box11156_5_gram33_leftRows.map Grid.ofRows
private theorem box11156_5_gram33_left_eq : splitChild? row11156Orientation.signs box11156_5_gram33_run0 0 0 3 6 (143714379613592) false = box11156_5_gram33_left := by decide +kernel

private def box11156_5_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_5_gram33_run0 0 0 3 6 (143714379613592) true).map Grid.toRows)
private def box11156_5_gram33_right : Option (Grid 12) := box11156_5_gram33_rightRows.map Grid.ofRows
private theorem box11156_5_gram33_right_eq : splitChild? row11156Orientation.signs box11156_5_gram33_run0 0 0 3 6 (143714379613592) true = box11156_5_gram33_right := by decide +kernel

private theorem box11156_5_gram34_run : box11156_5_gram33_left.bind (run row11156Orientation.signs 0 0x0) = box11156_5_gram33_left :=
  run_from_zero row11156Orientation.signs 0 box11156_5_gram33_left

private def box11156_5_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_5_gram33_left 0 0 3 4 (44677582858019) false).map Grid.toRows)
private def box11156_5_gram34_left : Option (Grid 12) := box11156_5_gram34_leftRows.map Grid.ofRows
private theorem box11156_5_gram34_left_eq : splitChild? row11156Orientation.signs box11156_5_gram33_left 0 0 3 4 (44677582858019) false = box11156_5_gram34_left := by decide +kernel

private def box11156_5_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_5_gram33_left 0 0 3 4 (44677582858019) true).map Grid.toRows)
private def box11156_5_gram34_right : Option (Grid 12) := box11156_5_gram34_rightRows.map Grid.ofRows
private theorem box11156_5_gram34_right_eq : splitChild? row11156Orientation.signs box11156_5_gram33_left 0 0 3 4 (44677582858019) true = box11156_5_gram34_right := by decide +kernel

private def box11156_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_5_gram34_left.bind (run row11156Orientation.signs 4 0x7432726332404031))).map Grid.toRows)
private def box11156_5_gram35_run0 : Option (Grid 12) := box11156_5_gram35_run0Rows.map Grid.ofRows
private theorem box11156_5_gram35_run0_eq : (box11156_5_gram34_left.bind (run row11156Orientation.signs 4 0x7432726332404031)) = box11156_5_gram35_run0 := by decide +kernel

private theorem box11156_5_gram35_run : box11156_5_gram34_left.bind (run row11156Orientation.signs 4 0x7432726332404031) = box11156_5_gram35_run0 :=
  box11156_5_gram35_run0_eq

private def box11156_5_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_5_gram35_run0 0 0 3 6 (128104203011245) false).map Grid.toRows)
private def box11156_5_gram35_left : Option (Grid 12) := box11156_5_gram35_leftRows.map Grid.ofRows
private theorem box11156_5_gram35_left_eq : splitChild? row11156Orientation.signs box11156_5_gram35_run0 0 0 3 6 (128104203011245) false = box11156_5_gram35_left := by decide +kernel

private def box11156_5_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_5_gram35_run0 0 0 3 6 (128104203011245) true).map Grid.toRows)
private def box11156_5_gram35_right : Option (Grid 12) := box11156_5_gram35_rightRows.map Grid.ofRows
private theorem box11156_5_gram35_right_eq : splitChild? row11156Orientation.signs box11156_5_gram35_run0 0 0 3 6 (128104203011245) true = box11156_5_gram35_right := by decide +kernel

private def box11156_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_5_gram35_left.bind (run row11156Orientation.signs 2 0xb4a55463))).map Grid.toRows)
private def box11156_5_gram36_run0 : Option (Grid 12) := box11156_5_gram36_run0Rows.map Grid.ofRows
private theorem box11156_5_gram36_run0_eq : (box11156_5_gram35_left.bind (run row11156Orientation.signs 2 0xb4a55463)) = box11156_5_gram36_run0 := by decide +kernel

private theorem box11156_5_gram36_run : box11156_5_gram35_left.bind (run row11156Orientation.signs 2 0xb4a55463) = box11156_5_gram36_run0 :=
  box11156_5_gram36_run0_eq

private def box11156_5_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_5_gram36_run0 0 0 3 4 (31830568547852) false).map Grid.toRows)
private def box11156_5_gram36_left : Option (Grid 12) := box11156_5_gram36_leftRows.map Grid.ofRows
private theorem box11156_5_gram36_left_eq : splitChild? row11156Orientation.signs box11156_5_gram36_run0 0 0 3 4 (31830568547852) false = box11156_5_gram36_left := by decide +kernel

private def box11156_5_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_5_gram36_run0 0 0 3 4 (31830568547852) true).map Grid.toRows)
private def box11156_5_gram36_right : Option (Grid 12) := box11156_5_gram36_rightRows.map Grid.ofRows
private theorem box11156_5_gram36_right_eq : splitChild? row11156Orientation.signs box11156_5_gram36_run0 0 0 3 4 (31830568547852) true = box11156_5_gram36_right := by decide +kernel

private def box11156_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_5_gram36_left.bind (run row11156Orientation.signs 11 0x7261619484939143b3423240936432646543a3414031))).map Grid.toRows)
private def box11156_5_gram37_run0 : Option (Grid 12) := box11156_5_gram37_run0Rows.map Grid.ofRows
private theorem box11156_5_gram37_run0_eq : (box11156_5_gram36_left.bind (run row11156Orientation.signs 11 0x7261619484939143b3423240936432646543a3414031)) = box11156_5_gram37_run0 := by decide +kernel

private theorem box11156_5_gram37_run : box11156_5_gram36_left.bind (run row11156Orientation.signs 11 0x7261619484939143b3423240936432646543a3414031) = box11156_5_gram37_run0 :=
  box11156_5_gram37_run0_eq

private def box11156_5_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_5_gram37_run0 0 0 3 6 (120299114710071) false).map Grid.toRows)
private def box11156_5_gram37_left : Option (Grid 12) := box11156_5_gram37_leftRows.map Grid.ofRows
private theorem box11156_5_gram37_left_eq : splitChild? row11156Orientation.signs box11156_5_gram37_run0 0 0 3 6 (120299114710071) false = box11156_5_gram37_left := by decide +kernel

private def box11156_5_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_5_gram37_run0 0 0 3 6 (120299114710071) true).map Grid.toRows)
private def box11156_5_gram37_right : Option (Grid 12) := box11156_5_gram37_rightRows.map Grid.ofRows
private theorem box11156_5_gram37_right_eq : splitChild? row11156Orientation.signs box11156_5_gram37_run0 0 0 3 6 (120299114710071) true = box11156_5_gram37_right := by decide +kernel

private def box11156_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_5_gram37_left.bind (run row11156Orientation.signs 32 0xb072b062b03270326032b271726132617230213032b7b1a6b376b685a164b673b073a643b362726186a9a398b8a66194a684a3648493b673b1439143b36286a9a684a674a7649364b673746372637163706386436043))).map Grid.toRows)
private def box11156_5_gram38_run0 : Option (Grid 12) := box11156_5_gram38_run0Rows.map Grid.ofRows
private theorem box11156_5_gram38_run0_eq : (box11156_5_gram37_left.bind (run row11156Orientation.signs 32 0xb072b062b03270326032b271726132617230213032b7b1a6b376b685a164b673b073a643b362726186a9a398b8a66194a684a3648493b673b1439143b36286a9a684a674a7649364b673746372637163706386436043)) = box11156_5_gram38_run0 := by decide +kernel

private def box11156_5_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_5_gram38_run0.bind (run row11156Orientation.signs 11 0xb072b062b03270326032b271726132617230213032b7))).map Grid.toRows)
private def box11156_5_gram38_run32 : Option (Grid 12) := box11156_5_gram38_run32Rows.map Grid.ofRows
private theorem box11156_5_gram38_run32_eq : (box11156_5_gram38_run0.bind (run row11156Orientation.signs 11 0xb072b062b03270326032b271726132617230213032b7)) = box11156_5_gram38_run32 := by decide +kernel

private theorem box11156_5_gram38_run : box11156_5_gram37_left.bind (run row11156Orientation.signs 43 0xb072b062b03270326032b271726132617230213032b7b1a6b376b685a164b673b073a643b362726186a9a398b8a66194a684a3648493b673b1439143b36286a9a684a674a7649364b673746372637163706386436043) = box11156_5_gram38_run32 :=
  run_from_eq row11156Orientation.signs 32 11 0xb072b062b03270326032b271726132617230213032b7b1a6b376b685a164b673b073a643b362726186a9a398b8a66194a684a3648493b673b1439143b36286a9a684a674a7649364b673746372637163706386436043 box11156_5_gram38_run0_eq (box11156_5_gram38_run32_eq)

def box11156_5_gram38 : Tree 12 := .close 43 0xb072b062b03270326032b271726132617230213032b7b1a6b376b685a164b673b073a643b362726186a9a398b8a66194a684a3648493b673b1439143b36286a9a684a674a7649364b673746372637163706386436043
private theorem box11156_5_gram38_checked : box11156_5_gram38.checkToFrom row11156Orientation.signs (fun _ => false) box11156_5_gram37_left = true :=
  Tree.checkToFrom_close_eq box11156_5_gram38_run (by decide +kernel)

private def box11156_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_5_gram37_right.bind (run row11156Orientation.signs 15 0x73b2b372321032b7b376b673b2737263b362b632213032b73264b6737263))).map Grid.toRows)
private def box11156_5_gram39_run0 : Option (Grid 12) := box11156_5_gram39_run0Rows.map Grid.ofRows
private theorem box11156_5_gram39_run0_eq : (box11156_5_gram37_right.bind (run row11156Orientation.signs 15 0x73b2b372321032b7b376b673b2737263b362b632213032b73264b6737263)) = box11156_5_gram39_run0 := by decide +kernel

private theorem box11156_5_gram39_run : box11156_5_gram37_right.bind (run row11156Orientation.signs 15 0x73b2b372321032b7b376b673b2737263b362b632213032b73264b6737263) = box11156_5_gram39_run0 :=
  box11156_5_gram39_run0_eq

def box11156_5_gram39 : Tree 12 := .close 15 0x73b2b372321032b7b376b673b2737263b362b632213032b73264b6737263
private theorem box11156_5_gram39_checked : box11156_5_gram39.checkToFrom row11156Orientation.signs (fun _ => false) box11156_5_gram37_right = true :=
  Tree.checkToFrom_close_eq box11156_5_gram39_run (by decide +kernel)

def box11156_5_gram37 : Tree 12 := .split 11 0x7261619484939143b3423240936432646543a3414031 3 6 (120299114710071) box11156_5_gram38 box11156_5_gram39
private theorem box11156_5_gram37_checked : box11156_5_gram37.checkToFrom row11156Orientation.signs (fun _ => false) box11156_5_gram36_left = true :=
  Tree.checkToFrom_split_eq box11156_5_gram37_run box11156_5_gram37_left_eq box11156_5_gram37_right_eq box11156_5_gram38_checked box11156_5_gram39_checked

private def box11156_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_5_gram36_right.bind (run row11156Orientation.signs 7 0x4032403132404230432032644031))).map Grid.toRows)
private def box11156_5_gram40_run0 : Option (Grid 12) := box11156_5_gram40_run0Rows.map Grid.ofRows
private theorem box11156_5_gram40_run0_eq : (box11156_5_gram36_right.bind (run row11156Orientation.signs 7 0x4032403132404230432032644031)) = box11156_5_gram40_run0 := by decide +kernel

private theorem box11156_5_gram40_run : box11156_5_gram36_right.bind (run row11156Orientation.signs 7 0x4032403132404230432032644031) = box11156_5_gram40_run0 :=
  box11156_5_gram40_run0_eq

def box11156_5_gram40 : Tree 12 := .close 7 0x4032403132404230432032644031
private theorem box11156_5_gram40_checked : box11156_5_gram40.checkToFrom row11156Orientation.signs (fun _ => false) box11156_5_gram36_right = true :=
  Tree.checkToFrom_close_eq box11156_5_gram40_run (by decide +kernel)

def box11156_5_gram36 : Tree 12 := .split 2 0xb4a55463 3 4 (31830568547852) box11156_5_gram37 box11156_5_gram40
private theorem box11156_5_gram36_checked : box11156_5_gram36.checkToFrom row11156Orientation.signs (fun _ => false) box11156_5_gram35_left = true :=
  Tree.checkToFrom_split_eq box11156_5_gram36_run box11156_5_gram36_left_eq box11156_5_gram36_right_eq box11156_5_gram37_checked box11156_5_gram40_checked

private def box11156_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_5_gram35_right.bind (run row11156Orientation.signs 20 0xb183b8738163b372b172b142b132213032b7b2737263b342321032b77263b3422130b4a532645463))).map Grid.toRows)
private def box11156_5_gram41_run0 : Option (Grid 12) := box11156_5_gram41_run0Rows.map Grid.ofRows
private theorem box11156_5_gram41_run0_eq : (box11156_5_gram35_right.bind (run row11156Orientation.signs 20 0xb183b8738163b372b172b142b132213032b7b2737263b342321032b77263b3422130b4a532645463)) = box11156_5_gram41_run0 := by decide +kernel

private theorem box11156_5_gram41_run : box11156_5_gram35_right.bind (run row11156Orientation.signs 20 0xb183b8738163b372b172b142b132213032b7b2737263b342321032b77263b3422130b4a532645463) = box11156_5_gram41_run0 :=
  box11156_5_gram41_run0_eq

def box11156_5_gram41 : Tree 12 := .close 20 0xb183b8738163b372b172b142b132213032b7b2737263b342321032b77263b3422130b4a532645463
private theorem box11156_5_gram41_checked : box11156_5_gram41.checkToFrom row11156Orientation.signs (fun _ => false) box11156_5_gram35_right = true :=
  Tree.checkToFrom_close_eq box11156_5_gram41_run (by decide +kernel)

def box11156_5_gram35 : Tree 12 := .split 4 0x7432726332404031 3 6 (128104203011245) box11156_5_gram36 box11156_5_gram41
private theorem box11156_5_gram35_checked : box11156_5_gram35.checkToFrom row11156Orientation.signs (fun _ => false) box11156_5_gram34_left = true :=
  Tree.checkToFrom_split_eq box11156_5_gram35_run box11156_5_gram35_left_eq box11156_5_gram35_right_eq box11156_5_gram36_checked box11156_5_gram41_checked

private def box11156_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_5_gram34_right.bind (run row11156Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11156_5_gram42_run0 : Option (Grid 12) := box11156_5_gram42_run0Rows.map Grid.ofRows
private theorem box11156_5_gram42_run0_eq : (box11156_5_gram34_right.bind (run row11156Orientation.signs 3 0x432032644031)) = box11156_5_gram42_run0 := by decide +kernel

private theorem box11156_5_gram42_run : box11156_5_gram34_right.bind (run row11156Orientation.signs 3 0x432032644031) = box11156_5_gram42_run0 :=
  box11156_5_gram42_run0_eq

def box11156_5_gram42 : Tree 12 := .close 3 0x432032644031
private theorem box11156_5_gram42_checked : box11156_5_gram42.checkToFrom row11156Orientation.signs (fun _ => false) box11156_5_gram34_right = true :=
  Tree.checkToFrom_close_eq box11156_5_gram42_run (by decide +kernel)

def box11156_5_gram34 : Tree 12 := .split 0 0x0 3 4 (44677582858019) box11156_5_gram35 box11156_5_gram42
private theorem box11156_5_gram34_checked : box11156_5_gram34.checkToFrom row11156Orientation.signs (fun _ => false) box11156_5_gram33_left = true :=
  Tree.checkToFrom_split_eq box11156_5_gram34_run box11156_5_gram34_left_eq box11156_5_gram34_right_eq box11156_5_gram35_checked box11156_5_gram42_checked

private def box11156_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_5_gram33_right.bind (run row11156Orientation.signs 18 0xb2737263b372b34272614321213032106394326421303210b4a543653264546321636543))).map Grid.toRows)
private def box11156_5_gram43_run0 : Option (Grid 12) := box11156_5_gram43_run0Rows.map Grid.ofRows
private theorem box11156_5_gram43_run0_eq : (box11156_5_gram33_right.bind (run row11156Orientation.signs 18 0xb2737263b372b34272614321213032106394326421303210b4a543653264546321636543)) = box11156_5_gram43_run0 := by decide +kernel

private theorem box11156_5_gram43_run : box11156_5_gram33_right.bind (run row11156Orientation.signs 18 0xb2737263b372b34272614321213032106394326421303210b4a543653264546321636543) = box11156_5_gram43_run0 :=
  box11156_5_gram43_run0_eq

def box11156_5_gram43 : Tree 12 := .close 18 0xb2737263b372b34272614321213032106394326421303210b4a543653264546321636543
private theorem box11156_5_gram43_checked : box11156_5_gram43.checkToFrom row11156Orientation.signs (fun _ => false) box11156_5_gram33_right = true :=
  Tree.checkToFrom_close_eq box11156_5_gram43_run (by decide +kernel)

def box11156_5_gram33 : Tree 12 := .split 4 0x3210726121306394 3 6 (143714379613592) box11156_5_gram34 box11156_5_gram43
private theorem box11156_5_gram33_checked : box11156_5_gram33.checkToFrom row11156Orientation.signs (fun _ => false) box11156_5_gram32_left = true :=
  Tree.checkToFrom_split_eq box11156_5_gram33_run box11156_5_gram33_left_eq box11156_5_gram33_right_eq box11156_5_gram34_checked box11156_5_gram43_checked

private def box11156_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_5_gram32_right.bind (run row11156Orientation.signs 2 0x31203264))).map Grid.toRows)
private def box11156_5_gram44_run0 : Option (Grid 12) := box11156_5_gram44_run0Rows.map Grid.ofRows
private theorem box11156_5_gram44_run0_eq : (box11156_5_gram32_right.bind (run row11156Orientation.signs 2 0x31203264)) = box11156_5_gram44_run0 := by decide +kernel

private theorem box11156_5_gram44_run : box11156_5_gram32_right.bind (run row11156Orientation.signs 2 0x31203264) = box11156_5_gram44_run0 :=
  box11156_5_gram44_run0_eq

def box11156_5_gram44 : Tree 12 := .close 2 0x31203264
private theorem box11156_5_gram44_checked : box11156_5_gram44.checkToFrom row11156Orientation.signs (fun _ => false) box11156_5_gram32_right = true :=
  Tree.checkToFrom_close_eq box11156_5_gram44_run (by decide +kernel)

def box11156_5_gram32 : Tree 12 := .split 3 0x436565434361 3 4 (70371611478352) box11156_5_gram33 box11156_5_gram44
private theorem box11156_5_gram32_checked : box11156_5_gram32.checkToFrom row11156Orientation.signs (fun _ => false) box11156_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box11156_5_gram32_run box11156_5_gram32_left_eq box11156_5_gram32_right_eq box11156_5_gram33_checked box11156_5_gram44_checked

def box11156_5_gram0 : Tree 12 := .split 1 0xa042 3 6 (112494026408898) box11156_5_gram1 box11156_5_gram32
private theorem box11156_5_gram0_checked : box11156_5_gram0.checkToFrom row11156Orientation.signs (fun _ => false) box11156_5_start = true :=
  Tree.checkToFrom_split_eq box11156_5_gram0_run box11156_5_gram0_left_eq box11156_5_gram0_right_eq box11156_5_gram1_checked box11156_5_gram32_checked

def box11156_5 : CoherenceTree 12 := .box box11156_5_gram0

theorem box11156_5_checked : box11156_5.withAngles row11156Pattern row11156Orientation.signs row11156Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11156Pattern) (s := row11156Orientation.signs) (cuts := row11156Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box11156_5_gram0)
    box11156_5_start_eq box11156_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
