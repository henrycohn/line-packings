module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12109 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12109_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12109Pattern row12109Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box12109_3_start : Option (Grid 12) := box12109_3_startRows.map Grid.ofRows
private theorem box12109_3_start_eq : (some (angleStart row12109Pattern row12109Cuts (204896190859312, 205265626766245))) = box12109_3_start := by decide +kernel

private def box12109_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_3_start.bind (run row12109Orientation.signs 4 0x321075b891742130))).map Grid.toRows)
private def box12109_3_gram0_run0 : Option (Grid 12) := box12109_3_gram0_run0Rows.map Grid.ofRows
private theorem box12109_3_gram0_run0_eq : (box12109_3_start.bind (run row12109Orientation.signs 4 0x321075b891742130)) = box12109_3_gram0_run0 := by decide +kernel

private theorem box12109_3_gram0_run : box12109_3_start.bind (run row12109Orientation.signs 4 0x321075b891742130) = box12109_3_gram0_run0 :=
  box12109_3_gram0_run0_eq

private def box12109_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_3_gram0_run0 0 0 2 8 (-111046945961444) false).map Grid.toRows)
private def box12109_3_gram0_left : Option (Grid 12) := box12109_3_gram0_leftRows.map Grid.ofRows
private theorem box12109_3_gram0_left_eq : splitChild? row12109Orientation.signs box12109_3_gram0_run0 0 0 2 8 (-111046945961444) false = box12109_3_gram0_left := by decide +kernel

private def box12109_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_3_gram0_run0 0 0 2 8 (-111046945961444) true).map Grid.toRows)
private def box12109_3_gram0_right : Option (Grid 12) := box12109_3_gram0_rightRows.map Grid.ofRows
private theorem box12109_3_gram0_right_eq : splitChild? row12109Orientation.signs box12109_3_gram0_run0 0 0 2 8 (-111046945961444) true = box12109_3_gram0_right := by decide +kernel

private def box12109_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_3_gram0_left.bind (run row12109Orientation.signs 3 0x72b6b2853280))).map Grid.toRows)
private def box12109_3_gram1_run0 : Option (Grid 12) := box12109_3_gram1_run0Rows.map Grid.ofRows
private theorem box12109_3_gram1_run0_eq : (box12109_3_gram0_left.bind (run row12109Orientation.signs 3 0x72b6b2853280)) = box12109_3_gram1_run0 := by decide +kernel

private theorem box12109_3_gram1_run : box12109_3_gram0_left.bind (run row12109Orientation.signs 3 0x72b6b2853280) = box12109_3_gram1_run0 :=
  box12109_3_gram1_run0_eq

private def box12109_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_3_gram1_run0 0 0 2 3 (77820545077853) false).map Grid.toRows)
private def box12109_3_gram1_left : Option (Grid 12) := box12109_3_gram1_leftRows.map Grid.ofRows
private theorem box12109_3_gram1_left_eq : splitChild? row12109Orientation.signs box12109_3_gram1_run0 0 0 2 3 (77820545077853) false = box12109_3_gram1_left := by decide +kernel

private def box12109_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_3_gram1_run0 0 0 2 3 (77820545077853) true).map Grid.toRows)
private def box12109_3_gram1_right : Option (Grid 12) := box12109_3_gram1_rightRows.map Grid.ofRows
private theorem box12109_3_gram1_right_eq : splitChild? row12109Orientation.signs box12109_3_gram1_run0 0 0 2 3 (77820545077853) true = box12109_3_gram1_right := by decide +kernel

private def box12109_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_3_gram1_left.bind (run row12109Orientation.signs 3 0x7283a2532130))).map Grid.toRows)
private def box12109_3_gram2_run0 : Option (Grid 12) := box12109_3_gram2_run0Rows.map Grid.ofRows
private theorem box12109_3_gram2_run0_eq : (box12109_3_gram1_left.bind (run row12109Orientation.signs 3 0x7283a2532130)) = box12109_3_gram2_run0 := by decide +kernel

private theorem box12109_3_gram2_run : box12109_3_gram1_left.bind (run row12109Orientation.signs 3 0x7283a2532130) = box12109_3_gram2_run0 :=
  box12109_3_gram2_run0_eq

private def box12109_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_3_gram2_run0 0 0 2 8 (-158156286363845) false).map Grid.toRows)
private def box12109_3_gram2_left : Option (Grid 12) := box12109_3_gram2_leftRows.map Grid.ofRows
private theorem box12109_3_gram2_left_eq : splitChild? row12109Orientation.signs box12109_3_gram2_run0 0 0 2 8 (-158156286363845) false = box12109_3_gram2_left := by decide +kernel

private def box12109_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_3_gram2_run0 0 0 2 8 (-158156286363845) true).map Grid.toRows)
private def box12109_3_gram2_right : Option (Grid 12) := box12109_3_gram2_rightRows.map Grid.ofRows
private theorem box12109_3_gram2_right_eq : splitChild? row12109Orientation.signs box12109_3_gram2_run0 0 0 2 8 (-158156286363845) true = box12109_3_gram2_right := by decide +kernel

private def box12109_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_3_gram2_left.bind (run row12109Orientation.signs 3 0x429792717283))).map Grid.toRows)
private def box12109_3_gram3_run0 : Option (Grid 12) := box12109_3_gram3_run0Rows.map Grid.ofRows
private theorem box12109_3_gram3_run0_eq : (box12109_3_gram2_left.bind (run row12109Orientation.signs 3 0x429792717283)) = box12109_3_gram3_run0 := by decide +kernel

private theorem box12109_3_gram3_run : box12109_3_gram2_left.bind (run row12109Orientation.signs 3 0x429792717283) = box12109_3_gram3_run0 :=
  box12109_3_gram3_run0_eq

private def box12109_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_3_gram3_run0 0 0 2 3 (47324405117247) false).map Grid.toRows)
private def box12109_3_gram3_left : Option (Grid 12) := box12109_3_gram3_leftRows.map Grid.ofRows
private theorem box12109_3_gram3_left_eq : splitChild? row12109Orientation.signs box12109_3_gram3_run0 0 0 2 3 (47324405117247) false = box12109_3_gram3_left := by decide +kernel

private def box12109_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_3_gram3_run0 0 0 2 3 (47324405117247) true).map Grid.toRows)
private def box12109_3_gram3_right : Option (Grid 12) := box12109_3_gram3_rightRows.map Grid.ofRows
private theorem box12109_3_gram3_right_eq : splitChild? row12109Orientation.signs box12109_3_gram3_run0 0 0 2 3 (47324405117247) true = box12109_3_gram3_right := by decide +kernel

private def box12109_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_3_gram3_left.bind (run row12109Orientation.signs 32 0xb296b962b9719271b195b1a491a4a194b96295b8a9b7b1a7b2969172b962a1325132927151972197b29651a47283a253b4a295829172b962a132927142712130))).map Grid.toRows)
private def box12109_3_gram4_run0 : Option (Grid 12) := box12109_3_gram4_run0Rows.map Grid.ofRows
private theorem box12109_3_gram4_run0_eq : (box12109_3_gram3_left.bind (run row12109Orientation.signs 32 0xb296b962b9719271b195b1a491a4a194b96295b8a9b7b1a7b2969172b962a1325132927151972197b29651a47283a253b4a295829172b962a132927142712130)) = box12109_3_gram4_run0 := by decide +kernel

private theorem box12109_3_gram4_run : box12109_3_gram3_left.bind (run row12109Orientation.signs 32 0xb296b962b9719271b195b1a491a4a194b96295b8a9b7b1a7b2969172b962a1325132927151972197b29651a47283a253b4a295829172b962a132927142712130) = box12109_3_gram4_run0 :=
  box12109_3_gram4_run0_eq

def box12109_3_gram4 : Tree 12 := .close 32 0xb296b962b9719271b195b1a491a4a194b96295b8a9b7b1a7b2969172b962a1325132927151972197b29651a47283a253b4a295829172b962a132927142712130
private theorem box12109_3_gram4_checked : box12109_3_gram4.checkToFrom row12109Orientation.signs (fun _ => false) box12109_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box12109_3_gram4_run (by decide +kernel)

private def box12109_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_3_gram3_right.bind (run row12109Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12109_3_gram5_run0 : Option (Grid 12) := box12109_3_gram5_run0Rows.map Grid.ofRows
private theorem box12109_3_gram5_run0_eq : (box12109_3_gram3_right.bind (run row12109Orientation.signs 1 0x8032)) = box12109_3_gram5_run0 := by decide +kernel

private theorem box12109_3_gram5_run : box12109_3_gram3_right.bind (run row12109Orientation.signs 1 0x8032) = box12109_3_gram5_run0 :=
  box12109_3_gram5_run0_eq

def box12109_3_gram5 : Tree 12 := .close 1 0x8032
private theorem box12109_3_gram5_checked : box12109_3_gram5.checkToFrom row12109Orientation.signs (fun _ => false) box12109_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box12109_3_gram5_run (by decide +kernel)

def box12109_3_gram3 : Tree 12 := .split 3 0x429792717283 2 3 (47324405117247) box12109_3_gram4 box12109_3_gram5
private theorem box12109_3_gram3_checked : box12109_3_gram3.checkToFrom row12109Orientation.signs (fun _ => false) box12109_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box12109_3_gram3_run box12109_3_gram3_left_eq box12109_3_gram3_right_eq box12109_3_gram4_checked box12109_3_gram5_checked

private def box12109_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_3_gram2_right.bind (run row12109Orientation.signs 2 0x92b6b285))).map Grid.toRows)
private def box12109_3_gram6_run0 : Option (Grid 12) := box12109_3_gram6_run0Rows.map Grid.ofRows
private theorem box12109_3_gram6_run0_eq : (box12109_3_gram2_right.bind (run row12109Orientation.signs 2 0x92b6b285)) = box12109_3_gram6_run0 := by decide +kernel

private theorem box12109_3_gram6_run : box12109_3_gram2_right.bind (run row12109Orientation.signs 2 0x92b6b285) = box12109_3_gram6_run0 :=
  box12109_3_gram6_run0_eq

private def box12109_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_3_gram6_run0 0 0 2 3 (47324405117247) false).map Grid.toRows)
private def box12109_3_gram6_left : Option (Grid 12) := box12109_3_gram6_leftRows.map Grid.ofRows
private theorem box12109_3_gram6_left_eq : splitChild? row12109Orientation.signs box12109_3_gram6_run0 0 0 2 3 (47324405117247) false = box12109_3_gram6_left := by decide +kernel

private def box12109_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_3_gram6_run0 0 0 2 3 (47324405117247) true).map Grid.toRows)
private def box12109_3_gram6_right : Option (Grid 12) := box12109_3_gram6_rightRows.map Grid.ofRows
private theorem box12109_3_gram6_right_eq : splitChild? row12109Orientation.signs box12109_3_gram6_run0 0 0 2 3 (47324405117247) true = box12109_3_gram6_right := by decide +kernel

private def box12109_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_3_gram6_left.bind (run row12109Orientation.signs 23 0xb296b953b37293727291927195b8728591a4b962a13275b995b8a9b7b296b9629271b2967283a253958292712130))).map Grid.toRows)
private def box12109_3_gram7_run0 : Option (Grid 12) := box12109_3_gram7_run0Rows.map Grid.ofRows
private theorem box12109_3_gram7_run0_eq : (box12109_3_gram6_left.bind (run row12109Orientation.signs 23 0xb296b953b37293727291927195b8728591a4b962a13275b995b8a9b7b296b9629271b2967283a253958292712130)) = box12109_3_gram7_run0 := by decide +kernel

private theorem box12109_3_gram7_run : box12109_3_gram6_left.bind (run row12109Orientation.signs 23 0xb296b953b37293727291927195b8728591a4b962a13275b995b8a9b7b296b9629271b2967283a253958292712130) = box12109_3_gram7_run0 :=
  box12109_3_gram7_run0_eq

def box12109_3_gram7 : Tree 12 := .close 23 0xb296b953b37293727291927195b8728591a4b962a13275b995b8a9b7b296b9629271b2967283a253958292712130
private theorem box12109_3_gram7_checked : box12109_3_gram7.checkToFrom row12109Orientation.signs (fun _ => false) box12109_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box12109_3_gram7_run (by decide +kernel)

private def box12109_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_3_gram6_right.bind (run row12109Orientation.signs 3 0x738272912130))).map Grid.toRows)
private def box12109_3_gram8_run0 : Option (Grid 12) := box12109_3_gram8_run0Rows.map Grid.ofRows
private theorem box12109_3_gram8_run0_eq : (box12109_3_gram6_right.bind (run row12109Orientation.signs 3 0x738272912130)) = box12109_3_gram8_run0 := by decide +kernel

private theorem box12109_3_gram8_run : box12109_3_gram6_right.bind (run row12109Orientation.signs 3 0x738272912130) = box12109_3_gram8_run0 :=
  box12109_3_gram8_run0_eq

def box12109_3_gram8 : Tree 12 := .close 3 0x738272912130
private theorem box12109_3_gram8_checked : box12109_3_gram8.checkToFrom row12109Orientation.signs (fun _ => false) box12109_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box12109_3_gram8_run (by decide +kernel)

def box12109_3_gram6 : Tree 12 := .split 2 0x92b6b285 2 3 (47324405117247) box12109_3_gram7 box12109_3_gram8
private theorem box12109_3_gram6_checked : box12109_3_gram6.checkToFrom row12109Orientation.signs (fun _ => false) box12109_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box12109_3_gram6_run box12109_3_gram6_left_eq box12109_3_gram6_right_eq box12109_3_gram7_checked box12109_3_gram8_checked

def box12109_3_gram2 : Tree 12 := .split 3 0x7283a2532130 2 8 (-158156286363845) box12109_3_gram3 box12109_3_gram6
private theorem box12109_3_gram2_checked : box12109_3_gram2.checkToFrom row12109Orientation.signs (fun _ => false) box12109_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box12109_3_gram2_run box12109_3_gram2_left_eq box12109_3_gram2_right_eq box12109_3_gram3_checked box12109_3_gram6_checked

private def box12109_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_3_gram1_right.bind (run row12109Orientation.signs 7 0x219792b6b2857283827372912130))).map Grid.toRows)
private def box12109_3_gram9_run0 : Option (Grid 12) := box12109_3_gram9_run0Rows.map Grid.ofRows
private theorem box12109_3_gram9_run0_eq : (box12109_3_gram1_right.bind (run row12109Orientation.signs 7 0x219792b6b2857283827372912130)) = box12109_3_gram9_run0 := by decide +kernel

private theorem box12109_3_gram9_run : box12109_3_gram1_right.bind (run row12109Orientation.signs 7 0x219792b6b2857283827372912130) = box12109_3_gram9_run0 :=
  box12109_3_gram9_run0_eq

def box12109_3_gram9 : Tree 12 := .close 7 0x219792b6b2857283827372912130
private theorem box12109_3_gram9_checked : box12109_3_gram9.checkToFrom row12109Orientation.signs (fun _ => false) box12109_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box12109_3_gram9_run (by decide +kernel)

def box12109_3_gram1 : Tree 12 := .split 3 0x72b6b2853280 2 3 (77820545077853) box12109_3_gram2 box12109_3_gram9
private theorem box12109_3_gram1_checked : box12109_3_gram1.checkToFrom row12109Orientation.signs (fun _ => false) box12109_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box12109_3_gram1_run box12109_3_gram1_left_eq box12109_3_gram1_right_eq box12109_3_gram2_checked box12109_3_gram9_checked

private theorem box12109_3_gram10_run : box12109_3_gram0_right.bind (run row12109Orientation.signs 0 0x0) = box12109_3_gram0_right :=
  run_from_zero row12109Orientation.signs 0 box12109_3_gram0_right

private def box12109_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_3_gram0_right 0 0 2 3 (83458714825123) false).map Grid.toRows)
private def box12109_3_gram10_left : Option (Grid 12) := box12109_3_gram10_leftRows.map Grid.ofRows
private theorem box12109_3_gram10_left_eq : splitChild? row12109Orientation.signs box12109_3_gram0_right 0 0 2 3 (83458714825123) false = box12109_3_gram10_left := by decide +kernel

private def box12109_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_3_gram0_right 0 0 2 3 (83458714825123) true).map Grid.toRows)
private def box12109_3_gram10_right : Option (Grid 12) := box12109_3_gram10_rightRows.map Grid.ofRows
private theorem box12109_3_gram10_right_eq : splitChild? row12109Orientation.signs box12109_3_gram0_right 0 0 2 3 (83458714825123) true = box12109_3_gram10_right := by decide +kernel

private def box12109_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_3_gram10_left.bind (run row12109Orientation.signs 7 0x51a4a132927172a572a3a2532130))).map Grid.toRows)
private def box12109_3_gram11_run0 : Option (Grid 12) := box12109_3_gram11_run0Rows.map Grid.ofRows
private theorem box12109_3_gram11_run0_eq : (box12109_3_gram10_left.bind (run row12109Orientation.signs 7 0x51a4a132927172a572a3a2532130)) = box12109_3_gram11_run0 := by decide +kernel

private theorem box12109_3_gram11_run : box12109_3_gram10_left.bind (run row12109Orientation.signs 7 0x51a4a132927172a572a3a2532130) = box12109_3_gram11_run0 :=
  box12109_3_gram11_run0_eq

private def box12109_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_3_gram11_run0 0 0 2 8 (-63937605559043) false).map Grid.toRows)
private def box12109_3_gram11_left : Option (Grid 12) := box12109_3_gram11_leftRows.map Grid.ofRows
private theorem box12109_3_gram11_left_eq : splitChild? row12109Orientation.signs box12109_3_gram11_run0 0 0 2 8 (-63937605559043) false = box12109_3_gram11_left := by decide +kernel

private def box12109_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_3_gram11_run0 0 0 2 8 (-63937605559043) true).map Grid.toRows)
private def box12109_3_gram11_right : Option (Grid 12) := box12109_3_gram11_rightRows.map Grid.ofRows
private theorem box12109_3_gram11_right_eq : splitChild? row12109Orientation.signs box12109_3_gram11_run0 0 0 2 8 (-63937605559043) true = box12109_3_gram11_right := by decide +kernel

private def box12109_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_3_gram11_left.bind (run row12109Orientation.signs 2 0xb2857285))).map Grid.toRows)
private def box12109_3_gram12_run0 : Option (Grid 12) := box12109_3_gram12_run0Rows.map Grid.ofRows
private theorem box12109_3_gram12_run0_eq : (box12109_3_gram11_left.bind (run row12109Orientation.signs 2 0xb2857285)) = box12109_3_gram12_run0 := by decide +kernel

private theorem box12109_3_gram12_run : box12109_3_gram11_left.bind (run row12109Orientation.signs 2 0xb2857285) = box12109_3_gram12_run0 :=
  box12109_3_gram12_run0_eq

private def box12109_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_3_gram12_run0 0 0 2 3 (50143489990882) false).map Grid.toRows)
private def box12109_3_gram12_left : Option (Grid 12) := box12109_3_gram12_leftRows.map Grid.ofRows
private theorem box12109_3_gram12_left_eq : splitChild? row12109Orientation.signs box12109_3_gram12_run0 0 0 2 3 (50143489990882) false = box12109_3_gram12_left := by decide +kernel

private def box12109_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_3_gram12_run0 0 0 2 3 (50143489990882) true).map Grid.toRows)
private def box12109_3_gram12_right : Option (Grid 12) := box12109_3_gram12_rightRows.map Grid.ofRows
private theorem box12109_3_gram12_right_eq : splitChild? row12109Orientation.signs box12109_3_gram12_run0 0 0 2 3 (50143489990882) true = box12109_3_gram12_right := by decide +kernel

private def box12109_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_3_gram12_left.bind (run row12109Orientation.signs 17 0x32bab296b372b9a7a98792b6b296a8329271b9a7a987a38772a37283a253a8322130))).map Grid.toRows)
private def box12109_3_gram13_run0 : Option (Grid 12) := box12109_3_gram13_run0Rows.map Grid.ofRows
private theorem box12109_3_gram13_run0_eq : (box12109_3_gram12_left.bind (run row12109Orientation.signs 17 0x32bab296b372b9a7a98792b6b296a8329271b9a7a987a38772a37283a253a8322130)) = box12109_3_gram13_run0 := by decide +kernel

private theorem box12109_3_gram13_run : box12109_3_gram12_left.bind (run row12109Orientation.signs 17 0x32bab296b372b9a7a98792b6b296a8329271b9a7a987a38772a37283a253a8322130) = box12109_3_gram13_run0 :=
  box12109_3_gram13_run0_eq

def box12109_3_gram13 : Tree 12 := .close 17 0x32bab296b372b9a7a98792b6b296a8329271b9a7a987a38772a37283a253a8322130
private theorem box12109_3_gram13_checked : box12109_3_gram13.checkToFrom row12109Orientation.signs (fun _ => false) box12109_3_gram12_left = true :=
  Tree.checkToFrom_close_eq box12109_3_gram13_run (by decide +kernel)

private def box12109_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_3_gram12_right.bind (run row12109Orientation.signs 23 0x32baa297b296b985b375b372b9627532957192717241a921752142a74297b29672a3a253a1325132729192712130))).map Grid.toRows)
private def box12109_3_gram14_run0 : Option (Grid 12) := box12109_3_gram14_run0Rows.map Grid.ofRows
private theorem box12109_3_gram14_run0_eq : (box12109_3_gram12_right.bind (run row12109Orientation.signs 23 0x32baa297b296b985b375b372b9627532957192717241a921752142a74297b29672a3a253a1325132729192712130)) = box12109_3_gram14_run0 := by decide +kernel

private theorem box12109_3_gram14_run : box12109_3_gram12_right.bind (run row12109Orientation.signs 23 0x32baa297b296b985b375b372b9627532957192717241a921752142a74297b29672a3a253a1325132729192712130) = box12109_3_gram14_run0 :=
  box12109_3_gram14_run0_eq

def box12109_3_gram14 : Tree 12 := .close 23 0x32baa297b296b985b375b372b9627532957192717241a921752142a74297b29672a3a253a1325132729192712130
private theorem box12109_3_gram14_checked : box12109_3_gram14.checkToFrom row12109Orientation.signs (fun _ => false) box12109_3_gram12_right = true :=
  Tree.checkToFrom_close_eq box12109_3_gram14_run (by decide +kernel)

def box12109_3_gram12 : Tree 12 := .split 2 0xb2857285 2 3 (50143489990882) box12109_3_gram13 box12109_3_gram14
private theorem box12109_3_gram12_checked : box12109_3_gram12.checkToFrom row12109Orientation.signs (fun _ => false) box12109_3_gram11_left = true :=
  Tree.checkToFrom_split_eq box12109_3_gram12_run box12109_3_gram12_left_eq box12109_3_gram12_right_eq box12109_3_gram13_checked box12109_3_gram14_checked

private def box12109_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_3_gram11_right.bind (run row12109Orientation.signs 12 0xa3b8a8b7b387b8a3b382b8a7b296a832b9a7a387a982a832))).map Grid.toRows)
private def box12109_3_gram15_run0 : Option (Grid 12) := box12109_3_gram15_run0Rows.map Grid.ofRows
private theorem box12109_3_gram15_run0_eq : (box12109_3_gram11_right.bind (run row12109Orientation.signs 12 0xa3b8a8b7b387b8a3b382b8a7b296a832b9a7a387a982a832)) = box12109_3_gram15_run0 := by decide +kernel

private theorem box12109_3_gram15_run : box12109_3_gram11_right.bind (run row12109Orientation.signs 12 0xa3b8a8b7b387b8a3b382b8a7b296a832b9a7a387a982a832) = box12109_3_gram15_run0 :=
  box12109_3_gram15_run0_eq

def box12109_3_gram15 : Tree 12 := .close 12 0xa3b8a8b7b387b8a3b382b8a7b296a832b9a7a387a982a832
private theorem box12109_3_gram15_checked : box12109_3_gram15.checkToFrom row12109Orientation.signs (fun _ => false) box12109_3_gram11_right = true :=
  Tree.checkToFrom_close_eq box12109_3_gram15_run (by decide +kernel)

def box12109_3_gram11 : Tree 12 := .split 7 0x51a4a132927172a572a3a2532130 2 8 (-63937605559043) box12109_3_gram12 box12109_3_gram15
private theorem box12109_3_gram11_checked : box12109_3_gram11.checkToFrom row12109Orientation.signs (fun _ => false) box12109_3_gram10_left = true :=
  Tree.checkToFrom_split_eq box12109_3_gram11_run box12109_3_gram11_left_eq box12109_3_gram11_right_eq box12109_3_gram12_checked box12109_3_gram15_checked

private def box12109_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_3_gram10_right.bind (run row12109Orientation.signs 15 0x40324271403143212130321042a7429772a3729192712130321072302130))).map Grid.toRows)
private def box12109_3_gram16_run0 : Option (Grid 12) := box12109_3_gram16_run0Rows.map Grid.ofRows
private theorem box12109_3_gram16_run0_eq : (box12109_3_gram10_right.bind (run row12109Orientation.signs 15 0x40324271403143212130321042a7429772a3729192712130321072302130)) = box12109_3_gram16_run0 := by decide +kernel

private theorem box12109_3_gram16_run : box12109_3_gram10_right.bind (run row12109Orientation.signs 15 0x40324271403143212130321042a7429772a3729192712130321072302130) = box12109_3_gram16_run0 :=
  box12109_3_gram16_run0_eq

def box12109_3_gram16 : Tree 12 := .close 15 0x40324271403143212130321042a7429772a3729192712130321072302130
private theorem box12109_3_gram16_checked : box12109_3_gram16.checkToFrom row12109Orientation.signs (fun _ => false) box12109_3_gram10_right = true :=
  Tree.checkToFrom_close_eq box12109_3_gram16_run (by decide +kernel)

def box12109_3_gram10 : Tree 12 := .split 0 0x0 2 3 (83458714825123) box12109_3_gram11 box12109_3_gram16
private theorem box12109_3_gram10_checked : box12109_3_gram10.checkToFrom row12109Orientation.signs (fun _ => false) box12109_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box12109_3_gram10_run box12109_3_gram10_left_eq box12109_3_gram10_right_eq box12109_3_gram11_checked box12109_3_gram16_checked

def box12109_3_gram0 : Tree 12 := .split 4 0x321075b891742130 2 8 (-111046945961444) box12109_3_gram1 box12109_3_gram10
private theorem box12109_3_gram0_checked : box12109_3_gram0.checkToFrom row12109Orientation.signs (fun _ => false) box12109_3_start = true :=
  Tree.checkToFrom_split_eq box12109_3_gram0_run box12109_3_gram0_left_eq box12109_3_gram0_right_eq box12109_3_gram1_checked box12109_3_gram10_checked

def box12109_3 : CoherenceTree 12 := .box box12109_3_gram0

theorem box12109_3_checked : box12109_3.withAngles row12109Pattern row12109Orientation.signs row12109Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12109Pattern) (s := row12109Orientation.signs) (cuts := row12109Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box12109_3_gram0)
    box12109_3_start_eq box12109_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
