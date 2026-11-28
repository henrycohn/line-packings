module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10562Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10562Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10562 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10562_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10562Pattern row10562Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box10562_9_start : Option (Grid 12) := box10562_9_startRows.map Grid.ofRows
private theorem box10562_9_start_eq : (some (angleStart row10562Pattern row10562Cuts (207112806300908, 207482242207841))) = box10562_9_start := by decide +kernel

private def box10562_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_9_start.bind (run row10562Orientation.signs 10 0x87a370832130a38798b487a3a0836582a3823260))).map Grid.toRows)
private def box10562_9_gram0_run0 : Option (Grid 12) := box10562_9_gram0_run0Rows.map Grid.ofRows
private theorem box10562_9_gram0_run0_eq : (box10562_9_start.bind (run row10562Orientation.signs 10 0x87a370832130a38798b487a3a0836582a3823260)) = box10562_9_gram0_run0 := by decide +kernel

private theorem box10562_9_gram0_run : box10562_9_start.bind (run row10562Orientation.signs 10 0x87a370832130a38798b487a3a0836582a3823260) = box10562_9_gram0_run0 :=
  box10562_9_gram0_run0_eq

private def box10562_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_9_gram0_run0 0 0 4 7 (-115399824534878) false).map Grid.toRows)
private def box10562_9_gram0_left : Option (Grid 12) := box10562_9_gram0_leftRows.map Grid.ofRows
private theorem box10562_9_gram0_left_eq : splitChild? row10562Orientation.signs box10562_9_gram0_run0 0 0 4 7 (-115399824534878) false = box10562_9_gram0_left := by decide +kernel

private def box10562_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_9_gram0_run0 0 0 4 7 (-115399824534878) true).map Grid.toRows)
private def box10562_9_gram0_right : Option (Grid 12) := box10562_9_gram0_rightRows.map Grid.ofRows
private theorem box10562_9_gram0_right_eq : splitChild? row10562Orientation.signs box10562_9_gram0_run0 0 0 4 7 (-115399824534878) true = box10562_9_gram0_right := by decide +kernel

private def box10562_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_9_gram0_left.bind (run row10562Orientation.signs 4 0x65b885b665b885b6))).map Grid.toRows)
private def box10562_9_gram1_run0 : Option (Grid 12) := box10562_9_gram1_run0Rows.map Grid.ofRows
private theorem box10562_9_gram1_run0_eq : (box10562_9_gram0_left.bind (run row10562Orientation.signs 4 0x65b885b665b885b6)) = box10562_9_gram1_run0 := by decide +kernel

private theorem box10562_9_gram1_run : box10562_9_gram0_left.bind (run row10562Orientation.signs 4 0x65b885b665b885b6) = box10562_9_gram1_run0 :=
  box10562_9_gram1_run0_eq

private def box10562_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_9_gram1_run0 0 0 3 4 (89539611640916) false).map Grid.toRows)
private def box10562_9_gram1_left : Option (Grid 12) := box10562_9_gram1_leftRows.map Grid.ofRows
private theorem box10562_9_gram1_left_eq : splitChild? row10562Orientation.signs box10562_9_gram1_run0 0 0 3 4 (89539611640916) false = box10562_9_gram1_left := by decide +kernel

private def box10562_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_9_gram1_run0 0 0 3 4 (89539611640916) true).map Grid.toRows)
private def box10562_9_gram1_right : Option (Grid 12) := box10562_9_gram1_rightRows.map Grid.ofRows
private theorem box10562_9_gram1_right_eq : splitChild? row10562Orientation.signs box10562_9_gram1_run0 0 0 3 4 (89539611640916) true = box10562_9_gram1_right := by decide +kernel

private def box10562_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_9_gram1_left.bind (run row10562Orientation.signs 6 0x603285b665b885b665b885b6))).map Grid.toRows)
private def box10562_9_gram2_run0 : Option (Grid 12) := box10562_9_gram2_run0Rows.map Grid.ofRows
private theorem box10562_9_gram2_run0_eq : (box10562_9_gram1_left.bind (run row10562Orientation.signs 6 0x603285b665b885b665b885b6)) = box10562_9_gram2_run0 := by decide +kernel

private theorem box10562_9_gram2_run : box10562_9_gram1_left.bind (run row10562Orientation.signs 6 0x603285b665b885b665b885b6) = box10562_9_gram2_run0 :=
  box10562_9_gram2_run0_eq

private def box10562_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_9_gram2_run0 0 0 4 7 (-146921823525760) false).map Grid.toRows)
private def box10562_9_gram2_left : Option (Grid 12) := box10562_9_gram2_leftRows.map Grid.ofRows
private theorem box10562_9_gram2_left_eq : splitChild? row10562Orientation.signs box10562_9_gram2_run0 0 0 4 7 (-146921823525760) false = box10562_9_gram2_left := by decide +kernel

private def box10562_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_9_gram2_run0 0 0 4 7 (-146921823525760) true).map Grid.toRows)
private def box10562_9_gram2_right : Option (Grid 12) := box10562_9_gram2_rightRows.map Grid.ofRows
private theorem box10562_9_gram2_right_eq : splitChild? row10562Orientation.signs box10562_9_gram2_run0 0 0 4 7 (-146921823525760) true = box10562_9_gram2_right := by decide +kernel

private def box10562_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_9_gram2_left.bind (run row10562Orientation.signs 3 0x704343818174))).map Grid.toRows)
private def box10562_9_gram3_run0 : Option (Grid 12) := box10562_9_gram3_run0Rows.map Grid.ofRows
private theorem box10562_9_gram3_run0_eq : (box10562_9_gram2_left.bind (run row10562Orientation.signs 3 0x704343818174)) = box10562_9_gram3_run0 := by decide +kernel

private theorem box10562_9_gram3_run : box10562_9_gram2_left.bind (run row10562Orientation.signs 3 0x704343818174) = box10562_9_gram3_run0 :=
  box10562_9_gram3_run0_eq

def box10562_9_gram3 : Tree 12 := .close 3 0x704343818174
private theorem box10562_9_gram3_checked : box10562_9_gram3.checkToFrom row10562Orientation.signs (fun _ => false) box10562_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box10562_9_gram3_run (by decide +kernel)

private def box10562_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_9_gram2_right.bind (run row10562Orientation.signs 4 0x42a8a8b5ba94a974))).map Grid.toRows)
private def box10562_9_gram4_run0 : Option (Grid 12) := box10562_9_gram4_run0Rows.map Grid.ofRows
private theorem box10562_9_gram4_run0_eq : (box10562_9_gram2_right.bind (run row10562Orientation.signs 4 0x42a8a8b5ba94a974)) = box10562_9_gram4_run0 := by decide +kernel

private theorem box10562_9_gram4_run : box10562_9_gram2_right.bind (run row10562Orientation.signs 4 0x42a8a8b5ba94a974) = box10562_9_gram4_run0 :=
  box10562_9_gram4_run0_eq

private def box10562_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_9_gram4_run0 0 0 3 4 (70095256720727) false).map Grid.toRows)
private def box10562_9_gram4_left : Option (Grid 12) := box10562_9_gram4_leftRows.map Grid.ofRows
private theorem box10562_9_gram4_left_eq : splitChild? row10562Orientation.signs box10562_9_gram4_run0 0 0 3 4 (70095256720727) false = box10562_9_gram4_left := by decide +kernel

private def box10562_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_9_gram4_run0 0 0 3 4 (70095256720727) true).map Grid.toRows)
private def box10562_9_gram4_right : Option (Grid 12) := box10562_9_gram4_rightRows.map Grid.ofRows
private theorem box10562_9_gram4_right_eq : splitChild? row10562Orientation.signs box10562_9_gram4_run0 0 0 3 4 (70095256720727) true = box10562_9_gram4_right := by decide +kernel

private def box10562_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_9_gram4_left.bind (run row10562Orientation.signs 11 0x21802130218381438043328032404310421040838043))).map Grid.toRows)
private def box10562_9_gram5_run0 : Option (Grid 12) := box10562_9_gram5_run0Rows.map Grid.ofRows
private theorem box10562_9_gram5_run0_eq : (box10562_9_gram4_left.bind (run row10562Orientation.signs 11 0x21802130218381438043328032404310421040838043)) = box10562_9_gram5_run0 := by decide +kernel

private theorem box10562_9_gram5_run : box10562_9_gram4_left.bind (run row10562Orientation.signs 11 0x21802130218381438043328032404310421040838043) = box10562_9_gram5_run0 :=
  box10562_9_gram5_run0_eq

def box10562_9_gram5 : Tree 12 := .close 11 0x21802130218381438043328032404310421040838043
private theorem box10562_9_gram5_checked : box10562_9_gram5.checkToFrom row10562Orientation.signs (fun _ => false) box10562_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box10562_9_gram5_run (by decide +kernel)

private def box10562_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_9_gram4_right.bind (run row10562Orientation.signs 26 0x4280428382314231425021303210218354b03240421042502130b0435082b062506260323260b086b38460846483814380434031))).map Grid.toRows)
private def box10562_9_gram6_run0 : Option (Grid 12) := box10562_9_gram6_run0Rows.map Grid.ofRows
private theorem box10562_9_gram6_run0_eq : (box10562_9_gram4_right.bind (run row10562Orientation.signs 26 0x4280428382314231425021303210218354b03240421042502130b0435082b062506260323260b086b38460846483814380434031)) = box10562_9_gram6_run0 := by decide +kernel

private theorem box10562_9_gram6_run : box10562_9_gram4_right.bind (run row10562Orientation.signs 26 0x4280428382314231425021303210218354b03240421042502130b0435082b062506260323260b086b38460846483814380434031) = box10562_9_gram6_run0 :=
  box10562_9_gram6_run0_eq

def box10562_9_gram6 : Tree 12 := .close 26 0x4280428382314231425021303210218354b03240421042502130b0435082b062506260323260b086b38460846483814380434031
private theorem box10562_9_gram6_checked : box10562_9_gram6.checkToFrom row10562Orientation.signs (fun _ => false) box10562_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box10562_9_gram6_run (by decide +kernel)

def box10562_9_gram4 : Tree 12 := .split 4 0x42a8a8b5ba94a974 3 4 (70095256720727) box10562_9_gram5 box10562_9_gram6
private theorem box10562_9_gram4_checked : box10562_9_gram4.checkToFrom row10562Orientation.signs (fun _ => false) box10562_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box10562_9_gram4_run box10562_9_gram4_left_eq box10562_9_gram4_right_eq box10562_9_gram5_checked box10562_9_gram6_checked

def box10562_9_gram2 : Tree 12 := .split 6 0x603285b665b885b665b885b6 4 7 (-146921823525760) box10562_9_gram3 box10562_9_gram4
private theorem box10562_9_gram2_checked : box10562_9_gram2.checkToFrom row10562Orientation.signs (fun _ => false) box10562_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box10562_9_gram2_run box10562_9_gram2_left_eq box10562_9_gram2_right_eq box10562_9_gram3_checked box10562_9_gram4_checked

private def box10562_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_9_gram1_right.bind (run row10562Orientation.signs 1 0x7043))).map Grid.toRows)
private def box10562_9_gram7_run0 : Option (Grid 12) := box10562_9_gram7_run0Rows.map Grid.ofRows
private theorem box10562_9_gram7_run0_eq : (box10562_9_gram1_right.bind (run row10562Orientation.signs 1 0x7043)) = box10562_9_gram7_run0 := by decide +kernel

private theorem box10562_9_gram7_run : box10562_9_gram1_right.bind (run row10562Orientation.signs 1 0x7043) = box10562_9_gram7_run0 :=
  box10562_9_gram7_run0_eq

def box10562_9_gram7 : Tree 12 := .close 1 0x7043
private theorem box10562_9_gram7_checked : box10562_9_gram7.checkToFrom row10562Orientation.signs (fun _ => false) box10562_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box10562_9_gram7_run (by decide +kernel)

def box10562_9_gram1 : Tree 12 := .split 4 0x65b885b665b885b6 3 4 (89539611640916) box10562_9_gram2 box10562_9_gram7
private theorem box10562_9_gram1_checked : box10562_9_gram1.checkToFrom row10562Orientation.signs (fun _ => false) box10562_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box10562_9_gram1_run box10562_9_gram1_left_eq box10562_9_gram1_right_eq box10562_9_gram2_checked box10562_9_gram7_checked

private def box10562_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_9_gram0_right.bind (run row10562Orientation.signs 20 0x40314380431065b885b640314380431065b885b640314380431065b84031438085b6ba94a9744031))).map Grid.toRows)
private def box10562_9_gram8_run0 : Option (Grid 12) := box10562_9_gram8_run0Rows.map Grid.ofRows
private theorem box10562_9_gram8_run0_eq : (box10562_9_gram0_right.bind (run row10562Orientation.signs 20 0x40314380431065b885b640314380431065b885b640314380431065b84031438085b6ba94a9744031)) = box10562_9_gram8_run0 := by decide +kernel

private theorem box10562_9_gram8_run : box10562_9_gram0_right.bind (run row10562Orientation.signs 20 0x40314380431065b885b640314380431065b885b640314380431065b84031438085b6ba94a9744031) = box10562_9_gram8_run0 :=
  box10562_9_gram8_run0_eq

private def box10562_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_9_gram8_run0 0 0 3 4 (95465932855418) false).map Grid.toRows)
private def box10562_9_gram8_left : Option (Grid 12) := box10562_9_gram8_leftRows.map Grid.ofRows
private theorem box10562_9_gram8_left_eq : splitChild? row10562Orientation.signs box10562_9_gram8_run0 0 0 3 4 (95465932855418) false = box10562_9_gram8_left := by decide +kernel

private def box10562_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_9_gram8_run0 0 0 3 4 (95465932855418) true).map Grid.toRows)
private def box10562_9_gram8_right : Option (Grid 12) := box10562_9_gram8_rightRows.map Grid.ofRows
private theorem box10562_9_gram8_right_eq : splitChild? row10562Orientation.signs box10562_9_gram8_run0 0 0 3 4 (95465932855418) true = box10562_9_gram8_right := by decide +kernel

private def box10562_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_9_gram8_left.bind (run row10562Orientation.signs 12 0x403143804031438085b6648360324031438065b885b64031))).map Grid.toRows)
private def box10562_9_gram9_run0 : Option (Grid 12) := box10562_9_gram9_run0Rows.map Grid.ofRows
private theorem box10562_9_gram9_run0_eq : (box10562_9_gram8_left.bind (run row10562Orientation.signs 12 0x403143804031438085b6648360324031438065b885b64031)) = box10562_9_gram9_run0 := by decide +kernel

private theorem box10562_9_gram9_run : box10562_9_gram8_left.bind (run row10562Orientation.signs 12 0x403143804031438085b6648360324031438065b885b64031) = box10562_9_gram9_run0 :=
  box10562_9_gram9_run0_eq

private def box10562_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_9_gram9_run0 0 0 4 7 (-69358615698396) false).map Grid.toRows)
private def box10562_9_gram9_left : Option (Grid 12) := box10562_9_gram9_leftRows.map Grid.ofRows
private theorem box10562_9_gram9_left_eq : splitChild? row10562Orientation.signs box10562_9_gram9_run0 0 0 4 7 (-69358615698396) false = box10562_9_gram9_left := by decide +kernel

private def box10562_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_9_gram9_run0 0 0 4 7 (-69358615698396) true).map Grid.toRows)
private def box10562_9_gram9_right : Option (Grid 12) := box10562_9_gram9_rightRows.map Grid.ofRows
private theorem box10562_9_gram9_right_eq : splitChild? row10562Orientation.signs box10562_9_gram9_run0 0 0 4 7 (-69358615698396) true = box10562_9_gram9_right := by decide +kernel

private theorem box10562_9_gram10_run : box10562_9_gram9_left.bind (run row10562Orientation.signs 0 0x0) = box10562_9_gram9_left :=
  run_from_zero row10562Orientation.signs 0 box10562_9_gram9_left

private def box10562_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_9_gram9_left 0 0 3 4 (72164010372273) false).map Grid.toRows)
private def box10562_9_gram10_left : Option (Grid 12) := box10562_9_gram10_leftRows.map Grid.ofRows
private theorem box10562_9_gram10_left_eq : splitChild? row10562Orientation.signs box10562_9_gram9_left 0 0 3 4 (72164010372273) false = box10562_9_gram10_left := by decide +kernel

private def box10562_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_9_gram9_left 0 0 3 4 (72164010372273) true).map Grid.toRows)
private def box10562_9_gram10_right : Option (Grid 12) := box10562_9_gram10_rightRows.map Grid.ofRows
private theorem box10562_9_gram10_right_eq : splitChild? row10562Orientation.signs box10562_9_gram9_left 0 0 3 4 (72164010372273) true = box10562_9_gram10_right := by decide +kernel

private def box10562_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_9_gram10_left.bind (run row10562Orientation.signs 11 0x21802130321021833280326060846483803140838143))).map Grid.toRows)
private def box10562_9_gram11_run0 : Option (Grid 12) := box10562_9_gram11_run0Rows.map Grid.ofRows
private theorem box10562_9_gram11_run0_eq : (box10562_9_gram10_left.bind (run row10562Orientation.signs 11 0x21802130321021833280326060846483803140838143)) = box10562_9_gram11_run0 := by decide +kernel

private theorem box10562_9_gram11_run : box10562_9_gram10_left.bind (run row10562Orientation.signs 11 0x21802130321021833280326060846483803140838143) = box10562_9_gram11_run0 :=
  box10562_9_gram11_run0_eq

def box10562_9_gram11 : Tree 12 := .close 11 0x21802130321021833280326060846483803140838143
private theorem box10562_9_gram11_checked : box10562_9_gram11.checkToFrom row10562Orientation.signs (fun _ => false) box10562_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box10562_9_gram11_run (by decide +kernel)

private def box10562_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_9_gram10_right.bind (run row10562Orientation.signs 24 0x643242808240421032102183423121303210218332402130421032604250213050825062603232608143804360434031))).map Grid.toRows)
private def box10562_9_gram12_run0 : Option (Grid 12) := box10562_9_gram12_run0Rows.map Grid.ofRows
private theorem box10562_9_gram12_run0_eq : (box10562_9_gram10_right.bind (run row10562Orientation.signs 24 0x643242808240421032102183423121303210218332402130421032604250213050825062603232608143804360434031)) = box10562_9_gram12_run0 := by decide +kernel

private theorem box10562_9_gram12_run : box10562_9_gram10_right.bind (run row10562Orientation.signs 24 0x643242808240421032102183423121303210218332402130421032604250213050825062603232608143804360434031) = box10562_9_gram12_run0 :=
  box10562_9_gram12_run0_eq

def box10562_9_gram12 : Tree 12 := .close 24 0x643242808240421032102183423121303210218332402130421032604250213050825062603232608143804360434031
private theorem box10562_9_gram12_checked : box10562_9_gram12.checkToFrom row10562Orientation.signs (fun _ => false) box10562_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box10562_9_gram12_run (by decide +kernel)

def box10562_9_gram10 : Tree 12 := .split 0 0x0 3 4 (72164010372273) box10562_9_gram11 box10562_9_gram12
private theorem box10562_9_gram10_checked : box10562_9_gram10.checkToFrom row10562Orientation.signs (fun _ => false) box10562_9_gram9_left = true :=
  Tree.checkToFrom_split_eq box10562_9_gram10_run box10562_9_gram10_left_eq box10562_9_gram10_right_eq box10562_9_gram11_checked box10562_9_gram12_checked

private def box10562_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_9_gram9_right.bind (run row10562Orientation.signs 15 0x20a992b8b2a5a9749874a280874074a9a09790a4a9749074a07380737043))).map Grid.toRows)
private def box10562_9_gram13_run0 : Option (Grid 12) := box10562_9_gram13_run0Rows.map Grid.ofRows
private theorem box10562_9_gram13_run0_eq : (box10562_9_gram9_right.bind (run row10562Orientation.signs 15 0x20a992b8b2a5a9749874a280874074a9a09790a4a9749074a07380737043)) = box10562_9_gram13_run0 := by decide +kernel

private theorem box10562_9_gram13_run : box10562_9_gram9_right.bind (run row10562Orientation.signs 15 0x20a992b8b2a5a9749874a280874074a9a09790a4a9749074a07380737043) = box10562_9_gram13_run0 :=
  box10562_9_gram13_run0_eq

def box10562_9_gram13 : Tree 12 := .close 15 0x20a992b8b2a5a9749874a280874074a9a09790a4a9749074a07380737043
private theorem box10562_9_gram13_checked : box10562_9_gram13.checkToFrom row10562Orientation.signs (fun _ => false) box10562_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box10562_9_gram13_run (by decide +kernel)

def box10562_9_gram9 : Tree 12 := .split 12 0x403143804031438085b6648360324031438065b885b64031 4 7 (-69358615698396) box10562_9_gram10 box10562_9_gram13
private theorem box10562_9_gram9_checked : box10562_9_gram9.checkToFrom row10562Orientation.signs (fun _ => false) box10562_9_gram8_left = true :=
  Tree.checkToFrom_split_eq box10562_9_gram9_run box10562_9_gram9_left_eq box10562_9_gram9_right_eq box10562_9_gram10_checked box10562_9_gram13_checked

private def box10562_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_9_gram8_right.bind (run row10562Orientation.signs 27 0x428042508043508242314031548021304310804350825062403132604310421085b68043604360324031431065b885b6649340314310))).map Grid.toRows)
private def box10562_9_gram14_run0 : Option (Grid 12) := box10562_9_gram14_run0Rows.map Grid.ofRows
private theorem box10562_9_gram14_run0_eq : (box10562_9_gram8_right.bind (run row10562Orientation.signs 27 0x428042508043508242314031548021304310804350825062403132604310421085b68043604360324031431065b885b6649340314310)) = box10562_9_gram14_run0 := by decide +kernel

private theorem box10562_9_gram14_run : box10562_9_gram8_right.bind (run row10562Orientation.signs 27 0x428042508043508242314031548021304310804350825062403132604310421085b68043604360324031431065b885b6649340314310) = box10562_9_gram14_run0 :=
  box10562_9_gram14_run0_eq

def box10562_9_gram14 : Tree 12 := .close 27 0x428042508043508242314031548021304310804350825062403132604310421085b68043604360324031431065b885b6649340314310
private theorem box10562_9_gram14_checked : box10562_9_gram14.checkToFrom row10562Orientation.signs (fun _ => false) box10562_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box10562_9_gram14_run (by decide +kernel)

def box10562_9_gram8 : Tree 12 := .split 20 0x40314380431065b885b640314380431065b885b640314380431065b84031438085b6ba94a9744031 3 4 (95465932855418) box10562_9_gram9 box10562_9_gram14
private theorem box10562_9_gram8_checked : box10562_9_gram8.checkToFrom row10562Orientation.signs (fun _ => false) box10562_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box10562_9_gram8_run box10562_9_gram8_left_eq box10562_9_gram8_right_eq box10562_9_gram9_checked box10562_9_gram14_checked

def box10562_9_gram0 : Tree 12 := .split 10 0x87a370832130a38798b487a3a0836582a3823260 4 7 (-115399824534878) box10562_9_gram1 box10562_9_gram8
private theorem box10562_9_gram0_checked : box10562_9_gram0.checkToFrom row10562Orientation.signs (fun _ => false) box10562_9_start = true :=
  Tree.checkToFrom_split_eq box10562_9_gram0_run box10562_9_gram0_left_eq box10562_9_gram0_right_eq box10562_9_gram1_checked box10562_9_gram8_checked

def box10562_9 : CoherenceTree 12 := .box box10562_9_gram0

theorem box10562_9_checked : box10562_9.withAngles row10562Pattern row10562Orientation.signs row10562Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10562Pattern) (s := row10562Orientation.signs) (cuts := row10562Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box10562_9_gram0)
    box10562_9_start_eq box10562_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
