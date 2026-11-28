module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box13.Bounds

/-! # Gram checks for row 21932 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21932_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram0_left.bind (run row21932Orientation.signs 16 0x2130321021532130321021532130321021532130321021532130321021532130))).map Grid.toRows)
private def box21932_13_gram1_run0 : Option (Grid 12) := box21932_13_gram1_run0Rows.map Grid.ofRows
private theorem box21932_13_gram1_run0_eq : (box21932_13_gram0_left.bind (run row21932Orientation.signs 16 0x2130321021532130321021532130321021532130321021532130321021532130)) = box21932_13_gram1_run0 := by decide +kernel

private theorem box21932_13_gram1_run : box21932_13_gram0_left.bind (run row21932Orientation.signs 16 0x2130321021532130321021532130321021532130321021532130321021532130) = box21932_13_gram1_run0 :=
  box21932_13_gram1_run0_eq

private def box21932_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram1_run0 0 0 1 2 (86924766619247) false).map Grid.toRows)
private def box21932_13_gram1_left : Option (Grid 12) := box21932_13_gram1_leftRows.map Grid.ofRows
private theorem box21932_13_gram1_left_eq : splitChild? row21932Orientation.signs box21932_13_gram1_run0 0 0 1 2 (86924766619247) false = box21932_13_gram1_left := by decide +kernel

private def box21932_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram1_run0 0 0 1 2 (86924766619247) true).map Grid.toRows)
private def box21932_13_gram1_right : Option (Grid 12) := box21932_13_gram1_rightRows.map Grid.ofRows
private theorem box21932_13_gram1_right_eq : splitChild? row21932Orientation.signs box21932_13_gram1_run0 0 0 1 2 (86924766619247) true = box21932_13_gram1_right := by decide +kernel

private def box21932_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram1_left.bind (run row21932Orientation.signs 11 0x43a2a274a743a2434351423154213210215353213210))).map Grid.toRows)
private def box21932_13_gram2_run0 : Option (Grid 12) := box21932_13_gram2_run0Rows.map Grid.ofRows
private theorem box21932_13_gram2_run0_eq : (box21932_13_gram1_left.bind (run row21932Orientation.signs 11 0x43a2a274a743a2434351423154213210215353213210)) = box21932_13_gram2_run0 := by decide +kernel

private theorem box21932_13_gram2_run : box21932_13_gram1_left.bind (run row21932Orientation.signs 11 0x43a2a274a743a2434351423154213210215353213210) = box21932_13_gram2_run0 :=
  box21932_13_gram2_run0_eq

private def box21932_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram2_run0 0 0 2 4 (-129425415965415) false).map Grid.toRows)
private def box21932_13_gram2_left : Option (Grid 12) := box21932_13_gram2_leftRows.map Grid.ofRows
private theorem box21932_13_gram2_left_eq : splitChild? row21932Orientation.signs box21932_13_gram2_run0 0 0 2 4 (-129425415965415) false = box21932_13_gram2_left := by decide +kernel

private def box21932_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram2_run0 0 0 2 4 (-129425415965415) true).map Grid.toRows)
private def box21932_13_gram2_right : Option (Grid 12) := box21932_13_gram2_rightRows.map Grid.ofRows
private theorem box21932_13_gram2_right_eq : splitChild? row21932Orientation.signs box21932_13_gram2_run0 0 0 2 4 (-129425415965415) true = box21932_13_gram2_right := by decide +kernel

private def box21932_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram2_left.bind (run row21932Orientation.signs 9 0x5042543143a2a274a743a243435142315421))).map Grid.toRows)
private def box21932_13_gram3_run0 : Option (Grid 12) := box21932_13_gram3_run0Rows.map Grid.ofRows
private theorem box21932_13_gram3_run0_eq : (box21932_13_gram2_left.bind (run row21932Orientation.signs 9 0x5042543143a2a274a743a243435142315421)) = box21932_13_gram3_run0 := by decide +kernel

private theorem box21932_13_gram3_run : box21932_13_gram2_left.bind (run row21932Orientation.signs 9 0x5042543143a2a274a743a243435142315421) = box21932_13_gram3_run0 :=
  box21932_13_gram3_run0_eq

def box21932_13_gram3 : Tree 12 := .close 9 0x5042543143a2a274a743a243435142315421
private theorem box21932_13_gram3_checked : box21932_13_gram3.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box21932_13_gram3_run (by decide +kernel)

private theorem box21932_13_gram4_run : box21932_13_gram2_right.bind (run row21932Orientation.signs 0 0x0) = box21932_13_gram2_right :=
  run_from_zero row21932Orientation.signs 0 box21932_13_gram2_right

private def box21932_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram2_right 0 0 1 2 (71708405539838) false).map Grid.toRows)
private def box21932_13_gram4_left : Option (Grid 12) := box21932_13_gram4_leftRows.map Grid.ofRows
private theorem box21932_13_gram4_left_eq : splitChild? row21932Orientation.signs box21932_13_gram2_right 0 0 1 2 (71708405539838) false = box21932_13_gram4_left := by decide +kernel

private def box21932_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram2_right 0 0 1 2 (71708405539838) true).map Grid.toRows)
private def box21932_13_gram4_right : Option (Grid 12) := box21932_13_gram4_rightRows.map Grid.ofRows
private theorem box21932_13_gram4_right_eq : splitChild? row21932Orientation.signs box21932_13_gram2_right 0 0 1 2 (71708405539838) true = box21932_13_gram4_right := by decide +kernel

private def box21932_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram4_left.bind (run row21932Orientation.signs 2 0x10323251))).map Grid.toRows)
private def box21932_13_gram5_run0 : Option (Grid 12) := box21932_13_gram5_run0Rows.map Grid.ofRows
private theorem box21932_13_gram5_run0_eq : (box21932_13_gram4_left.bind (run row21932Orientation.signs 2 0x10323251)) = box21932_13_gram5_run0 := by decide +kernel

private theorem box21932_13_gram5_run : box21932_13_gram4_left.bind (run row21932Orientation.signs 2 0x10323251) = box21932_13_gram5_run0 :=
  box21932_13_gram5_run0_eq

def box21932_13_gram5 : Tree 12 := .close 2 0x10323251
private theorem box21932_13_gram5_checked : box21932_13_gram5.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box21932_13_gram5_run (by decide +kernel)

private def box21932_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram4_right.bind (run row21932Orientation.signs 11 0x43a2a1329460a274a743a24370327321532143213210))).map Grid.toRows)
private def box21932_13_gram6_run0 : Option (Grid 12) := box21932_13_gram6_run0Rows.map Grid.ofRows
private theorem box21932_13_gram6_run0_eq : (box21932_13_gram4_right.bind (run row21932Orientation.signs 11 0x43a2a1329460a274a743a24370327321532143213210)) = box21932_13_gram6_run0 := by decide +kernel

private theorem box21932_13_gram6_run : box21932_13_gram4_right.bind (run row21932Orientation.signs 11 0x43a2a1329460a274a743a24370327321532143213210) = box21932_13_gram6_run0 :=
  box21932_13_gram6_run0_eq

private def box21932_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram6_run0 0 0 2 4 (-117883457811539) false).map Grid.toRows)
private def box21932_13_gram6_left : Option (Grid 12) := box21932_13_gram6_leftRows.map Grid.ofRows
private theorem box21932_13_gram6_left_eq : splitChild? row21932Orientation.signs box21932_13_gram6_run0 0 0 2 4 (-117883457811539) false = box21932_13_gram6_left := by decide +kernel

private def box21932_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram6_run0 0 0 2 4 (-117883457811539) true).map Grid.toRows)
private def box21932_13_gram6_right : Option (Grid 12) := box21932_13_gram6_rightRows.map Grid.ofRows
private theorem box21932_13_gram6_right_eq : splitChild? row21932Orientation.signs box21932_13_gram6_run0 0 0 2 4 (-117883457811539) true = box21932_13_gram6_right := by decide +kernel

private def box21932_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram6_left.bind (run row21932Orientation.signs 32 0x53baa5b9b3a9a396a9b5a674954343a2a732a5329571a3415431a9609760946071a4a674a27497647064a243a04343a2637260727642a142a0427042a132a241403154214321))).map Grid.toRows)
private def box21932_13_gram7_run0 : Option (Grid 12) := box21932_13_gram7_run0Rows.map Grid.ofRows
private theorem box21932_13_gram7_run0_eq : (box21932_13_gram6_left.bind (run row21932Orientation.signs 32 0x53baa5b9b3a9a396a9b5a674954343a2a732a5329571a3415431a9609760946071a4a674a27497647064a243a04343a2637260727642a142a0427042a132a241403154214321)) = box21932_13_gram7_run0 := by decide +kernel

private def box21932_13_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram7_run0.bind (run row21932Orientation.signs 3 0x53baa5b9b3a9))).map Grid.toRows)
private def box21932_13_gram7_run32 : Option (Grid 12) := box21932_13_gram7_run32Rows.map Grid.ofRows
private theorem box21932_13_gram7_run32_eq : (box21932_13_gram7_run0.bind (run row21932Orientation.signs 3 0x53baa5b9b3a9)) = box21932_13_gram7_run32 := by decide +kernel

private theorem box21932_13_gram7_run : box21932_13_gram6_left.bind (run row21932Orientation.signs 35 0x53baa5b9b3a9a396a9b5a674954343a2a732a5329571a3415431a9609760946071a4a674a27497647064a243a04343a2637260727642a142a0427042a132a241403154214321) = box21932_13_gram7_run32 :=
  run_from_eq row21932Orientation.signs 32 3 0x53baa5b9b3a9a396a9b5a674954343a2a732a5329571a3415431a9609760946071a4a674a27497647064a243a04343a2637260727642a142a0427042a132a241403154214321 box21932_13_gram7_run0_eq (box21932_13_gram7_run32_eq)

def box21932_13_gram7 : Tree 12 := .close 35 0x53baa5b9b3a9a396a9b5a674954343a2a732a5329571a3415431a9609760946071a4a674a27497647064a243a04343a2637260727642a142a0427042a132a241403154214321
private theorem box21932_13_gram7_checked : box21932_13_gram7.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box21932_13_gram7_run (by decide +kernel)

private def box21932_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram6_right.bind (run row21932Orientation.signs 18 0x9764976094609764706443a2607270424031a24343a2a142a042a132a674a274a2437642))).map Grid.toRows)
private def box21932_13_gram8_run0 : Option (Grid 12) := box21932_13_gram8_run0Rows.map Grid.ofRows
private theorem box21932_13_gram8_run0_eq : (box21932_13_gram6_right.bind (run row21932Orientation.signs 18 0x9764976094609764706443a2607270424031a24343a2a142a042a132a674a274a2437642)) = box21932_13_gram8_run0 := by decide +kernel

private theorem box21932_13_gram8_run : box21932_13_gram6_right.bind (run row21932Orientation.signs 18 0x9764976094609764706443a2607270424031a24343a2a142a042a132a674a274a2437642) = box21932_13_gram8_run0 :=
  box21932_13_gram8_run0_eq

private def box21932_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram8_run0 0 0 1 2 (79316586079542) false).map Grid.toRows)
private def box21932_13_gram8_left : Option (Grid 12) := box21932_13_gram8_leftRows.map Grid.ofRows
private theorem box21932_13_gram8_left_eq : splitChild? row21932Orientation.signs box21932_13_gram8_run0 0 0 1 2 (79316586079542) false = box21932_13_gram8_left := by decide +kernel

private def box21932_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram8_run0 0 0 1 2 (79316586079542) true).map Grid.toRows)
private def box21932_13_gram8_right : Option (Grid 12) := box21932_13_gram8_rightRows.map Grid.ofRows
private theorem box21932_13_gram8_right_eq : splitChild? row21932Orientation.signs box21932_13_gram8_run0 0 0 1 2 (79316586079542) true = box21932_13_gram8_right := by decide +kernel

private def box21932_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram8_left.bind (run row21932Orientation.signs 32 0x95baa5b9a9b595baa5b9a9b595baa5b9a9b595baa5b9a9b5a5b9a9b5a5b9a9b595739460a5b9a9b5976495736072a96097609460a5b997647064957360727021a9609760946071a49764706461726072a532a132a03240317021946071a47064a24343a26072a732a13295107064a2436072a342a14270427532403173215321432150213210))).map Grid.toRows)
private def box21932_13_gram9_run0 : Option (Grid 12) := box21932_13_gram9_run0Rows.map Grid.ofRows
private theorem box21932_13_gram9_run0_eq : (box21932_13_gram8_left.bind (run row21932Orientation.signs 32 0x95baa5b9a9b595baa5b9a9b595baa5b9a9b595baa5b9a9b5a5b9a9b5a5b9a9b595739460a5b9a9b5976495736072a96097609460a5b997647064957360727021a9609760946071a49764706461726072a532a132a03240317021946071a47064a24343a26072a732a13295107064a2436072a342a14270427532403173215321432150213210)) = box21932_13_gram9_run0 := by decide +kernel

private def box21932_13_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram9_run0.bind (run row21932Orientation.signs 32 0x95baa5b9a9b595baa5b9a9b595baa5b9a9b595baa5b9a9b5a5b9a9b5a5b9a9b595739460a5b9a9b5976495736072a96097609460a5b997647064957360727021a96097609460))).map Grid.toRows)
private def box21932_13_gram9_run32 : Option (Grid 12) := box21932_13_gram9_run32Rows.map Grid.ofRows
private theorem box21932_13_gram9_run32_eq : (box21932_13_gram9_run0.bind (run row21932Orientation.signs 32 0x95baa5b9a9b595baa5b9a9b595baa5b9a9b595baa5b9a9b5a5b9a9b5a5b9a9b595739460a5b9a9b5976495736072a96097609460a5b997647064957360727021a96097609460)) = box21932_13_gram9_run32 := by decide +kernel

private def box21932_13_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram9_run32.bind (run row21932Orientation.signs 3 0x95baa5b9a9b5))).map Grid.toRows)
private def box21932_13_gram9_run64 : Option (Grid 12) := box21932_13_gram9_run64Rows.map Grid.ofRows
private theorem box21932_13_gram9_run64_eq : (box21932_13_gram9_run32.bind (run row21932Orientation.signs 3 0x95baa5b9a9b5)) = box21932_13_gram9_run64 := by decide +kernel

private theorem box21932_13_gram9_run : box21932_13_gram8_left.bind (run row21932Orientation.signs 67 0x95baa5b9a9b595baa5b9a9b595baa5b9a9b595baa5b9a9b5a5b9a9b5a5b9a9b595739460a5b9a9b5976495736072a96097609460a5b997647064957360727021a9609760946071a49764706461726072a532a132a03240317021946071a47064a24343a26072a732a13295107064a2436072a342a14270427532403173215321432150213210) = box21932_13_gram9_run64 :=
  run_from_eq row21932Orientation.signs 32 35 0x95baa5b9a9b595baa5b9a9b595baa5b9a9b595baa5b9a9b5a5b9a9b5a5b9a9b595739460a5b9a9b5976495736072a96097609460a5b997647064957360727021a9609760946071a49764706461726072a532a132a03240317021946071a47064a24343a26072a732a13295107064a2436072a342a14270427532403173215321432150213210 box21932_13_gram9_run0_eq (run_from_eq row21932Orientation.signs 32 3 0x95baa5b9a9b595baa5b9a9b595baa5b9a9b595baa5b9a9b5a5b9a9b5a5b9a9b595739460a5b9a9b5976495736072a96097609460a5b997647064957360727021a96097609460 box21932_13_gram9_run32_eq (box21932_13_gram9_run64_eq))

private def box21932_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram9_run64 0 0 2 4 (-112112478734601) false).map Grid.toRows)
private def box21932_13_gram9_left : Option (Grid 12) := box21932_13_gram9_leftRows.map Grid.ofRows
private theorem box21932_13_gram9_left_eq : splitChild? row21932Orientation.signs box21932_13_gram9_run64 0 0 2 4 (-112112478734601) false = box21932_13_gram9_left := by decide +kernel

private def box21932_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram9_run64 0 0 2 4 (-112112478734601) true).map Grid.toRows)
private def box21932_13_gram9_right : Option (Grid 12) := box21932_13_gram9_rightRows.map Grid.ofRows
private theorem box21932_13_gram9_right_eq : splitChild? row21932Orientation.signs box21932_13_gram9_run64 0 0 2 4 (-112112478734601) true = box21932_13_gram9_right := by decide +kernel

private def box21932_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram9_left.bind (run row21932Orientation.signs 18 0xa396a9b5954343a26372a53295baa5b9a9b5a674a2749543a24343a27642a34254214321))).map Grid.toRows)
private def box21932_13_gram10_run0 : Option (Grid 12) := box21932_13_gram10_run0Rows.map Grid.ofRows
private theorem box21932_13_gram10_run0_eq : (box21932_13_gram9_left.bind (run row21932Orientation.signs 18 0xa396a9b5954343a26372a53295baa5b9a9b5a674a2749543a24343a27642a34254214321)) = box21932_13_gram10_run0 := by decide +kernel

private theorem box21932_13_gram10_run : box21932_13_gram9_left.bind (run row21932Orientation.signs 18 0xa396a9b5954343a26372a53295baa5b9a9b5a674a2749543a24343a27642a34254214321) = box21932_13_gram10_run0 :=
  box21932_13_gram10_run0_eq

def box21932_13_gram10 : Tree 12 := .close 18 0xa396a9b5954343a26372a53295baa5b9a9b5a674a2749543a24343a27642a34254214321
private theorem box21932_13_gram10_checked : box21932_13_gram10.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram9_left = true :=
  Tree.checkToFrom_close_eq box21932_13_gram10_run (by decide +kernel)

private def box21932_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram9_right.bind (run row21932Orientation.signs 26 0xa396a9b59573a53297617321976095baa5b9a9b5a674a274716491639543a243637260727642a342734261427042542143214021))).map Grid.toRows)
private def box21932_13_gram11_run0 : Option (Grid 12) := box21932_13_gram11_run0Rows.map Grid.ofRows
private theorem box21932_13_gram11_run0_eq : (box21932_13_gram9_right.bind (run row21932Orientation.signs 26 0xa396a9b59573a53297617321976095baa5b9a9b5a674a274716491639543a243637260727642a342734261427042542143214021)) = box21932_13_gram11_run0 := by decide +kernel

private theorem box21932_13_gram11_run : box21932_13_gram9_right.bind (run row21932Orientation.signs 26 0xa396a9b59573a53297617321976095baa5b9a9b5a674a274716491639543a243637260727642a342734261427042542143214021) = box21932_13_gram11_run0 :=
  box21932_13_gram11_run0_eq

def box21932_13_gram11 : Tree 12 := .close 26 0xa396a9b59573a53297617321976095baa5b9a9b5a674a274716491639543a243637260727642a342734261427042542143214021
private theorem box21932_13_gram11_checked : box21932_13_gram11.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram9_right = true :=
  Tree.checkToFrom_close_eq box21932_13_gram11_run (by decide +kernel)

def box21932_13_gram9 : Tree 12 := .split 67 0x95baa5b9a9b595baa5b9a9b595baa5b9a9b595baa5b9a9b5a5b9a9b5a5b9a9b595739460a5b9a9b5976495736072a96097609460a5b997647064957360727021a9609760946071a49764706461726072a532a132a03240317021946071a47064a24343a26072a732a13295107064a2436072a342a14270427532403173215321432150213210 2 4 (-112112478734601) box21932_13_gram10 box21932_13_gram11
private theorem box21932_13_gram9_checked : box21932_13_gram9.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram8_left = true :=
  Tree.checkToFrom_split_eq box21932_13_gram9_run box21932_13_gram9_left_eq box21932_13_gram9_right_eq box21932_13_gram10_checked box21932_13_gram11_checked

private def box21932_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram8_right.bind (run row21932Orientation.signs 32 0x95baa5b9a9b59573a53297819871a960976095baa5b9a9b571a470649573a963a2439143a04363a243a263726072a342a1427042a732a5327532a13281328271a341a241823140317321532143213210))).map Grid.toRows)
private def box21932_13_gram12_run0 : Option (Grid 12) := box21932_13_gram12_run0Rows.map Grid.ofRows
private theorem box21932_13_gram12_run0_eq : (box21932_13_gram8_right.bind (run row21932Orientation.signs 32 0x95baa5b9a9b59573a53297819871a960976095baa5b9a9b571a470649573a963a2439143a04363a243a263726072a342a1427042a732a5327532a13281328271a341a241823140317321532143213210)) = box21932_13_gram12_run0 := by decide +kernel

private def box21932_13_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram12_run0.bind (run row21932Orientation.signs 8 0x95baa5b9a9b59573a53297819871a960))).map Grid.toRows)
private def box21932_13_gram12_run32 : Option (Grid 12) := box21932_13_gram12_run32Rows.map Grid.ofRows
private theorem box21932_13_gram12_run32_eq : (box21932_13_gram12_run0.bind (run row21932Orientation.signs 8 0x95baa5b9a9b59573a53297819871a960)) = box21932_13_gram12_run32 := by decide +kernel

private theorem box21932_13_gram12_run : box21932_13_gram8_right.bind (run row21932Orientation.signs 40 0x95baa5b9a9b59573a53297819871a960976095baa5b9a9b571a470649573a963a2439143a04363a243a263726072a342a1427042a732a5327532a13281328271a341a241823140317321532143213210) = box21932_13_gram12_run32 :=
  run_from_eq row21932Orientation.signs 32 8 0x95baa5b9a9b59573a53297819871a960976095baa5b9a9b571a470649573a963a2439143a04363a243a263726072a342a1427042a732a5327532a13281328271a341a241823140317321532143213210 box21932_13_gram12_run0_eq (box21932_13_gram12_run32_eq)

def box21932_13_gram12 : Tree 12 := .close 40 0x95baa5b9a9b59573a53297819871a960976095baa5b9a9b571a470649573a963a2439143a04363a243a263726072a342a1427042a732a5327532a13281328271a341a241823140317321532143213210
private theorem box21932_13_gram12_checked : box21932_13_gram12.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box21932_13_gram12_run (by decide +kernel)

def box21932_13_gram8 : Tree 12 := .split 18 0x9764976094609764706443a2607270424031a24343a2a142a042a132a674a274a2437642 1 2 (79316586079542) box21932_13_gram9 box21932_13_gram12
private theorem box21932_13_gram8_checked : box21932_13_gram8.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box21932_13_gram8_run box21932_13_gram8_left_eq box21932_13_gram8_right_eq box21932_13_gram9_checked box21932_13_gram12_checked

def box21932_13_gram6 : Tree 12 := .split 11 0x43a2a1329460a274a743a24370327321532143213210 2 4 (-117883457811539) box21932_13_gram7 box21932_13_gram8
private theorem box21932_13_gram6_checked : box21932_13_gram6.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box21932_13_gram6_run box21932_13_gram6_left_eq box21932_13_gram6_right_eq box21932_13_gram7_checked box21932_13_gram8_checked

def box21932_13_gram4 : Tree 12 := .split 0 0x0 1 2 (71708405539838) box21932_13_gram5 box21932_13_gram6
private theorem box21932_13_gram4_checked : box21932_13_gram4.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box21932_13_gram4_run box21932_13_gram4_left_eq box21932_13_gram4_right_eq box21932_13_gram5_checked box21932_13_gram6_checked

def box21932_13_gram2 : Tree 12 := .split 11 0x43a2a274a743a2434351423154213210215353213210 2 4 (-129425415965415) box21932_13_gram3 box21932_13_gram4
private theorem box21932_13_gram2_checked : box21932_13_gram2.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box21932_13_gram2_run box21932_13_gram2_left_eq box21932_13_gram2_right_eq box21932_13_gram3_checked box21932_13_gram4_checked

private def box21932_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram1_right.bind (run row21932Orientation.signs 32 0x53baa5b9b3a9a9b59573a963637297627642a3427342a5327532957153719761a34142317321532143219210321071a461a421a4a674a2749764a243914343a27642a14261427532a132423173214321946021303210a274a743a243437260727642703242314031432121303210))).map Grid.toRows)
private def box21932_13_gram13_run0 : Option (Grid 12) := box21932_13_gram13_run0Rows.map Grid.ofRows
private theorem box21932_13_gram13_run0_eq : (box21932_13_gram1_right.bind (run row21932Orientation.signs 32 0x53baa5b9b3a9a9b59573a963637297627642a3427342a5327532957153719761a34142317321532143219210321071a461a421a4a674a2749764a243914343a27642a14261427532a132423173214321946021303210a274a743a243437260727642703242314031432121303210)) = box21932_13_gram13_run0 := by decide +kernel

private def box21932_13_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram13_run0.bind (run row21932Orientation.signs 23 0x53baa5b9b3a9a9b59573a963637297627642a3427342a5327532957153719761a341423173215321432192103210))).map Grid.toRows)
private def box21932_13_gram13_run32 : Option (Grid 12) := box21932_13_gram13_run32Rows.map Grid.ofRows
private theorem box21932_13_gram13_run32_eq : (box21932_13_gram13_run0.bind (run row21932Orientation.signs 23 0x53baa5b9b3a9a9b59573a963637297627642a3427342a5327532957153719761a341423173215321432192103210)) = box21932_13_gram13_run32 := by decide +kernel

private theorem box21932_13_gram13_run : box21932_13_gram1_right.bind (run row21932Orientation.signs 55 0x53baa5b9b3a9a9b59573a963637297627642a3427342a5327532957153719761a34142317321532143219210321071a461a421a4a674a2749764a243914343a27642a14261427532a132423173214321946021303210a274a743a243437260727642703242314031432121303210) = box21932_13_gram13_run32 :=
  run_from_eq row21932Orientation.signs 32 23 0x53baa5b9b3a9a9b59573a963637297627642a3427342a5327532957153719761a34142317321532143219210321071a461a421a4a674a2749764a243914343a27642a14261427532a132423173214321946021303210a274a743a243437260727642703242314031432121303210 box21932_13_gram13_run0_eq (box21932_13_gram13_run32_eq)

def box21932_13_gram13 : Tree 12 := .close 55 0x53baa5b9b3a9a9b59573a963637297627642a3427342a5327532957153719761a34142317321532143219210321071a461a421a4a674a2749764a243914343a27642a14261427532a132423173214321946021303210a274a743a243437260727642703242314031432121303210
private theorem box21932_13_gram13_checked : box21932_13_gram13.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box21932_13_gram13_run (by decide +kernel)

def box21932_13_gram1 : Tree 12 := .split 16 0x2130321021532130321021532130321021532130321021532130321021532130 1 2 (86924766619247) box21932_13_gram2 box21932_13_gram13
theorem box21932_13_gram1_checked : box21932_13_gram1.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box21932_13_gram1_run box21932_13_gram1_left_eq box21932_13_gram1_right_eq box21932_13_gram2_checked box21932_13_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
