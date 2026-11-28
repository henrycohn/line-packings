module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12109 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12109_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12109Pattern row12109Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box12109_2_start : Option (Grid 12) := box12109_2_startRows.map Grid.ofRows
private theorem box12109_2_start_eq : (some (angleStart row12109Pattern row12109Cuts (204526754952379, 204896190859312))) = box12109_2_start := by decide +kernel

private def box12109_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_2_start.bind (run row12109Orientation.signs 6 0x321021303210a8b5917475a3))).map Grid.toRows)
private def box12109_2_gram0_run0 : Option (Grid 12) := box12109_2_gram0_run0Rows.map Grid.ofRows
private theorem box12109_2_gram0_run0_eq : (box12109_2_start.bind (run row12109Orientation.signs 6 0x321021303210a8b5917475a3)) = box12109_2_gram0_run0 := by decide +kernel

private theorem box12109_2_gram0_run : box12109_2_start.bind (run row12109Orientation.signs 6 0x321021303210a8b5917475a3) = box12109_2_gram0_run0 :=
  box12109_2_gram0_run0_eq

private def box12109_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_2_gram0_run0 0 0 2 8 (-110324860391599) false).map Grid.toRows)
private def box12109_2_gram0_left : Option (Grid 12) := box12109_2_gram0_leftRows.map Grid.ofRows
private theorem box12109_2_gram0_left_eq : splitChild? row12109Orientation.signs box12109_2_gram0_run0 0 0 2 8 (-110324860391599) false = box12109_2_gram0_left := by decide +kernel

private def box12109_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_2_gram0_run0 0 0 2 8 (-110324860391599) true).map Grid.toRows)
private def box12109_2_gram0_right : Option (Grid 12) := box12109_2_gram0_rightRows.map Grid.ofRows
private theorem box12109_2_gram0_right_eq : splitChild? row12109Orientation.signs box12109_2_gram0_run0 0 0 2 8 (-110324860391599) true = box12109_2_gram0_right := by decide +kernel

private def box12109_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_2_gram0_left.bind (run row12109Orientation.signs 4 0x92b672b6b2853280))).map Grid.toRows)
private def box12109_2_gram1_run0 : Option (Grid 12) := box12109_2_gram1_run0Rows.map Grid.ofRows
private theorem box12109_2_gram1_run0_eq : (box12109_2_gram0_left.bind (run row12109Orientation.signs 4 0x92b672b6b2853280)) = box12109_2_gram1_run0 := by decide +kernel

private theorem box12109_2_gram1_run : box12109_2_gram0_left.bind (run row12109Orientation.signs 4 0x92b672b6b2853280) = box12109_2_gram1_run0 :=
  box12109_2_gram1_run0_eq

private def box12109_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_2_gram1_run0 0 0 2 3 (77747045627367) false).map Grid.toRows)
private def box12109_2_gram1_left : Option (Grid 12) := box12109_2_gram1_leftRows.map Grid.ofRows
private theorem box12109_2_gram1_left_eq : splitChild? row12109Orientation.signs box12109_2_gram1_run0 0 0 2 3 (77747045627367) false = box12109_2_gram1_left := by decide +kernel

private def box12109_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_2_gram1_run0 0 0 2 3 (77747045627367) true).map Grid.toRows)
private def box12109_2_gram1_right : Option (Grid 12) := box12109_2_gram1_rightRows.map Grid.ofRows
private theorem box12109_2_gram1_right_eq : splitChild? row12109Orientation.signs box12109_2_gram1_run0 0 0 2 3 (77747045627367) true = box12109_2_gram1_right := by decide +kernel

private def box12109_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_2_gram1_left.bind (run row12109Orientation.signs 3 0x7283a2532130))).map Grid.toRows)
private def box12109_2_gram2_run0 : Option (Grid 12) := box12109_2_gram2_run0Rows.map Grid.ofRows
private theorem box12109_2_gram2_run0_eq : (box12109_2_gram1_left.bind (run row12109Orientation.signs 3 0x7283a2532130)) = box12109_2_gram2_run0 := by decide +kernel

private theorem box12109_2_gram2_run : box12109_2_gram1_left.bind (run row12109Orientation.signs 3 0x7283a2532130) = box12109_2_gram2_run0 :=
  box12109_2_gram2_run0_eq

private def box12109_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_2_gram2_run0 0 0 2 8 (-157610525625456) false).map Grid.toRows)
private def box12109_2_gram2_left : Option (Grid 12) := box12109_2_gram2_leftRows.map Grid.ofRows
private theorem box12109_2_gram2_left_eq : splitChild? row12109Orientation.signs box12109_2_gram2_run0 0 0 2 8 (-157610525625456) false = box12109_2_gram2_left := by decide +kernel

private def box12109_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_2_gram2_run0 0 0 2 8 (-157610525625456) true).map Grid.toRows)
private def box12109_2_gram2_right : Option (Grid 12) := box12109_2_gram2_rightRows.map Grid.ofRows
private theorem box12109_2_gram2_right_eq : splitChild? row12109Orientation.signs box12109_2_gram2_run0 0 0 2 8 (-157610525625456) true = box12109_2_gram2_right := by decide +kernel

private def box12109_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_2_gram2_left.bind (run row12109Orientation.signs 31 0xa9b72197b2969172b9629271b2967285927175b995b89172b96292712197728575b9759895b8b9624297b29651a495829172b962a132927121977283b082))).map Grid.toRows)
private def box12109_2_gram3_run0 : Option (Grid 12) := box12109_2_gram3_run0Rows.map Grid.ofRows
private theorem box12109_2_gram3_run0_eq : (box12109_2_gram2_left.bind (run row12109Orientation.signs 31 0xa9b72197b2969172b9629271b2967285927175b995b89172b96292712197728575b9759895b8b9624297b29651a495829172b962a132927121977283b082)) = box12109_2_gram3_run0 := by decide +kernel

private theorem box12109_2_gram3_run : box12109_2_gram2_left.bind (run row12109Orientation.signs 31 0xa9b72197b2969172b9629271b2967285927175b995b89172b96292712197728575b9759895b8b9624297b29651a495829172b962a132927121977283b082) = box12109_2_gram3_run0 :=
  box12109_2_gram3_run0_eq

private def box12109_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_2_gram3_run0 0 0 2 3 (46750287775626) false).map Grid.toRows)
private def box12109_2_gram3_left : Option (Grid 12) := box12109_2_gram3_leftRows.map Grid.ofRows
private theorem box12109_2_gram3_left_eq : splitChild? row12109Orientation.signs box12109_2_gram3_run0 0 0 2 3 (46750287775626) false = box12109_2_gram3_left := by decide +kernel

private def box12109_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_2_gram3_run0 0 0 2 3 (46750287775626) true).map Grid.toRows)
private def box12109_2_gram3_right : Option (Grid 12) := box12109_2_gram3_rightRows.map Grid.ofRows
private theorem box12109_2_gram3_right_eq : splitChild? row12109Orientation.signs box12109_2_gram3_run0 0 0 2 3 (46750287775626) true = box12109_2_gram3_right := by decide +kernel

private def box12109_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_2_gram3_left.bind (run row12109Orientation.signs 32 0x30b1b081b0414031b32143212130b1204310321081baa1b7b1972197b296b195b1a491a4a19443729172b962a132513292714021b12095b8a9b742972197b29691a4a1947283a253b4a29172b962a1329271427121304210))).map Grid.toRows)
private def box12109_2_gram4_run0 : Option (Grid 12) := box12109_2_gram4_run0Rows.map Grid.ofRows
private theorem box12109_2_gram4_run0_eq : (box12109_2_gram3_left.bind (run row12109Orientation.signs 32 0x30b1b081b0414031b32143212130b1204310321081baa1b7b1972197b296b195b1a491a4a19443729172b962a132513292714021b12095b8a9b742972197b29691a4a1947283a253b4a29172b962a1329271427121304210)) = box12109_2_gram4_run0 := by decide +kernel

private def box12109_2_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_2_gram4_run0.bind (run row12109Orientation.signs 12 0x30b1b081b0414031b32143212130b1204310321081baa1b7))).map Grid.toRows)
private def box12109_2_gram4_run32 : Option (Grid 12) := box12109_2_gram4_run32Rows.map Grid.ofRows
private theorem box12109_2_gram4_run32_eq : (box12109_2_gram4_run0.bind (run row12109Orientation.signs 12 0x30b1b081b0414031b32143212130b1204310321081baa1b7)) = box12109_2_gram4_run32 := by decide +kernel

private theorem box12109_2_gram4_run : box12109_2_gram3_left.bind (run row12109Orientation.signs 44 0x30b1b081b0414031b32143212130b1204310321081baa1b7b1972197b296b195b1a491a4a19443729172b962a132513292714021b12095b8a9b742972197b29691a4a1947283a253b4a29172b962a1329271427121304210) = box12109_2_gram4_run32 :=
  run_from_eq row12109Orientation.signs 32 12 0x30b1b081b0414031b32143212130b1204310321081baa1b7b1972197b296b195b1a491a4a19443729172b962a132513292714021b12095b8a9b742972197b29691a4a1947283a253b4a29172b962a1329271427121304210 box12109_2_gram4_run0_eq (box12109_2_gram4_run32_eq)

def box12109_2_gram4 : Tree 12 := .close 44 0x30b1b081b0414031b32143212130b1204310321081baa1b7b1972197b296b195b1a491a4a19443729172b962a132513292714021b12095b8a9b742972197b29691a4a1947283a253b4a29172b962a1329271427121304210
private theorem box12109_2_gram4_checked : box12109_2_gram4.checkToFrom row12109Orientation.signs (fun _ => false) box12109_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box12109_2_gram4_run (by decide +kernel)

private def box12109_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_2_gram3_right.bind (run row12109Orientation.signs 2 0x97212130))).map Grid.toRows)
private def box12109_2_gram5_run0 : Option (Grid 12) := box12109_2_gram5_run0Rows.map Grid.ofRows
private theorem box12109_2_gram5_run0_eq : (box12109_2_gram3_right.bind (run row12109Orientation.signs 2 0x97212130)) = box12109_2_gram5_run0 := by decide +kernel

private theorem box12109_2_gram5_run : box12109_2_gram3_right.bind (run row12109Orientation.signs 2 0x97212130) = box12109_2_gram5_run0 :=
  box12109_2_gram5_run0_eq

def box12109_2_gram5 : Tree 12 := .close 2 0x97212130
private theorem box12109_2_gram5_checked : box12109_2_gram5.checkToFrom row12109Orientation.signs (fun _ => false) box12109_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box12109_2_gram5_run (by decide +kernel)

def box12109_2_gram3 : Tree 12 := .split 31 0xa9b72197b2969172b9629271b2967285927175b995b89172b96292712197728575b9759895b8b9624297b29651a495829172b962a132927121977283b082 2 3 (46750287775626) box12109_2_gram4 box12109_2_gram5
private theorem box12109_2_gram3_checked : box12109_2_gram3.checkToFrom row12109Orientation.signs (fun _ => false) box12109_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box12109_2_gram3_run box12109_2_gram3_left_eq box12109_2_gram3_right_eq box12109_2_gram4_checked box12109_2_gram5_checked

private def box12109_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_2_gram2_right.bind (run row12109Orientation.signs 3 0x92b672b6b285))).map Grid.toRows)
private def box12109_2_gram6_run0 : Option (Grid 12) := box12109_2_gram6_run0Rows.map Grid.ofRows
private theorem box12109_2_gram6_run0_eq : (box12109_2_gram2_right.bind (run row12109Orientation.signs 3 0x92b672b6b285)) = box12109_2_gram6_run0 := by decide +kernel

private theorem box12109_2_gram6_run : box12109_2_gram2_right.bind (run row12109Orientation.signs 3 0x92b672b6b285) = box12109_2_gram6_run0 :=
  box12109_2_gram6_run0_eq

private def box12109_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_2_gram6_run0 0 0 2 3 (46750287775626) false).map Grid.toRows)
private def box12109_2_gram6_left : Option (Grid 12) := box12109_2_gram6_leftRows.map Grid.ofRows
private theorem box12109_2_gram6_left_eq : splitChild? row12109Orientation.signs box12109_2_gram6_run0 0 0 2 3 (46750287775626) false = box12109_2_gram6_left := by decide +kernel

private def box12109_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_2_gram6_run0 0 0 2 3 (46750287775626) true).map Grid.toRows)
private def box12109_2_gram6_right : Option (Grid 12) := box12109_2_gram6_rightRows.map Grid.ofRows
private theorem box12109_2_gram6_right_eq : splitChild? row12109Orientation.signs box12109_2_gram6_run0 0 0 2 3 (46750287775626) true = box12109_2_gram6_right := by decide +kernel

private def box12109_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_2_gram6_left.bind (run row12109Orientation.signs 14 0xb9a4a9b7b4a7b4a274a2b96292714271429721977283729192712130))).map Grid.toRows)
private def box12109_2_gram7_run0 : Option (Grid 12) := box12109_2_gram7_run0Rows.map Grid.ofRows
private theorem box12109_2_gram7_run0_eq : (box12109_2_gram6_left.bind (run row12109Orientation.signs 14 0xb9a4a9b7b4a7b4a274a2b96292714271429721977283729192712130)) = box12109_2_gram7_run0 := by decide +kernel

private theorem box12109_2_gram7_run : box12109_2_gram6_left.bind (run row12109Orientation.signs 14 0xb9a4a9b7b4a7b4a274a2b96292714271429721977283729192712130) = box12109_2_gram7_run0 :=
  box12109_2_gram7_run0_eq

def box12109_2_gram7 : Tree 12 := .close 14 0xb9a4a9b7b4a7b4a274a2b96292714271429721977283729192712130
private theorem box12109_2_gram7_checked : box12109_2_gram7.checkToFrom row12109Orientation.signs (fun _ => false) box12109_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box12109_2_gram7_run (by decide +kernel)

private def box12109_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_2_gram6_right.bind (run row12109Orientation.signs 3 0x738272912130))).map Grid.toRows)
private def box12109_2_gram8_run0 : Option (Grid 12) := box12109_2_gram8_run0Rows.map Grid.ofRows
private theorem box12109_2_gram8_run0_eq : (box12109_2_gram6_right.bind (run row12109Orientation.signs 3 0x738272912130)) = box12109_2_gram8_run0 := by decide +kernel

private theorem box12109_2_gram8_run : box12109_2_gram6_right.bind (run row12109Orientation.signs 3 0x738272912130) = box12109_2_gram8_run0 :=
  box12109_2_gram8_run0_eq

def box12109_2_gram8 : Tree 12 := .close 3 0x738272912130
private theorem box12109_2_gram8_checked : box12109_2_gram8.checkToFrom row12109Orientation.signs (fun _ => false) box12109_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box12109_2_gram8_run (by decide +kernel)

def box12109_2_gram6 : Tree 12 := .split 3 0x92b672b6b285 2 3 (46750287775626) box12109_2_gram7 box12109_2_gram8
private theorem box12109_2_gram6_checked : box12109_2_gram6.checkToFrom row12109Orientation.signs (fun _ => false) box12109_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box12109_2_gram6_run box12109_2_gram6_left_eq box12109_2_gram6_right_eq box12109_2_gram7_checked box12109_2_gram8_checked

def box12109_2_gram2 : Tree 12 := .split 3 0x7283a2532130 2 8 (-157610525625456) box12109_2_gram3 box12109_2_gram6
private theorem box12109_2_gram2_checked : box12109_2_gram2.checkToFrom row12109Orientation.signs (fun _ => false) box12109_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box12109_2_gram2_run box12109_2_gram2_left_eq box12109_2_gram2_right_eq box12109_2_gram3_checked box12109_2_gram6_checked

private def box12109_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_2_gram1_right.bind (run row12109Orientation.signs 3 0x738272912130))).map Grid.toRows)
private def box12109_2_gram9_run0 : Option (Grid 12) := box12109_2_gram9_run0Rows.map Grid.ofRows
private theorem box12109_2_gram9_run0_eq : (box12109_2_gram1_right.bind (run row12109Orientation.signs 3 0x738272912130)) = box12109_2_gram9_run0 := by decide +kernel

private theorem box12109_2_gram9_run : box12109_2_gram1_right.bind (run row12109Orientation.signs 3 0x738272912130) = box12109_2_gram9_run0 :=
  box12109_2_gram9_run0_eq

def box12109_2_gram9 : Tree 12 := .close 3 0x738272912130
private theorem box12109_2_gram9_checked : box12109_2_gram9.checkToFrom row12109Orientation.signs (fun _ => false) box12109_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box12109_2_gram9_run (by decide +kernel)

def box12109_2_gram1 : Tree 12 := .split 4 0x92b672b6b2853280 2 3 (77747045627367) box12109_2_gram2 box12109_2_gram9
private theorem box12109_2_gram1_checked : box12109_2_gram1.checkToFrom row12109Orientation.signs (fun _ => false) box12109_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box12109_2_gram1_run box12109_2_gram1_left_eq box12109_2_gram1_right_eq box12109_2_gram2_checked box12109_2_gram9_checked

private theorem box12109_2_gram10_run : box12109_2_gram0_right.bind (run row12109Orientation.signs 0 0x0) = box12109_2_gram0_right :=
  run_from_zero row12109Orientation.signs 0 box12109_2_gram0_right

private def box12109_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_2_gram0_right 0 0 2 3 (82651441773904) false).map Grid.toRows)
private def box12109_2_gram10_left : Option (Grid 12) := box12109_2_gram10_leftRows.map Grid.ofRows
private theorem box12109_2_gram10_left_eq : splitChild? row12109Orientation.signs box12109_2_gram0_right 0 0 2 3 (82651441773904) false = box12109_2_gram10_left := by decide +kernel

private def box12109_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_2_gram0_right 0 0 2 3 (82651441773904) true).map Grid.toRows)
private def box12109_2_gram10_right : Option (Grid 12) := box12109_2_gram10_rightRows.map Grid.ofRows
private theorem box12109_2_gram10_right_eq : splitChild? row12109Orientation.signs box12109_2_gram0_right 0 0 2 3 (82651441773904) true = box12109_2_gram10_right := by decide +kernel

private def box12109_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_2_gram10_left.bind (run row12109Orientation.signs 8 0xb1a7a132927172a572a3b253a2532130))).map Grid.toRows)
private def box12109_2_gram11_run0 : Option (Grid 12) := box12109_2_gram11_run0Rows.map Grid.ofRows
private theorem box12109_2_gram11_run0_eq : (box12109_2_gram10_left.bind (run row12109Orientation.signs 8 0xb1a7a132927172a572a3b253a2532130)) = box12109_2_gram11_run0 := by decide +kernel

private theorem box12109_2_gram11_run : box12109_2_gram10_left.bind (run row12109Orientation.signs 8 0xb1a7a132927172a572a3b253a2532130) = box12109_2_gram11_run0 :=
  box12109_2_gram11_run0_eq

private def box12109_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_2_gram11_run0 0 0 2 8 (-63039195157743) false).map Grid.toRows)
private def box12109_2_gram11_left : Option (Grid 12) := box12109_2_gram11_leftRows.map Grid.ofRows
private theorem box12109_2_gram11_left_eq : splitChild? row12109Orientation.signs box12109_2_gram11_run0 0 0 2 8 (-63039195157743) false = box12109_2_gram11_left := by decide +kernel

private def box12109_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_2_gram11_run0 0 0 2 8 (-63039195157743) true).map Grid.toRows)
private def box12109_2_gram11_right : Option (Grid 12) := box12109_2_gram11_rightRows.map Grid.ofRows
private theorem box12109_2_gram11_right_eq : splitChild? row12109Orientation.signs box12109_2_gram11_run0 0 0 2 8 (-63039195157743) true = box12109_2_gram11_right := by decide +kernel

private def box12109_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_2_gram11_left.bind (run row12109Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12109_2_gram12_run0 : Option (Grid 12) := box12109_2_gram12_run0Rows.map Grid.ofRows
private theorem box12109_2_gram12_run0_eq : (box12109_2_gram11_left.bind (run row12109Orientation.signs 1 0x7285)) = box12109_2_gram12_run0 := by decide +kernel

private theorem box12109_2_gram12_run : box12109_2_gram11_left.bind (run row12109Orientation.signs 1 0x7285) = box12109_2_gram12_run0 :=
  box12109_2_gram12_run0_eq

private def box12109_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_2_gram12_run0 0 0 2 3 (49202485848895) false).map Grid.toRows)
private def box12109_2_gram12_left : Option (Grid 12) := box12109_2_gram12_leftRows.map Grid.ofRows
private theorem box12109_2_gram12_left_eq : splitChild? row12109Orientation.signs box12109_2_gram12_run0 0 0 2 3 (49202485848895) false = box12109_2_gram12_left := by decide +kernel

private def box12109_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_2_gram12_run0 0 0 2 3 (49202485848895) true).map Grid.toRows)
private def box12109_2_gram12_right : Option (Grid 12) := box12109_2_gram12_rightRows.map Grid.ofRows
private theorem box12109_2_gram12_right_eq : splitChild? row12109Orientation.signs box12109_2_gram12_run0 0 0 2 3 (49202485848895) true = box12109_2_gram12_right := by decide +kernel

private def box12109_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_2_gram12_left.bind (run row12109Orientation.signs 12 0xb3a2b382b372b296b2859271b9a7a98772a37283a253a832))).map Grid.toRows)
private def box12109_2_gram13_run0 : Option (Grid 12) := box12109_2_gram13_run0Rows.map Grid.ofRows
private theorem box12109_2_gram13_run0_eq : (box12109_2_gram12_left.bind (run row12109Orientation.signs 12 0xb3a2b382b372b296b2859271b9a7a98772a37283a253a832)) = box12109_2_gram13_run0 := by decide +kernel

private theorem box12109_2_gram13_run : box12109_2_gram12_left.bind (run row12109Orientation.signs 12 0xb3a2b382b372b296b2859271b9a7a98772a37283a253a832) = box12109_2_gram13_run0 :=
  box12109_2_gram13_run0_eq

def box12109_2_gram13 : Tree 12 := .close 12 0xb3a2b382b372b296b2859271b9a7a98772a37283a253a832
private theorem box12109_2_gram13_checked : box12109_2_gram13.checkToFrom row12109Orientation.signs (fun _ => false) box12109_2_gram12_left = true :=
  Tree.checkToFrom_close_eq box12109_2_gram13_run (by decide +kernel)

private def box12109_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_2_gram12_right.bind (run row12109Orientation.signs 9 0x42717241742142a7429772a3729192712130))).map Grid.toRows)
private def box12109_2_gram14_run0 : Option (Grid 12) := box12109_2_gram14_run0Rows.map Grid.ofRows
private theorem box12109_2_gram14_run0_eq : (box12109_2_gram12_right.bind (run row12109Orientation.signs 9 0x42717241742142a7429772a3729192712130)) = box12109_2_gram14_run0 := by decide +kernel

private theorem box12109_2_gram14_run : box12109_2_gram12_right.bind (run row12109Orientation.signs 9 0x42717241742142a7429772a3729192712130) = box12109_2_gram14_run0 :=
  box12109_2_gram14_run0_eq

def box12109_2_gram14 : Tree 12 := .close 9 0x42717241742142a7429772a3729192712130
private theorem box12109_2_gram14_checked : box12109_2_gram14.checkToFrom row12109Orientation.signs (fun _ => false) box12109_2_gram12_right = true :=
  Tree.checkToFrom_close_eq box12109_2_gram14_run (by decide +kernel)

def box12109_2_gram12 : Tree 12 := .split 1 0x7285 2 3 (49202485848895) box12109_2_gram13 box12109_2_gram14
private theorem box12109_2_gram12_checked : box12109_2_gram12.checkToFrom row12109Orientation.signs (fun _ => false) box12109_2_gram11_left = true :=
  Tree.checkToFrom_split_eq box12109_2_gram12_run box12109_2_gram12_left_eq box12109_2_gram12_right_eq box12109_2_gram13_checked box12109_2_gram14_checked

private def box12109_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_2_gram11_right.bind (run row12109Orientation.signs 19 0xb173b382b1828132218021a9b8a7a18792b6b296a9858194a832b9a784a7a387a9829582a832))).map Grid.toRows)
private def box12109_2_gram15_run0 : Option (Grid 12) := box12109_2_gram15_run0Rows.map Grid.ofRows
private theorem box12109_2_gram15_run0_eq : (box12109_2_gram11_right.bind (run row12109Orientation.signs 19 0xb173b382b1828132218021a9b8a7a18792b6b296a9858194a832b9a784a7a387a9829582a832)) = box12109_2_gram15_run0 := by decide +kernel

private theorem box12109_2_gram15_run : box12109_2_gram11_right.bind (run row12109Orientation.signs 19 0xb173b382b1828132218021a9b8a7a18792b6b296a9858194a832b9a784a7a387a9829582a832) = box12109_2_gram15_run0 :=
  box12109_2_gram15_run0_eq

def box12109_2_gram15 : Tree 12 := .close 19 0xb173b382b1828132218021a9b8a7a18792b6b296a9858194a832b9a784a7a387a9829582a832
private theorem box12109_2_gram15_checked : box12109_2_gram15.checkToFrom row12109Orientation.signs (fun _ => false) box12109_2_gram11_right = true :=
  Tree.checkToFrom_close_eq box12109_2_gram15_run (by decide +kernel)

def box12109_2_gram11 : Tree 12 := .split 8 0xb1a7a132927172a572a3b253a2532130 2 8 (-63039195157743) box12109_2_gram12 box12109_2_gram15
private theorem box12109_2_gram11_checked : box12109_2_gram11.checkToFrom row12109Orientation.signs (fun _ => false) box12109_2_gram10_left = true :=
  Tree.checkToFrom_split_eq box12109_2_gram11_run box12109_2_gram11_left_eq box12109_2_gram11_right_eq box12109_2_gram12_checked box12109_2_gram15_checked

private def box12109_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_2_gram10_right.bind (run row12109Orientation.signs 17 0x40324271403143214021321042a772a372412130321042a742977291927172302130))).map Grid.toRows)
private def box12109_2_gram16_run0 : Option (Grid 12) := box12109_2_gram16_run0Rows.map Grid.ofRows
private theorem box12109_2_gram16_run0_eq : (box12109_2_gram10_right.bind (run row12109Orientation.signs 17 0x40324271403143214021321042a772a372412130321042a742977291927172302130)) = box12109_2_gram16_run0 := by decide +kernel

private theorem box12109_2_gram16_run : box12109_2_gram10_right.bind (run row12109Orientation.signs 17 0x40324271403143214021321042a772a372412130321042a742977291927172302130) = box12109_2_gram16_run0 :=
  box12109_2_gram16_run0_eq

def box12109_2_gram16 : Tree 12 := .close 17 0x40324271403143214021321042a772a372412130321042a742977291927172302130
private theorem box12109_2_gram16_checked : box12109_2_gram16.checkToFrom row12109Orientation.signs (fun _ => false) box12109_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box12109_2_gram16_run (by decide +kernel)

def box12109_2_gram10 : Tree 12 := .split 0 0x0 2 3 (82651441773904) box12109_2_gram11 box12109_2_gram16
private theorem box12109_2_gram10_checked : box12109_2_gram10.checkToFrom row12109Orientation.signs (fun _ => false) box12109_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box12109_2_gram10_run box12109_2_gram10_left_eq box12109_2_gram10_right_eq box12109_2_gram11_checked box12109_2_gram16_checked

def box12109_2_gram0 : Tree 12 := .split 6 0x321021303210a8b5917475a3 2 8 (-110324860391599) box12109_2_gram1 box12109_2_gram10
private theorem box12109_2_gram0_checked : box12109_2_gram0.checkToFrom row12109Orientation.signs (fun _ => false) box12109_2_start = true :=
  Tree.checkToFrom_split_eq box12109_2_gram0_run box12109_2_gram0_left_eq box12109_2_gram0_right_eq box12109_2_gram1_checked box12109_2_gram10_checked

def box12109_2 : CoherenceTree 12 := .box box12109_2_gram0

theorem box12109_2_checked : box12109_2.withAngles row12109Pattern row12109Orientation.signs row12109Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12109Pattern) (s := row12109Orientation.signs) (cuts := row12109Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box12109_2_gram0)
    box12109_2_start_eq box12109_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
