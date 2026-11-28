module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5498 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5498_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5498Pattern row5498Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box5498_3_start : Option (Grid 12) := box5498_3_startRows.map Grid.ofRows
private theorem box5498_3_start_eq : (some (angleStart row5498Pattern row5498Cuts (204896190859312, 205265626766245))) = box5498_3_start := by decide +kernel

private def box5498_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_start.bind (run row5498Orientation.signs 8 0x21303210b163716332612130321076b3326121303210b37676b32130b37675a476b33261403121303210))).map Grid.toRows)
private def box5498_3_gram0_run0 : Option (Grid 12) := box5498_3_gram0_run0Rows.map Grid.ofRows
private theorem box5498_3_gram0_run0_eq : (box5498_3_start.bind (run row5498Orientation.signs 8 0x21303210b163716332612130321076b3326121303210b37676b32130b37675a476b33261403121303210)) = box5498_3_gram0_run0 := by decide +kernel

private def box5498_3_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram0_run0.bind (run row5498Orientation.signs 8 0x21303210b163716332612130321076b3326121303210b37676b3))).map Grid.toRows)
private def box5498_3_gram0_run8 : Option (Grid 12) := box5498_3_gram0_run8Rows.map Grid.ofRows
private theorem box5498_3_gram0_run8_eq : (box5498_3_gram0_run0.bind (run row5498Orientation.signs 8 0x21303210b163716332612130321076b3326121303210b37676b3)) = box5498_3_gram0_run8 := by decide +kernel

private def box5498_3_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram0_run8.bind (run row5498Orientation.signs 5 0x21303210b16371633261))).map Grid.toRows)
private def box5498_3_gram0_run16 : Option (Grid 12) := box5498_3_gram0_run16Rows.map Grid.ofRows
private theorem box5498_3_gram0_run16_eq : (box5498_3_gram0_run8.bind (run row5498Orientation.signs 5 0x21303210b16371633261)) = box5498_3_gram0_run16 := by decide +kernel

private theorem box5498_3_gram0_run : box5498_3_start.bind (run row5498Orientation.signs 21 0x21303210b163716332612130321076b3326121303210b37676b32130b37675a476b33261403121303210) = box5498_3_gram0_run16 :=
  run_from_eq row5498Orientation.signs 8 13 0x21303210b163716332612130321076b3326121303210b37676b32130b37675a476b33261403121303210 box5498_3_gram0_run0_eq (run_from_eq row5498Orientation.signs 8 5 0x21303210b163716332612130321076b3326121303210b37676b3 box5498_3_gram0_run8_eq (box5498_3_gram0_run16_eq))

private def box5498_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram0_run16 0 0 2 8 (-111046945961444) false).map Grid.toRows)
private def box5498_3_gram0_left : Option (Grid 12) := box5498_3_gram0_leftRows.map Grid.ofRows
private theorem box5498_3_gram0_left_eq : splitChild? row5498Orientation.signs box5498_3_gram0_run16 0 0 2 8 (-111046945961444) false = box5498_3_gram0_left := by decide +kernel

private def box5498_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram0_run16 0 0 2 8 (-111046945961444) true).map Grid.toRows)
private def box5498_3_gram0_right : Option (Grid 12) := box5498_3_gram0_rightRows.map Grid.ofRows
private theorem box5498_3_gram0_right_eq : splitChild? row5498Orientation.signs box5498_3_gram0_run16 0 0 2 8 (-111046945961444) true = box5498_3_gram0_right := by decide +kernel

private def box5498_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram0_left.bind (run row5498Orientation.signs 7 0x3210603221303261213032107263))).map Grid.toRows)
private def box5498_3_gram1_run0 : Option (Grid 12) := box5498_3_gram1_run0Rows.map Grid.ofRows
private theorem box5498_3_gram1_run0_eq : (box5498_3_gram0_left.bind (run row5498Orientation.signs 7 0x3210603221303261213032107263)) = box5498_3_gram1_run0 := by decide +kernel

private theorem box5498_3_gram1_run : box5498_3_gram0_left.bind (run row5498Orientation.signs 7 0x3210603221303261213032107263) = box5498_3_gram1_run0 :=
  box5498_3_gram1_run0_eq

private def box5498_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram1_run0 0 0 3 8 (111046945961443) false).map Grid.toRows)
private def box5498_3_gram1_left : Option (Grid 12) := box5498_3_gram1_leftRows.map Grid.ofRows
private theorem box5498_3_gram1_left_eq : splitChild? row5498Orientation.signs box5498_3_gram1_run0 0 0 3 8 (111046945961443) false = box5498_3_gram1_left := by decide +kernel

private def box5498_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram1_run0 0 0 3 8 (111046945961443) true).map Grid.toRows)
private def box5498_3_gram1_right : Option (Grid 12) := box5498_3_gram1_rightRows.map Grid.ofRows
private theorem box5498_3_gram1_right_eq : splitChild? row5498Orientation.signs box5498_3_gram1_run0 0 0 3 8 (111046945961443) true = box5498_3_gram1_right := by decide +kernel

private theorem box5498_3_gram2_run : box5498_3_gram1_left.bind (run row5498Orientation.signs 0 0x0) = box5498_3_gram1_left :=
  run_from_zero row5498Orientation.signs 0 box5498_3_gram1_left

private def box5498_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram1_left 0 0 2 8 (-158156286363845) false).map Grid.toRows)
private def box5498_3_gram2_left : Option (Grid 12) := box5498_3_gram2_leftRows.map Grid.ofRows
private theorem box5498_3_gram2_left_eq : splitChild? row5498Orientation.signs box5498_3_gram1_left 0 0 2 8 (-158156286363845) false = box5498_3_gram2_left := by decide +kernel

private def box5498_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram1_left 0 0 2 8 (-158156286363845) true).map Grid.toRows)
private def box5498_3_gram2_right : Option (Grid 12) := box5498_3_gram2_rightRows.map Grid.ofRows
private theorem box5498_3_gram2_right_eq : splitChild? row5498Orientation.signs box5498_3_gram1_left 0 0 2 8 (-158156286363845) true = box5498_3_gram2_right := by decide +kernel

private def box5498_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram2_left.bind (run row5498Orientation.signs 3 0xb28565828652))).map Grid.toRows)
private def box5498_3_gram3_run0 : Option (Grid 12) := box5498_3_gram3_run0Rows.map Grid.ofRows
private theorem box5498_3_gram3_run0_eq : (box5498_3_gram2_left.bind (run row5498Orientation.signs 3 0xb28565828652)) = box5498_3_gram3_run0 := by decide +kernel

private theorem box5498_3_gram3_run : box5498_3_gram2_left.bind (run row5498Orientation.signs 3 0xb28565828652) = box5498_3_gram3_run0 :=
  box5498_3_gram3_run0_eq

private def box5498_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram3_run0 0 0 3 8 (63937605559042) false).map Grid.toRows)
private def box5498_3_gram3_left : Option (Grid 12) := box5498_3_gram3_leftRows.map Grid.ofRows
private theorem box5498_3_gram3_left_eq : splitChild? row5498Orientation.signs box5498_3_gram3_run0 0 0 3 8 (63937605559042) false = box5498_3_gram3_left := by decide +kernel

private def box5498_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram3_run0 0 0 3 8 (63937605559042) true).map Grid.toRows)
private def box5498_3_gram3_right : Option (Grid 12) := box5498_3_gram3_rightRows.map Grid.ofRows
private theorem box5498_3_gram3_right_eq : splitChild? row5498Orientation.signs box5498_3_gram3_run0 0 0 3 8 (63937605559042) true = box5498_3_gram3_right := by decide +kernel

private def box5498_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram3_left.bind (run row5498Orientation.signs 1 0x5387))).map Grid.toRows)
private def box5498_3_gram4_run0 : Option (Grid 12) := box5498_3_gram4_run0Rows.map Grid.ofRows
private theorem box5498_3_gram4_run0_eq : (box5498_3_gram3_left.bind (run row5498Orientation.signs 1 0x5387)) = box5498_3_gram4_run0 := by decide +kernel

private theorem box5498_3_gram4_run : box5498_3_gram3_left.bind (run row5498Orientation.signs 1 0x5387) = box5498_3_gram4_run0 :=
  box5498_3_gram4_run0_eq

private def box5498_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram4_run0 0 0 2 3 (78904284241806) false).map Grid.toRows)
private def box5498_3_gram4_left : Option (Grid 12) := box5498_3_gram4_leftRows.map Grid.ofRows
private theorem box5498_3_gram4_left_eq : splitChild? row5498Orientation.signs box5498_3_gram4_run0 0 0 2 3 (78904284241806) false = box5498_3_gram4_left := by decide +kernel

private def box5498_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram4_run0 0 0 2 3 (78904284241806) true).map Grid.toRows)
private def box5498_3_gram4_right : Option (Grid 12) := box5498_3_gram4_rightRows.map Grid.ofRows
private theorem box5498_3_gram4_right_eq : splitChild? row5498Orientation.signs box5498_3_gram4_run0 0 0 2 3 (78904284241806) true = box5498_3_gram4_right := by decide +kernel

private def box5498_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram4_left.bind (run row5498Orientation.signs 3 0x532050626032))).map Grid.toRows)
private def box5498_3_gram5_run0 : Option (Grid 12) := box5498_3_gram5_run0Rows.map Grid.ofRows
private theorem box5498_3_gram5_run0_eq : (box5498_3_gram4_left.bind (run row5498Orientation.signs 3 0x532050626032)) = box5498_3_gram5_run0 := by decide +kernel

private theorem box5498_3_gram5_run : box5498_3_gram4_left.bind (run row5498Orientation.signs 3 0x532050626032) = box5498_3_gram5_run0 :=
  box5498_3_gram5_run0_eq

private def box5498_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram5_run0 0 0 2 8 (-181710956565045) false).map Grid.toRows)
private def box5498_3_gram5_left : Option (Grid 12) := box5498_3_gram5_leftRows.map Grid.ofRows
private theorem box5498_3_gram5_left_eq : splitChild? row5498Orientation.signs box5498_3_gram5_run0 0 0 2 8 (-181710956565045) false = box5498_3_gram5_left := by decide +kernel

private def box5498_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram5_run0 0 0 2 8 (-181710956565045) true).map Grid.toRows)
private def box5498_3_gram5_right : Option (Grid 12) := box5498_3_gram5_rightRows.map Grid.ofRows
private theorem box5498_3_gram5_right_eq : splitChild? row5498Orientation.signs box5498_3_gram5_run0 0 0 2 8 (-181710956565045) true = box5498_3_gram5_right := by decide +kernel

private def box5498_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram5_left.bind (run row5498Orientation.signs 8 0x53877583538283523285538253626582))).map Grid.toRows)
private def box5498_3_gram6_run0 : Option (Grid 12) := box5498_3_gram6_run0Rows.map Grid.ofRows
private theorem box5498_3_gram6_run0_eq : (box5498_3_gram5_left.bind (run row5498Orientation.signs 8 0x53877583538283523285538253626582)) = box5498_3_gram6_run0 := by decide +kernel

private theorem box5498_3_gram6_run : box5498_3_gram5_left.bind (run row5498Orientation.signs 8 0x53877583538283523285538253626582) = box5498_3_gram6_run0 :=
  box5498_3_gram6_run0_eq

def box5498_3_gram6 : Tree 12 := .close 8 0x53877583538283523285538253626582
private theorem box5498_3_gram6_checked : box5498_3_gram6.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box5498_3_gram6_run (by decide +kernel)

private def box5498_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram5_right.bind (run row5498Orientation.signs 8 0x71327231213072857583718353828132))).map Grid.toRows)
private def box5498_3_gram7_run0 : Option (Grid 12) := box5498_3_gram7_run0Rows.map Grid.ofRows
private theorem box5498_3_gram7_run0_eq : (box5498_3_gram5_right.bind (run row5498Orientation.signs 8 0x71327231213072857583718353828132)) = box5498_3_gram7_run0 := by decide +kernel

private theorem box5498_3_gram7_run : box5498_3_gram5_right.bind (run row5498Orientation.signs 8 0x71327231213072857583718353828132) = box5498_3_gram7_run0 :=
  box5498_3_gram7_run0_eq

def box5498_3_gram7 : Tree 12 := .close 8 0x71327231213072857583718353828132
private theorem box5498_3_gram7_checked : box5498_3_gram7.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram5_right = true :=
  Tree.checkToFrom_close_eq box5498_3_gram7_run (by decide +kernel)

def box5498_3_gram5 : Tree 12 := .split 3 0x532050626032 2 8 (-181710956565045) box5498_3_gram6 box5498_3_gram7
private theorem box5498_3_gram5_checked : box5498_3_gram5.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box5498_3_gram5_run box5498_3_gram5_left_eq box5498_3_gram5_right_eq box5498_3_gram6_checked box5498_3_gram7_checked

private def box5498_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram4_right.bind (run row5498Orientation.signs 8 0x2130532032105062603221303210213032102130))).map Grid.toRows)
private def box5498_3_gram8_run0 : Option (Grid 12) := box5498_3_gram8_run0Rows.map Grid.ofRows
private theorem box5498_3_gram8_run0_eq : (box5498_3_gram4_right.bind (run row5498Orientation.signs 8 0x2130532032105062603221303210213032102130)) = box5498_3_gram8_run0 := by decide +kernel

private def box5498_3_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram8_run0.bind (run row5498Orientation.signs 2 0x21305320))).map Grid.toRows)
private def box5498_3_gram8_run8 : Option (Grid 12) := box5498_3_gram8_run8Rows.map Grid.ofRows
private theorem box5498_3_gram8_run8_eq : (box5498_3_gram8_run0.bind (run row5498Orientation.signs 2 0x21305320)) = box5498_3_gram8_run8 := by decide +kernel

private theorem box5498_3_gram8_run : box5498_3_gram4_right.bind (run row5498Orientation.signs 10 0x2130532032105062603221303210213032102130) = box5498_3_gram8_run8 :=
  run_from_eq row5498Orientation.signs 8 2 0x2130532032105062603221303210213032102130 box5498_3_gram8_run0_eq (box5498_3_gram8_run8_eq)

private def box5498_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram8_run8 0 0 2 8 (-181710956565045) false).map Grid.toRows)
private def box5498_3_gram8_left : Option (Grid 12) := box5498_3_gram8_leftRows.map Grid.ofRows
private theorem box5498_3_gram8_left_eq : splitChild? row5498Orientation.signs box5498_3_gram8_run8 0 0 2 8 (-181710956565045) false = box5498_3_gram8_left := by decide +kernel

private def box5498_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram8_run8 0 0 2 8 (-181710956565045) true).map Grid.toRows)
private def box5498_3_gram8_right : Option (Grid 12) := box5498_3_gram8_rightRows.map Grid.ofRows
private theorem box5498_3_gram8_right_eq : splitChild? row5498Orientation.signs box5498_3_gram8_run8 0 0 2 8 (-181710956565045) true = box5498_3_gram8_right := by decide +kernel

private def box5498_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram8_left.bind (run row5498Orientation.signs 3 0x536265828652))).map Grid.toRows)
private def box5498_3_gram9_run0 : Option (Grid 12) := box5498_3_gram9_run0Rows.map Grid.ofRows
private theorem box5498_3_gram9_run0_eq : (box5498_3_gram8_left.bind (run row5498Orientation.signs 3 0x536265828652)) = box5498_3_gram9_run0 := by decide +kernel

private theorem box5498_3_gram9_run : box5498_3_gram8_left.bind (run row5498Orientation.signs 3 0x536265828652) = box5498_3_gram9_run0 :=
  box5498_3_gram9_run0_eq

private def box5498_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram9_run0 0 0 3 8 (40382935357842) false).map Grid.toRows)
private def box5498_3_gram9_left : Option (Grid 12) := box5498_3_gram9_leftRows.map Grid.ofRows
private theorem box5498_3_gram9_left_eq : splitChild? row5498Orientation.signs box5498_3_gram9_run0 0 0 3 8 (40382935357842) false = box5498_3_gram9_left := by decide +kernel

private def box5498_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram9_run0 0 0 3 8 (40382935357842) true).map Grid.toRows)
private def box5498_3_gram9_right : Option (Grid 12) := box5498_3_gram9_rightRows.map Grid.ofRows
private theorem box5498_3_gram9_right_eq : splitChild? row5498Orientation.signs box5498_3_gram9_run0 0 0 3 8 (40382935357842) true = box5498_3_gram9_right := by decide +kernel

private def box5498_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram9_left.bind (run row5498Orientation.signs 8 0x31727132723172857583718353828132))).map Grid.toRows)
private def box5498_3_gram10_run0 : Option (Grid 12) := box5498_3_gram10_run0Rows.map Grid.ofRows
private theorem box5498_3_gram10_run0_eq : (box5498_3_gram9_left.bind (run row5498Orientation.signs 8 0x31727132723172857583718353828132)) = box5498_3_gram10_run0 := by decide +kernel

private theorem box5498_3_gram10_run : box5498_3_gram9_left.bind (run row5498Orientation.signs 8 0x31727132723172857583718353828132) = box5498_3_gram10_run0 :=
  box5498_3_gram10_run0_eq

def box5498_3_gram10 : Tree 12 := .close 8 0x31727132723172857583718353828132
private theorem box5498_3_gram10_checked : box5498_3_gram10.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram9_left = true :=
  Tree.checkToFrom_close_eq box5498_3_gram10_run (by decide +kernel)

private def box5498_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram9_right.bind (run row5498Orientation.signs 4 0x8532538775835382))).map Grid.toRows)
private def box5498_3_gram11_run0 : Option (Grid 12) := box5498_3_gram11_run0Rows.map Grid.ofRows
private theorem box5498_3_gram11_run0_eq : (box5498_3_gram9_right.bind (run row5498Orientation.signs 4 0x8532538775835382)) = box5498_3_gram11_run0 := by decide +kernel

private theorem box5498_3_gram11_run : box5498_3_gram9_right.bind (run row5498Orientation.signs 4 0x8532538775835382) = box5498_3_gram11_run0 :=
  box5498_3_gram11_run0_eq

def box5498_3_gram11 : Tree 12 := .close 4 0x8532538775835382
private theorem box5498_3_gram11_checked : box5498_3_gram11.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram9_right = true :=
  Tree.checkToFrom_close_eq box5498_3_gram11_run (by decide +kernel)

def box5498_3_gram9 : Tree 12 := .split 3 0x536265828652 3 8 (40382935357842) box5498_3_gram10 box5498_3_gram11
private theorem box5498_3_gram9_checked : box5498_3_gram9.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram8_left = true :=
  Tree.checkToFrom_split_eq box5498_3_gram9_run box5498_3_gram9_left_eq box5498_3_gram9_right_eq box5498_3_gram10_checked box5498_3_gram11_checked

private def box5498_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram8_right.bind (run row5498Orientation.signs 1 0x8062))).map Grid.toRows)
private def box5498_3_gram12_run0 : Option (Grid 12) := box5498_3_gram12_run0Rows.map Grid.ofRows
private theorem box5498_3_gram12_run0_eq : (box5498_3_gram8_right.bind (run row5498Orientation.signs 1 0x8062)) = box5498_3_gram12_run0 := by decide +kernel

private theorem box5498_3_gram12_run : box5498_3_gram8_right.bind (run row5498Orientation.signs 1 0x8062) = box5498_3_gram12_run0 :=
  box5498_3_gram12_run0_eq

private def box5498_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram12_run0 0 0 3 8 (40382935357842) false).map Grid.toRows)
private def box5498_3_gram12_left : Option (Grid 12) := box5498_3_gram12_leftRows.map Grid.ofRows
private theorem box5498_3_gram12_left_eq : splitChild? row5498Orientation.signs box5498_3_gram12_run0 0 0 3 8 (40382935357842) false = box5498_3_gram12_left := by decide +kernel

private def box5498_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram12_run0 0 0 3 8 (40382935357842) true).map Grid.toRows)
private def box5498_3_gram12_right : Option (Grid 12) := box5498_3_gram12_rightRows.map Grid.ofRows
private theorem box5498_3_gram12_right_eq : splitChild? row5498Orientation.signs box5498_3_gram12_run0 0 0 3 8 (40382935357842) true = box5498_3_gram12_right := by decide +kernel

private def box5498_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram12_left.bind (run row5498Orientation.signs 2 0x83208073))).map Grid.toRows)
private def box5498_3_gram13_run0 : Option (Grid 12) := box5498_3_gram13_run0Rows.map Grid.ofRows
private theorem box5498_3_gram13_run0_eq : (box5498_3_gram12_left.bind (run row5498Orientation.signs 2 0x83208073)) = box5498_3_gram13_run0 := by decide +kernel

private theorem box5498_3_gram13_run : box5498_3_gram12_left.bind (run row5498Orientation.signs 2 0x83208073) = box5498_3_gram13_run0 :=
  box5498_3_gram13_run0_eq

def box5498_3_gram13 : Tree 12 := .close 2 0x83208073
private theorem box5498_3_gram13_checked : box5498_3_gram13.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram12_left = true :=
  Tree.checkToFrom_close_eq box5498_3_gram13_run (by decide +kernel)

private def box5498_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram12_right.bind (run row5498Orientation.signs 7 0x7132723172857583718353828132))).map Grid.toRows)
private def box5498_3_gram14_run0 : Option (Grid 12) := box5498_3_gram14_run0Rows.map Grid.ofRows
private theorem box5498_3_gram14_run0_eq : (box5498_3_gram12_right.bind (run row5498Orientation.signs 7 0x7132723172857583718353828132)) = box5498_3_gram14_run0 := by decide +kernel

private theorem box5498_3_gram14_run : box5498_3_gram12_right.bind (run row5498Orientation.signs 7 0x7132723172857583718353828132) = box5498_3_gram14_run0 :=
  box5498_3_gram14_run0_eq

def box5498_3_gram14 : Tree 12 := .close 7 0x7132723172857583718353828132
private theorem box5498_3_gram14_checked : box5498_3_gram14.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram12_right = true :=
  Tree.checkToFrom_close_eq box5498_3_gram14_run (by decide +kernel)

def box5498_3_gram12 : Tree 12 := .split 1 0x8062 3 8 (40382935357842) box5498_3_gram13 box5498_3_gram14
private theorem box5498_3_gram12_checked : box5498_3_gram12.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram8_right = true :=
  Tree.checkToFrom_split_eq box5498_3_gram12_run box5498_3_gram12_left_eq box5498_3_gram12_right_eq box5498_3_gram13_checked box5498_3_gram14_checked

def box5498_3_gram8 : Tree 12 := .split 10 0x2130532032105062603221303210213032102130 2 8 (-181710956565045) box5498_3_gram9 box5498_3_gram12
private theorem box5498_3_gram8_checked : box5498_3_gram8.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box5498_3_gram8_run box5498_3_gram8_left_eq box5498_3_gram8_right_eq box5498_3_gram9_checked box5498_3_gram12_checked

def box5498_3_gram4 : Tree 12 := .split 1 0x5387 2 3 (78904284241806) box5498_3_gram5 box5498_3_gram8
private theorem box5498_3_gram4_checked : box5498_3_gram4.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram3_left = true :=
  Tree.checkToFrom_split_eq box5498_3_gram4_run box5498_3_gram4_left_eq box5498_3_gram4_right_eq box5498_3_gram5_checked box5498_3_gram8_checked

private theorem box5498_3_gram15_run : box5498_3_gram3_right.bind (run row5498Orientation.signs 0 0x0) = box5498_3_gram3_right :=
  run_from_zero row5498Orientation.signs 0 box5498_3_gram3_right

private def box5498_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram3_right 0 0 2 3 (78904284241806) false).map Grid.toRows)
private def box5498_3_gram15_left : Option (Grid 12) := box5498_3_gram15_leftRows.map Grid.ofRows
private theorem box5498_3_gram15_left_eq : splitChild? row5498Orientation.signs box5498_3_gram3_right 0 0 2 3 (78904284241806) false = box5498_3_gram15_left := by decide +kernel

private def box5498_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram3_right 0 0 2 3 (78904284241806) true).map Grid.toRows)
private def box5498_3_gram15_right : Option (Grid 12) := box5498_3_gram15_rightRows.map Grid.ofRows
private theorem box5498_3_gram15_right_eq : splitChild? row5498Orientation.signs box5498_3_gram3_right 0 0 2 3 (78904284241806) true = box5498_3_gram15_right := by decide +kernel

private def box5498_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram15_left.bind (run row5498Orientation.signs 4 0x3261613021306032))).map Grid.toRows)
private def box5498_3_gram16_run0 : Option (Grid 12) := box5498_3_gram16_run0Rows.map Grid.ofRows
private theorem box5498_3_gram16_run0_eq : (box5498_3_gram15_left.bind (run row5498Orientation.signs 4 0x3261613021306032)) = box5498_3_gram16_run0 := by decide +kernel

private theorem box5498_3_gram16_run : box5498_3_gram15_left.bind (run row5498Orientation.signs 4 0x3261613021306032) = box5498_3_gram16_run0 :=
  box5498_3_gram16_run0_eq

private def box5498_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram16_run0 0 0 3 8 (87492275760242) false).map Grid.toRows)
private def box5498_3_gram16_left : Option (Grid 12) := box5498_3_gram16_leftRows.map Grid.ofRows
private theorem box5498_3_gram16_left_eq : splitChild? row5498Orientation.signs box5498_3_gram16_run0 0 0 3 8 (87492275760242) false = box5498_3_gram16_left := by decide +kernel

private def box5498_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram16_run0 0 0 3 8 (87492275760242) true).map Grid.toRows)
private def box5498_3_gram16_right : Option (Grid 12) := box5498_3_gram16_rightRows.map Grid.ofRows
private theorem box5498_3_gram16_right_eq : splitChild? row5498Orientation.signs box5498_3_gram16_run0 0 0 3 8 (87492275760242) true = box5498_3_gram16_right := by decide +kernel

private def box5498_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram16_left.bind (run row5498Orientation.signs 1 0x5387))).map Grid.toRows)
private def box5498_3_gram17_run0 : Option (Grid 12) := box5498_3_gram17_run0Rows.map Grid.ofRows
private theorem box5498_3_gram17_run0_eq : (box5498_3_gram16_left.bind (run row5498Orientation.signs 1 0x5387)) = box5498_3_gram17_run0 := by decide +kernel

private theorem box5498_3_gram17_run : box5498_3_gram16_left.bind (run row5498Orientation.signs 1 0x5387) = box5498_3_gram17_run0 :=
  box5498_3_gram17_run0_eq

private def box5498_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram17_run0 0 0 2 8 (-181710956565045) false).map Grid.toRows)
private def box5498_3_gram17_left : Option (Grid 12) := box5498_3_gram17_leftRows.map Grid.ofRows
private theorem box5498_3_gram17_left_eq : splitChild? row5498Orientation.signs box5498_3_gram17_run0 0 0 2 8 (-181710956565045) false = box5498_3_gram17_left := by decide +kernel

private def box5498_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram17_run0 0 0 2 8 (-181710956565045) true).map Grid.toRows)
private def box5498_3_gram17_right : Option (Grid 12) := box5498_3_gram17_rightRows.map Grid.ofRows
private theorem box5498_3_gram17_right_eq : splitChild? row5498Orientation.signs box5498_3_gram17_run0 0 0 2 8 (-181710956565045) true = box5498_3_gram17_right := by decide +kernel

private def box5498_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram17_left.bind (run row5498Orientation.signs 5 0x85325382536265828652))).map Grid.toRows)
private def box5498_3_gram18_run0 : Option (Grid 12) := box5498_3_gram18_run0Rows.map Grid.ofRows
private theorem box5498_3_gram18_run0_eq : (box5498_3_gram17_left.bind (run row5498Orientation.signs 5 0x85325382536265828652)) = box5498_3_gram18_run0 := by decide +kernel

private theorem box5498_3_gram18_run : box5498_3_gram17_left.bind (run row5498Orientation.signs 5 0x85325382536265828652) = box5498_3_gram18_run0 :=
  box5498_3_gram18_run0_eq

def box5498_3_gram18 : Tree 12 := .close 5 0x85325382536265828652
private theorem box5498_3_gram18_checked : box5498_3_gram18.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram17_left = true :=
  Tree.checkToFrom_close_eq box5498_3_gram18_run (by decide +kernel)

private def box5498_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram17_right.bind (run row5498Orientation.signs 4 0x8253538253626582))).map Grid.toRows)
private def box5498_3_gram19_run0 : Option (Grid 12) := box5498_3_gram19_run0Rows.map Grid.ofRows
private theorem box5498_3_gram19_run0_eq : (box5498_3_gram17_right.bind (run row5498Orientation.signs 4 0x8253538253626582)) = box5498_3_gram19_run0 := by decide +kernel

private theorem box5498_3_gram19_run : box5498_3_gram17_right.bind (run row5498Orientation.signs 4 0x8253538253626582) = box5498_3_gram19_run0 :=
  box5498_3_gram19_run0_eq

def box5498_3_gram19 : Tree 12 := .close 4 0x8253538253626582
private theorem box5498_3_gram19_checked : box5498_3_gram19.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram17_right = true :=
  Tree.checkToFrom_close_eq box5498_3_gram19_run (by decide +kernel)

def box5498_3_gram17 : Tree 12 := .split 1 0x5387 2 8 (-181710956565045) box5498_3_gram18 box5498_3_gram19
private theorem box5498_3_gram17_checked : box5498_3_gram17.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram16_left = true :=
  Tree.checkToFrom_split_eq box5498_3_gram17_run box5498_3_gram17_left_eq box5498_3_gram17_right_eq box5498_3_gram18_checked box5498_3_gram19_checked

private theorem box5498_3_gram20_run : box5498_3_gram16_right.bind (run row5498Orientation.signs 0 0x0) = box5498_3_gram16_right :=
  run_from_zero row5498Orientation.signs 0 box5498_3_gram16_right

private def box5498_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram16_right 0 0 2 8 (-181710956565045) false).map Grid.toRows)
private def box5498_3_gram20_left : Option (Grid 12) := box5498_3_gram20_leftRows.map Grid.ofRows
private theorem box5498_3_gram20_left_eq : splitChild? row5498Orientation.signs box5498_3_gram16_right 0 0 2 8 (-181710956565045) false = box5498_3_gram20_left := by decide +kernel

private def box5498_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram16_right 0 0 2 8 (-181710956565045) true).map Grid.toRows)
private def box5498_3_gram20_right : Option (Grid 12) := box5498_3_gram20_rightRows.map Grid.ofRows
private theorem box5498_3_gram20_right_eq : splitChild? row5498Orientation.signs box5498_3_gram16_right 0 0 2 8 (-181710956565045) true = box5498_3_gram20_right := by decide +kernel

private def box5498_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram20_left.bind (run row5498Orientation.signs 8 0x85325387328575b85387b58275b8b285b58253825362b285b582658286528632))).map Grid.toRows)
private def box5498_3_gram21_run0 : Option (Grid 12) := box5498_3_gram21_run0Rows.map Grid.ofRows
private theorem box5498_3_gram21_run0_eq : (box5498_3_gram20_left.bind (run row5498Orientation.signs 8 0x85325387328575b85387b58275b8b285b58253825362b285b582658286528632)) = box5498_3_gram21_run0 := by decide +kernel

private def box5498_3_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram21_run0.bind (run row5498Orientation.signs 8 0x85325387328575b85387b58275b8b285))).map Grid.toRows)
private def box5498_3_gram21_run8 : Option (Grid 12) := box5498_3_gram21_run8Rows.map Grid.ofRows
private theorem box5498_3_gram21_run8_eq : (box5498_3_gram21_run0.bind (run row5498Orientation.signs 8 0x85325387328575b85387b58275b8b285)) = box5498_3_gram21_run8 := by decide +kernel

private theorem box5498_3_gram21_run : box5498_3_gram20_left.bind (run row5498Orientation.signs 16 0x85325387328575b85387b58275b8b285b58253825362b285b582658286528632) = box5498_3_gram21_run8 :=
  run_from_eq row5498Orientation.signs 8 8 0x85325387328575b85387b58275b8b285b58253825362b285b582658286528632 box5498_3_gram21_run0_eq (box5498_3_gram21_run8_eq)

def box5498_3_gram21 : Tree 12 := .close 16 0x85325387328575b85387b58275b8b285b58253825362b285b582658286528632
private theorem box5498_3_gram21_checked : box5498_3_gram21.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram20_left = true :=
  Tree.checkToFrom_close_eq box5498_3_gram21_run (by decide +kernel)

private def box5498_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram20_right.bind (run row5498Orientation.signs 8 0x853253875382536275b8b58265828632))).map Grid.toRows)
private def box5498_3_gram22_run0 : Option (Grid 12) := box5498_3_gram22_run0Rows.map Grid.ofRows
private theorem box5498_3_gram22_run0_eq : (box5498_3_gram20_right.bind (run row5498Orientation.signs 8 0x853253875382536275b8b58265828632)) = box5498_3_gram22_run0 := by decide +kernel

private theorem box5498_3_gram22_run : box5498_3_gram20_right.bind (run row5498Orientation.signs 8 0x853253875382536275b8b58265828632) = box5498_3_gram22_run0 :=
  box5498_3_gram22_run0_eq

def box5498_3_gram22 : Tree 12 := .close 8 0x853253875382536275b8b58265828632
private theorem box5498_3_gram22_checked : box5498_3_gram22.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram20_right = true :=
  Tree.checkToFrom_close_eq box5498_3_gram22_run (by decide +kernel)

def box5498_3_gram20 : Tree 12 := .split 0 0x0 2 8 (-181710956565045) box5498_3_gram21 box5498_3_gram22
private theorem box5498_3_gram20_checked : box5498_3_gram20.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram16_right = true :=
  Tree.checkToFrom_split_eq box5498_3_gram20_run box5498_3_gram20_left_eq box5498_3_gram20_right_eq box5498_3_gram21_checked box5498_3_gram22_checked

def box5498_3_gram16 : Tree 12 := .split 4 0x3261613021306032 3 8 (87492275760242) box5498_3_gram17 box5498_3_gram20
private theorem box5498_3_gram16_checked : box5498_3_gram16.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram15_left = true :=
  Tree.checkToFrom_split_eq box5498_3_gram16_run box5498_3_gram16_left_eq box5498_3_gram16_right_eq box5498_3_gram17_checked box5498_3_gram20_checked

private def box5498_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram15_right.bind (run row5498Orientation.signs 8 0x603232102130321021303210213032102130))).map Grid.toRows)
private def box5498_3_gram23_run0 : Option (Grid 12) := box5498_3_gram23_run0Rows.map Grid.ofRows
private theorem box5498_3_gram23_run0_eq : (box5498_3_gram15_right.bind (run row5498Orientation.signs 8 0x603232102130321021303210213032102130)) = box5498_3_gram23_run0 := by decide +kernel

private def box5498_3_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram23_run0.bind (run row5498Orientation.signs 1 0x6032))).map Grid.toRows)
private def box5498_3_gram23_run8 : Option (Grid 12) := box5498_3_gram23_run8Rows.map Grid.ofRows
private theorem box5498_3_gram23_run8_eq : (box5498_3_gram23_run0.bind (run row5498Orientation.signs 1 0x6032)) = box5498_3_gram23_run8 := by decide +kernel

private theorem box5498_3_gram23_run : box5498_3_gram15_right.bind (run row5498Orientation.signs 9 0x603232102130321021303210213032102130) = box5498_3_gram23_run8 :=
  run_from_eq row5498Orientation.signs 8 1 0x603232102130321021303210213032102130 box5498_3_gram23_run0_eq (box5498_3_gram23_run8_eq)

private def box5498_3_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram23_run8 0 0 3 8 (87492275760242) false).map Grid.toRows)
private def box5498_3_gram23_left : Option (Grid 12) := box5498_3_gram23_leftRows.map Grid.ofRows
private theorem box5498_3_gram23_left_eq : splitChild? row5498Orientation.signs box5498_3_gram23_run8 0 0 3 8 (87492275760242) false = box5498_3_gram23_left := by decide +kernel

private def box5498_3_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram23_run8 0 0 3 8 (87492275760242) true).map Grid.toRows)
private def box5498_3_gram23_right : Option (Grid 12) := box5498_3_gram23_rightRows.map Grid.ofRows
private theorem box5498_3_gram23_right_eq : splitChild? row5498Orientation.signs box5498_3_gram23_run8 0 0 3 8 (87492275760242) true = box5498_3_gram23_right := by decide +kernel

private theorem box5498_3_gram24_run : box5498_3_gram23_left.bind (run row5498Orientation.signs 0 0x0) = box5498_3_gram23_left :=
  run_from_zero row5498Orientation.signs 0 box5498_3_gram23_left

private def box5498_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram23_left 0 0 2 8 (-181710956565045) false).map Grid.toRows)
private def box5498_3_gram24_left : Option (Grid 12) := box5498_3_gram24_leftRows.map Grid.ofRows
private theorem box5498_3_gram24_left_eq : splitChild? row5498Orientation.signs box5498_3_gram23_left 0 0 2 8 (-181710956565045) false = box5498_3_gram24_left := by decide +kernel

private def box5498_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram23_left 0 0 2 8 (-181710956565045) true).map Grid.toRows)
private def box5498_3_gram24_right : Option (Grid 12) := box5498_3_gram24_rightRows.map Grid.ofRows
private theorem box5498_3_gram24_right_eq : splitChild? row5498Orientation.signs box5498_3_gram23_left 0 0 2 8 (-181710956565045) true = box5498_3_gram24_right := by decide +kernel

private def box5498_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram24_left.bind (run row5498Orientation.signs 8 0x5432432142b85387b28542537543b582b470538774834283b0624381403175b8b285b5825382536281324381b285b5826582816286528632))).map Grid.toRows)
private def box5498_3_gram25_run0 : Option (Grid 12) := box5498_3_gram25_run0Rows.map Grid.ofRows
private theorem box5498_3_gram25_run0_eq : (box5498_3_gram24_left.bind (run row5498Orientation.signs 8 0x5432432142b85387b28542537543b582b470538774834283b0624381403175b8b285b5825382536281324381b285b5826582816286528632)) = box5498_3_gram25_run0 := by decide +kernel

private def box5498_3_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram25_run0.bind (run row5498Orientation.signs 8 0x5432432142b85387b28542537543b582b470538774834283b0624381403175b8b285b58253825362))).map Grid.toRows)
private def box5498_3_gram25_run8 : Option (Grid 12) := box5498_3_gram25_run8Rows.map Grid.ofRows
private theorem box5498_3_gram25_run8_eq : (box5498_3_gram25_run0.bind (run row5498Orientation.signs 8 0x5432432142b85387b28542537543b582b470538774834283b0624381403175b8b285b58253825362)) = box5498_3_gram25_run8 := by decide +kernel

private def box5498_3_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram25_run8.bind (run row5498Orientation.signs 8 0x5432432142b85387b28542537543b582b470538774834283))).map Grid.toRows)
private def box5498_3_gram25_run16 : Option (Grid 12) := box5498_3_gram25_run16Rows.map Grid.ofRows
private theorem box5498_3_gram25_run16_eq : (box5498_3_gram25_run8.bind (run row5498Orientation.signs 8 0x5432432142b85387b28542537543b582b470538774834283)) = box5498_3_gram25_run16 := by decide +kernel

private def box5498_3_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram25_run16.bind (run row5498Orientation.signs 4 0x5432432142b85387))).map Grid.toRows)
private def box5498_3_gram25_run24 : Option (Grid 12) := box5498_3_gram25_run24Rows.map Grid.ofRows
private theorem box5498_3_gram25_run24_eq : (box5498_3_gram25_run16.bind (run row5498Orientation.signs 4 0x5432432142b85387)) = box5498_3_gram25_run24 := by decide +kernel

private theorem box5498_3_gram25_run : box5498_3_gram24_left.bind (run row5498Orientation.signs 28 0x5432432142b85387b28542537543b582b470538774834283b0624381403175b8b285b5825382536281324381b285b5826582816286528632) = box5498_3_gram25_run24 :=
  run_from_eq row5498Orientation.signs 8 20 0x5432432142b85387b28542537543b582b470538774834283b0624381403175b8b285b5825382536281324381b285b5826582816286528632 box5498_3_gram25_run0_eq (run_from_eq row5498Orientation.signs 8 12 0x5432432142b85387b28542537543b582b470538774834283b0624381403175b8b285b58253825362 box5498_3_gram25_run8_eq (run_from_eq row5498Orientation.signs 8 4 0x5432432142b85387b28542537543b582b470538774834283 box5498_3_gram25_run16_eq (box5498_3_gram25_run24_eq)))

def box5498_3_gram25 : Tree 12 := .close 28 0x5432432142b85387b28542537543b582b470538774834283b0624381403175b8b285b5825382536281324381b285b5826582816286528632
private theorem box5498_3_gram25_checked : box5498_3_gram25.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram24_left = true :=
  Tree.checkToFrom_close_eq box5498_3_gram25_run (by decide +kernel)

private def box5498_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram24_right.bind (run row5498Orientation.signs 7 0x853253875382536275b8b5826582))).map Grid.toRows)
private def box5498_3_gram26_run0 : Option (Grid 12) := box5498_3_gram26_run0Rows.map Grid.ofRows
private theorem box5498_3_gram26_run0_eq : (box5498_3_gram24_right.bind (run row5498Orientation.signs 7 0x853253875382536275b8b5826582)) = box5498_3_gram26_run0 := by decide +kernel

private theorem box5498_3_gram26_run : box5498_3_gram24_right.bind (run row5498Orientation.signs 7 0x853253875382536275b8b5826582) = box5498_3_gram26_run0 :=
  box5498_3_gram26_run0_eq

def box5498_3_gram26 : Tree 12 := .close 7 0x853253875382536275b8b5826582
private theorem box5498_3_gram26_checked : box5498_3_gram26.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram24_right = true :=
  Tree.checkToFrom_close_eq box5498_3_gram26_run (by decide +kernel)

def box5498_3_gram24 : Tree 12 := .split 0 0x0 2 8 (-181710956565045) box5498_3_gram25 box5498_3_gram26
private theorem box5498_3_gram24_checked : box5498_3_gram24.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram23_left = true :=
  Tree.checkToFrom_split_eq box5498_3_gram24_run box5498_3_gram24_left_eq box5498_3_gram24_right_eq box5498_3_gram25_checked box5498_3_gram26_checked

private theorem box5498_3_gram27_run : box5498_3_gram23_right.bind (run row5498Orientation.signs 0 0x0) = box5498_3_gram23_right :=
  run_from_zero row5498Orientation.signs 0 box5498_3_gram23_right

private def box5498_3_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram23_right 0 0 2 8 (-181710956565045) false).map Grid.toRows)
private def box5498_3_gram27_left : Option (Grid 12) := box5498_3_gram27_leftRows.map Grid.ofRows
private theorem box5498_3_gram27_left_eq : splitChild? row5498Orientation.signs box5498_3_gram23_right 0 0 2 8 (-181710956565045) false = box5498_3_gram27_left := by decide +kernel

private def box5498_3_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram23_right 0 0 2 8 (-181710956565045) true).map Grid.toRows)
private def box5498_3_gram27_right : Option (Grid 12) := box5498_3_gram27_rightRows.map Grid.ofRows
private theorem box5498_3_gram27_right_eq : splitChild? row5498Orientation.signs box5498_3_gram23_right 0 0 2 8 (-181710956565045) true = box5498_3_gram27_right := by decide +kernel

private def box5498_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram27_left.bind (run row5498Orientation.signs 8 0x54325461645143216420512064b842b85063425353626532b4705387403175b07483b5825362b062506243814285b2836582816286528632))).map Grid.toRows)
private def box5498_3_gram28_run0 : Option (Grid 12) := box5498_3_gram28_run0Rows.map Grid.ofRows
private theorem box5498_3_gram28_run0_eq : (box5498_3_gram27_left.bind (run row5498Orientation.signs 8 0x54325461645143216420512064b842b85063425353626532b4705387403175b07483b5825362b062506243814285b2836582816286528632)) = box5498_3_gram28_run0 := by decide +kernel

private def box5498_3_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram28_run0.bind (run row5498Orientation.signs 8 0x54325461645143216420512064b842b85063425353626532b4705387403175b07483b5825362b062))).map Grid.toRows)
private def box5498_3_gram28_run8 : Option (Grid 12) := box5498_3_gram28_run8Rows.map Grid.ofRows
private theorem box5498_3_gram28_run8_eq : (box5498_3_gram28_run0.bind (run row5498Orientation.signs 8 0x54325461645143216420512064b842b85063425353626532b4705387403175b07483b5825362b062)) = box5498_3_gram28_run8 := by decide +kernel

private def box5498_3_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram28_run8.bind (run row5498Orientation.signs 8 0x54325461645143216420512064b842b85063425353626532))).map Grid.toRows)
private def box5498_3_gram28_run16 : Option (Grid 12) := box5498_3_gram28_run16Rows.map Grid.ofRows
private theorem box5498_3_gram28_run16_eq : (box5498_3_gram28_run8.bind (run row5498Orientation.signs 8 0x54325461645143216420512064b842b85063425353626532)) = box5498_3_gram28_run16 := by decide +kernel

private def box5498_3_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram28_run16.bind (run row5498Orientation.signs 4 0x5432546164514321))).map Grid.toRows)
private def box5498_3_gram28_run24 : Option (Grid 12) := box5498_3_gram28_run24Rows.map Grid.ofRows
private theorem box5498_3_gram28_run24_eq : (box5498_3_gram28_run16.bind (run row5498Orientation.signs 4 0x5432546164514321)) = box5498_3_gram28_run24 := by decide +kernel

private theorem box5498_3_gram28_run : box5498_3_gram27_left.bind (run row5498Orientation.signs 28 0x54325461645143216420512064b842b85063425353626532b4705387403175b07483b5825362b062506243814285b2836582816286528632) = box5498_3_gram28_run24 :=
  run_from_eq row5498Orientation.signs 8 20 0x54325461645143216420512064b842b85063425353626532b4705387403175b07483b5825362b062506243814285b2836582816286528632 box5498_3_gram28_run0_eq (run_from_eq row5498Orientation.signs 8 12 0x54325461645143216420512064b842b85063425353626532b4705387403175b07483b5825362b062 box5498_3_gram28_run8_eq (run_from_eq row5498Orientation.signs 8 4 0x54325461645143216420512064b842b85063425353626532 box5498_3_gram28_run16_eq (box5498_3_gram28_run24_eq)))

def box5498_3_gram28 : Tree 12 := .close 28 0x54325461645143216420512064b842b85063425353626532b4705387403175b07483b5825362b062506243814285b2836582816286528632
private theorem box5498_3_gram28_checked : box5498_3_gram28.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram27_left = true :=
  Tree.checkToFrom_close_eq box5498_3_gram28_run (by decide +kernel)

private def box5498_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram27_right.bind (run row5498Orientation.signs 8 0xb1848143b16243524321b470532042b8b4875387b2857584b5747483428343814031b0628132438181628632))).map Grid.toRows)
private def box5498_3_gram29_run0 : Option (Grid 12) := box5498_3_gram29_run0Rows.map Grid.ofRows
private theorem box5498_3_gram29_run0_eq : (box5498_3_gram27_right.bind (run row5498Orientation.signs 8 0xb1848143b16243524321b470532042b8b4875387b2857584b5747483428343814031b0628132438181628632)) = box5498_3_gram29_run0 := by decide +kernel

private def box5498_3_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram29_run0.bind (run row5498Orientation.signs 8 0xb1848143b16243524321b470532042b8b4875387b2857584b5747483))).map Grid.toRows)
private def box5498_3_gram29_run8 : Option (Grid 12) := box5498_3_gram29_run8Rows.map Grid.ofRows
private theorem box5498_3_gram29_run8_eq : (box5498_3_gram29_run0.bind (run row5498Orientation.signs 8 0xb1848143b16243524321b470532042b8b4875387b2857584b5747483)) = box5498_3_gram29_run8 := by decide +kernel

private def box5498_3_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram29_run8.bind (run row5498Orientation.signs 6 0xb1848143b16243524321b470))).map Grid.toRows)
private def box5498_3_gram29_run16 : Option (Grid 12) := box5498_3_gram29_run16Rows.map Grid.ofRows
private theorem box5498_3_gram29_run16_eq : (box5498_3_gram29_run8.bind (run row5498Orientation.signs 6 0xb1848143b16243524321b470)) = box5498_3_gram29_run16 := by decide +kernel

private theorem box5498_3_gram29_run : box5498_3_gram27_right.bind (run row5498Orientation.signs 22 0xb1848143b16243524321b470532042b8b4875387b2857584b5747483428343814031b0628132438181628632) = box5498_3_gram29_run16 :=
  run_from_eq row5498Orientation.signs 8 14 0xb1848143b16243524321b470532042b8b4875387b2857584b5747483428343814031b0628132438181628632 box5498_3_gram29_run0_eq (run_from_eq row5498Orientation.signs 8 6 0xb1848143b16243524321b470532042b8b4875387b2857584b5747483 box5498_3_gram29_run8_eq (box5498_3_gram29_run16_eq))

def box5498_3_gram29 : Tree 12 := .close 22 0xb1848143b16243524321b470532042b8b4875387b2857584b5747483428343814031b0628132438181628632
private theorem box5498_3_gram29_checked : box5498_3_gram29.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram27_right = true :=
  Tree.checkToFrom_close_eq box5498_3_gram29_run (by decide +kernel)

def box5498_3_gram27 : Tree 12 := .split 0 0x0 2 8 (-181710956565045) box5498_3_gram28 box5498_3_gram29
private theorem box5498_3_gram27_checked : box5498_3_gram27.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram23_right = true :=
  Tree.checkToFrom_split_eq box5498_3_gram27_run box5498_3_gram27_left_eq box5498_3_gram27_right_eq box5498_3_gram28_checked box5498_3_gram29_checked

def box5498_3_gram23 : Tree 12 := .split 9 0x603232102130321021303210213032102130 3 8 (87492275760242) box5498_3_gram24 box5498_3_gram27
private theorem box5498_3_gram23_checked : box5498_3_gram23.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram15_right = true :=
  Tree.checkToFrom_split_eq box5498_3_gram23_run box5498_3_gram23_left_eq box5498_3_gram23_right_eq box5498_3_gram24_checked box5498_3_gram27_checked

def box5498_3_gram15 : Tree 12 := .split 0 0x0 2 3 (78904284241806) box5498_3_gram16 box5498_3_gram23
private theorem box5498_3_gram15_checked : box5498_3_gram15.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box5498_3_gram15_run box5498_3_gram15_left_eq box5498_3_gram15_right_eq box5498_3_gram16_checked box5498_3_gram23_checked

def box5498_3_gram3 : Tree 12 := .split 3 0xb28565828652 3 8 (63937605559042) box5498_3_gram4 box5498_3_gram15
private theorem box5498_3_gram3_checked : box5498_3_gram3.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box5498_3_gram3_run box5498_3_gram3_left_eq box5498_3_gram3_right_eq box5498_3_gram4_checked box5498_3_gram15_checked

private def box5498_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram2_right.bind (run row5498Orientation.signs 1 0x6582))).map Grid.toRows)
private def box5498_3_gram30_run0 : Option (Grid 12) := box5498_3_gram30_run0Rows.map Grid.ofRows
private theorem box5498_3_gram30_run0_eq : (box5498_3_gram2_right.bind (run row5498Orientation.signs 1 0x6582)) = box5498_3_gram30_run0 := by decide +kernel

private theorem box5498_3_gram30_run : box5498_3_gram2_right.bind (run row5498Orientation.signs 1 0x6582) = box5498_3_gram30_run0 :=
  box5498_3_gram30_run0_eq

private def box5498_3_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram30_run0 0 0 3 8 (63937605559042) false).map Grid.toRows)
private def box5498_3_gram30_left : Option (Grid 12) := box5498_3_gram30_leftRows.map Grid.ofRows
private theorem box5498_3_gram30_left_eq : splitChild? row5498Orientation.signs box5498_3_gram30_run0 0 0 3 8 (63937605559042) false = box5498_3_gram30_left := by decide +kernel

private def box5498_3_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram30_run0 0 0 3 8 (63937605559042) true).map Grid.toRows)
private def box5498_3_gram30_right : Option (Grid 12) := box5498_3_gram30_rightRows.map Grid.ofRows
private theorem box5498_3_gram30_right_eq : splitChild? row5498Orientation.signs box5498_3_gram30_run0 0 0 3 8 (63937605559042) true = box5498_3_gram30_right := by decide +kernel

private def box5498_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram30_left.bind (run row5498Orientation.signs 1 0x8073))).map Grid.toRows)
private def box5498_3_gram31_run0 : Option (Grid 12) := box5498_3_gram31_run0Rows.map Grid.ofRows
private theorem box5498_3_gram31_run0_eq : (box5498_3_gram30_left.bind (run row5498Orientation.signs 1 0x8073)) = box5498_3_gram31_run0 := by decide +kernel

private theorem box5498_3_gram31_run : box5498_3_gram30_left.bind (run row5498Orientation.signs 1 0x8073) = box5498_3_gram31_run0 :=
  box5498_3_gram31_run0_eq

private def box5498_3_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram31_run0 0 0 2 3 (78904284241806) false).map Grid.toRows)
private def box5498_3_gram31_left : Option (Grid 12) := box5498_3_gram31_leftRows.map Grid.ofRows
private theorem box5498_3_gram31_left_eq : splitChild? row5498Orientation.signs box5498_3_gram31_run0 0 0 2 3 (78904284241806) false = box5498_3_gram31_left := by decide +kernel

private def box5498_3_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram31_run0 0 0 2 3 (78904284241806) true).map Grid.toRows)
private def box5498_3_gram31_right : Option (Grid 12) := box5498_3_gram31_rightRows.map Grid.ofRows
private theorem box5498_3_gram31_right_eq : splitChild? row5498Orientation.signs box5498_3_gram31_run0 0 0 2 3 (78904284241806) true = box5498_3_gram31_right := by decide +kernel

private def box5498_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram31_left.bind (run row5498Orientation.signs 7 0x7231532071832163506281326032))).map Grid.toRows)
private def box5498_3_gram32_run0 : Option (Grid 12) := box5498_3_gram32_run0Rows.map Grid.ofRows
private theorem box5498_3_gram32_run0_eq : (box5498_3_gram31_left.bind (run row5498Orientation.signs 7 0x7231532071832163506281326032)) = box5498_3_gram32_run0 := by decide +kernel

private theorem box5498_3_gram32_run : box5498_3_gram31_left.bind (run row5498Orientation.signs 7 0x7231532071832163506281326032) = box5498_3_gram32_run0 :=
  box5498_3_gram32_run0_eq

private def box5498_3_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram32_run0 0 0 2 8 (-134601616162645) false).map Grid.toRows)
private def box5498_3_gram32_left : Option (Grid 12) := box5498_3_gram32_leftRows.map Grid.ofRows
private theorem box5498_3_gram32_left_eq : splitChild? row5498Orientation.signs box5498_3_gram32_run0 0 0 2 8 (-134601616162645) false = box5498_3_gram32_left := by decide +kernel

private def box5498_3_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram32_run0 0 0 2 8 (-134601616162645) true).map Grid.toRows)
private def box5498_3_gram32_right : Option (Grid 12) := box5498_3_gram32_rightRows.map Grid.ofRows
private theorem box5498_3_gram32_right_eq : splitChild? row5498Orientation.signs box5498_3_gram32_run0 0 0 2 8 (-134601616162645) true = box5498_3_gram32_right := by decide +kernel

private def box5498_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram32_left.bind (run row5498Orientation.signs 3 0x728575835382))).map Grid.toRows)
private def box5498_3_gram33_run0 : Option (Grid 12) := box5498_3_gram33_run0Rows.map Grid.ofRows
private theorem box5498_3_gram33_run0_eq : (box5498_3_gram32_left.bind (run row5498Orientation.signs 3 0x728575835382)) = box5498_3_gram33_run0 := by decide +kernel

private theorem box5498_3_gram33_run : box5498_3_gram32_left.bind (run row5498Orientation.signs 3 0x728575835382) = box5498_3_gram33_run0 :=
  box5498_3_gram33_run0_eq

def box5498_3_gram33 : Tree 12 := .close 3 0x728575835382
private theorem box5498_3_gram33_checked : box5498_3_gram33.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram32_left = true :=
  Tree.checkToFrom_close_eq box5498_3_gram33_run (by decide +kernel)

private def box5498_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram32_right.bind (run row5498Orientation.signs 3 0x728575835382))).map Grid.toRows)
private def box5498_3_gram34_run0 : Option (Grid 12) := box5498_3_gram34_run0Rows.map Grid.ofRows
private theorem box5498_3_gram34_run0_eq : (box5498_3_gram32_right.bind (run row5498Orientation.signs 3 0x728575835382)) = box5498_3_gram34_run0 := by decide +kernel

private theorem box5498_3_gram34_run : box5498_3_gram32_right.bind (run row5498Orientation.signs 3 0x728575835382) = box5498_3_gram34_run0 :=
  box5498_3_gram34_run0_eq

def box5498_3_gram34 : Tree 12 := .close 3 0x728575835382
private theorem box5498_3_gram34_checked : box5498_3_gram34.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram32_right = true :=
  Tree.checkToFrom_close_eq box5498_3_gram34_run (by decide +kernel)

def box5498_3_gram32 : Tree 12 := .split 7 0x7231532071832163506281326032 2 8 (-134601616162645) box5498_3_gram33 box5498_3_gram34
private theorem box5498_3_gram32_checked : box5498_3_gram32.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram31_left = true :=
  Tree.checkToFrom_split_eq box5498_3_gram32_run box5498_3_gram32_left_eq box5498_3_gram32_right_eq box5498_3_gram33_checked box5498_3_gram34_checked

private def box5498_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram31_right.bind (run row5498Orientation.signs 8 0x807380323280837083208032321080622130))).map Grid.toRows)
private def box5498_3_gram35_run0 : Option (Grid 12) := box5498_3_gram35_run0Rows.map Grid.ofRows
private theorem box5498_3_gram35_run0_eq : (box5498_3_gram31_right.bind (run row5498Orientation.signs 8 0x807380323280837083208032321080622130)) = box5498_3_gram35_run0 := by decide +kernel

private def box5498_3_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram35_run0.bind (run row5498Orientation.signs 1 0x8073))).map Grid.toRows)
private def box5498_3_gram35_run8 : Option (Grid 12) := box5498_3_gram35_run8Rows.map Grid.ofRows
private theorem box5498_3_gram35_run8_eq : (box5498_3_gram35_run0.bind (run row5498Orientation.signs 1 0x8073)) = box5498_3_gram35_run8 := by decide +kernel

private theorem box5498_3_gram35_run : box5498_3_gram31_right.bind (run row5498Orientation.signs 9 0x807380323280837083208032321080622130) = box5498_3_gram35_run8 :=
  run_from_eq row5498Orientation.signs 8 1 0x807380323280837083208032321080622130 box5498_3_gram35_run0_eq (box5498_3_gram35_run8_eq)

def box5498_3_gram35 : Tree 12 := .close 9 0x807380323280837083208032321080622130
private theorem box5498_3_gram35_checked : box5498_3_gram35.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram31_right = true :=
  Tree.checkToFrom_close_eq box5498_3_gram35_run (by decide +kernel)

def box5498_3_gram31 : Tree 12 := .split 1 0x8073 2 3 (78904284241806) box5498_3_gram32 box5498_3_gram35
private theorem box5498_3_gram31_checked : box5498_3_gram31.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram30_left = true :=
  Tree.checkToFrom_split_eq box5498_3_gram31_run box5498_3_gram31_left_eq box5498_3_gram31_right_eq box5498_3_gram32_checked box5498_3_gram35_checked

private theorem box5498_3_gram36_run : box5498_3_gram30_right.bind (run row5498Orientation.signs 0 0x0) = box5498_3_gram30_right :=
  run_from_zero row5498Orientation.signs 0 box5498_3_gram30_right

private def box5498_3_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram30_right 0 0 2 3 (78904284241806) false).map Grid.toRows)
private def box5498_3_gram36_left : Option (Grid 12) := box5498_3_gram36_leftRows.map Grid.ofRows
private theorem box5498_3_gram36_left_eq : splitChild? row5498Orientation.signs box5498_3_gram30_right 0 0 2 3 (78904284241806) false = box5498_3_gram36_left := by decide +kernel

private def box5498_3_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram30_right 0 0 2 3 (78904284241806) true).map Grid.toRows)
private def box5498_3_gram36_right : Option (Grid 12) := box5498_3_gram36_rightRows.map Grid.ofRows
private theorem box5498_3_gram36_right_eq : splitChild? row5498Orientation.signs box5498_3_gram30_right 0 0 2 3 (78904284241806) true = box5498_3_gram36_right := by decide +kernel

private def box5498_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram36_left.bind (run row5498Orientation.signs 8 0x837283527231213053873287728572317540748371835362506281326032438132614031813243812163658286328132))).map Grid.toRows)
private def box5498_3_gram37_run0 : Option (Grid 12) := box5498_3_gram37_run0Rows.map Grid.ofRows
private theorem box5498_3_gram37_run0_eq : (box5498_3_gram36_left.bind (run row5498Orientation.signs 8 0x837283527231213053873287728572317540748371835362506281326032438132614031813243812163658286328132)) = box5498_3_gram37_run0 := by decide +kernel

private def box5498_3_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram37_run0.bind (run row5498Orientation.signs 8 0x8372835272312130538732877285723175407483718353625062813260324381))).map Grid.toRows)
private def box5498_3_gram37_run8 : Option (Grid 12) := box5498_3_gram37_run8Rows.map Grid.ofRows
private theorem box5498_3_gram37_run8_eq : (box5498_3_gram37_run0.bind (run row5498Orientation.signs 8 0x8372835272312130538732877285723175407483718353625062813260324381)) = box5498_3_gram37_run8 := by decide +kernel

private def box5498_3_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram37_run8.bind (run row5498Orientation.signs 8 0x83728352723121305387328772857231))).map Grid.toRows)
private def box5498_3_gram37_run16 : Option (Grid 12) := box5498_3_gram37_run16Rows.map Grid.ofRows
private theorem box5498_3_gram37_run16_eq : (box5498_3_gram37_run8.bind (run row5498Orientation.signs 8 0x83728352723121305387328772857231)) = box5498_3_gram37_run16 := by decide +kernel

private theorem box5498_3_gram37_run : box5498_3_gram36_left.bind (run row5498Orientation.signs 24 0x837283527231213053873287728572317540748371835362506281326032438132614031813243812163658286328132) = box5498_3_gram37_run16 :=
  run_from_eq row5498Orientation.signs 8 16 0x837283527231213053873287728572317540748371835362506281326032438132614031813243812163658286328132 box5498_3_gram37_run0_eq (run_from_eq row5498Orientation.signs 8 8 0x8372835272312130538732877285723175407483718353625062813260324381 box5498_3_gram37_run8_eq (box5498_3_gram37_run16_eq))

def box5498_3_gram37 : Tree 12 := .close 24 0x837283527231213053873287728572317540748371835362506281326032438132614031813243812163658286328132
private theorem box5498_3_gram37_checked : box5498_3_gram37.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram36_left = true :=
  Tree.checkToFrom_close_eq box5498_3_gram37_run (by decide +kernel)

private def box5498_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram36_right.bind (run row5498Orientation.signs 8 0x8372835253427231432142704230321042b853877285b47075405320421074837183b063506240312130813260324381321065828632813221303210816272312130))).map Grid.toRows)
private def box5498_3_gram38_run0 : Option (Grid 12) := box5498_3_gram38_run0Rows.map Grid.ofRows
private theorem box5498_3_gram38_run0_eq : (box5498_3_gram36_right.bind (run row5498Orientation.signs 8 0x8372835253427231432142704230321042b853877285b47075405320421074837183b063506240312130813260324381321065828632813221303210816272312130)) = box5498_3_gram38_run0 := by decide +kernel

private def box5498_3_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram38_run0.bind (run row5498Orientation.signs 8 0x8372835253427231432142704230321042b853877285b47075405320421074837183b0635062403121308132603243813210))).map Grid.toRows)
private def box5498_3_gram38_run8 : Option (Grid 12) := box5498_3_gram38_run8Rows.map Grid.ofRows
private theorem box5498_3_gram38_run8_eq : (box5498_3_gram38_run0.bind (run row5498Orientation.signs 8 0x8372835253427231432142704230321042b853877285b47075405320421074837183b0635062403121308132603243813210)) = box5498_3_gram38_run8 := by decide +kernel

private def box5498_3_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram38_run8.bind (run row5498Orientation.signs 8 0x8372835253427231432142704230321042b853877285b47075405320421074837183))).map Grid.toRows)
private def box5498_3_gram38_run16 : Option (Grid 12) := box5498_3_gram38_run16Rows.map Grid.ofRows
private theorem box5498_3_gram38_run16_eq : (box5498_3_gram38_run8.bind (run row5498Orientation.signs 8 0x8372835253427231432142704230321042b853877285b47075405320421074837183)) = box5498_3_gram38_run16 := by decide +kernel

private def box5498_3_gram38_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram38_run16.bind (run row5498Orientation.signs 8 0x8372835253427231432142704230321042b8))).map Grid.toRows)
private def box5498_3_gram38_run24 : Option (Grid 12) := box5498_3_gram38_run24Rows.map Grid.ofRows
private theorem box5498_3_gram38_run24_eq : (box5498_3_gram38_run16.bind (run row5498Orientation.signs 8 0x8372835253427231432142704230321042b8)) = box5498_3_gram38_run24 := by decide +kernel

private def box5498_3_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram38_run24.bind (run row5498Orientation.signs 1 0x8372))).map Grid.toRows)
private def box5498_3_gram38_run32 : Option (Grid 12) := box5498_3_gram38_run32Rows.map Grid.ofRows
private theorem box5498_3_gram38_run32_eq : (box5498_3_gram38_run24.bind (run row5498Orientation.signs 1 0x8372)) = box5498_3_gram38_run32 := by decide +kernel

private theorem box5498_3_gram38_run : box5498_3_gram36_right.bind (run row5498Orientation.signs 33 0x8372835253427231432142704230321042b853877285b47075405320421074837183b063506240312130813260324381321065828632813221303210816272312130) = box5498_3_gram38_run32 :=
  run_from_eq row5498Orientation.signs 8 25 0x8372835253427231432142704230321042b853877285b47075405320421074837183b063506240312130813260324381321065828632813221303210816272312130 box5498_3_gram38_run0_eq (run_from_eq row5498Orientation.signs 8 17 0x8372835253427231432142704230321042b853877285b47075405320421074837183b0635062403121308132603243813210 box5498_3_gram38_run8_eq (run_from_eq row5498Orientation.signs 8 9 0x8372835253427231432142704230321042b853877285b47075405320421074837183 box5498_3_gram38_run16_eq (run_from_eq row5498Orientation.signs 8 1 0x8372835253427231432142704230321042b8 box5498_3_gram38_run24_eq (box5498_3_gram38_run32_eq))))

def box5498_3_gram38 : Tree 12 := .close 33 0x8372835253427231432142704230321042b853877285b47075405320421074837183b063506240312130813260324381321065828632813221303210816272312130
private theorem box5498_3_gram38_checked : box5498_3_gram38.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram36_right = true :=
  Tree.checkToFrom_close_eq box5498_3_gram38_run (by decide +kernel)

def box5498_3_gram36 : Tree 12 := .split 0 0x0 2 3 (78904284241806) box5498_3_gram37 box5498_3_gram38
private theorem box5498_3_gram36_checked : box5498_3_gram36.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram30_right = true :=
  Tree.checkToFrom_split_eq box5498_3_gram36_run box5498_3_gram36_left_eq box5498_3_gram36_right_eq box5498_3_gram37_checked box5498_3_gram38_checked

def box5498_3_gram30 : Tree 12 := .split 1 0x6582 3 8 (63937605559042) box5498_3_gram31 box5498_3_gram36
private theorem box5498_3_gram30_checked : box5498_3_gram30.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box5498_3_gram30_run box5498_3_gram30_left_eq box5498_3_gram30_right_eq box5498_3_gram31_checked box5498_3_gram36_checked

def box5498_3_gram2 : Tree 12 := .split 0 0x0 2 8 (-158156286363845) box5498_3_gram3 box5498_3_gram30
private theorem box5498_3_gram2_checked : box5498_3_gram2.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box5498_3_gram2_run box5498_3_gram2_left_eq box5498_3_gram2_right_eq box5498_3_gram3_checked box5498_3_gram30_checked

private def box5498_3_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram1_right.bind (run row5498Orientation.signs 1 0x8673))).map Grid.toRows)
private def box5498_3_gram39_run0 : Option (Grid 12) := box5498_3_gram39_run0Rows.map Grid.ofRows
private theorem box5498_3_gram39_run0_eq : (box5498_3_gram1_right.bind (run row5498Orientation.signs 1 0x8673)) = box5498_3_gram39_run0 := by decide +kernel

private theorem box5498_3_gram39_run : box5498_3_gram1_right.bind (run row5498Orientation.signs 1 0x8673) = box5498_3_gram39_run0 :=
  box5498_3_gram39_run0_eq

private def box5498_3_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram39_run0 0 0 3 8 (158156286363844) false).map Grid.toRows)
private def box5498_3_gram39_left : Option (Grid 12) := box5498_3_gram39_leftRows.map Grid.ofRows
private theorem box5498_3_gram39_left_eq : splitChild? row5498Orientation.signs box5498_3_gram39_run0 0 0 3 8 (158156286363844) false = box5498_3_gram39_left := by decide +kernel

private def box5498_3_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram39_run0 0 0 3 8 (158156286363844) true).map Grid.toRows)
private def box5498_3_gram39_right : Option (Grid 12) := box5498_3_gram39_rightRows.map Grid.ofRows
private theorem box5498_3_gram39_right_eq : splitChild? row5498Orientation.signs box5498_3_gram39_run0 0 0 3 8 (158156286363844) true = box5498_3_gram39_right := by decide +kernel

private def box5498_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram39_left.bind (run row5498Orientation.signs 2 0x71838173))).map Grid.toRows)
private def box5498_3_gram40_run0 : Option (Grid 12) := box5498_3_gram40_run0Rows.map Grid.ofRows
private theorem box5498_3_gram40_run0_eq : (box5498_3_gram39_left.bind (run row5498Orientation.signs 2 0x71838173)) = box5498_3_gram40_run0 := by decide +kernel

private theorem box5498_3_gram40_run : box5498_3_gram39_left.bind (run row5498Orientation.signs 2 0x71838173) = box5498_3_gram40_run0 :=
  box5498_3_gram40_run0_eq

private def box5498_3_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram40_run0 0 0 2 8 (-158156286363845) false).map Grid.toRows)
private def box5498_3_gram40_left : Option (Grid 12) := box5498_3_gram40_leftRows.map Grid.ofRows
private theorem box5498_3_gram40_left_eq : splitChild? row5498Orientation.signs box5498_3_gram40_run0 0 0 2 8 (-158156286363845) false = box5498_3_gram40_left := by decide +kernel

private def box5498_3_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram40_run0 0 0 2 8 (-158156286363845) true).map Grid.toRows)
private def box5498_3_gram40_right : Option (Grid 12) := box5498_3_gram40_rightRows.map Grid.ofRows
private theorem box5498_3_gram40_right_eq : splitChild? row5498Orientation.signs box5498_3_gram40_run0 0 0 2 8 (-158156286363845) true = box5498_3_gram40_right := by decide +kernel

private def box5498_3_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram40_left.bind (run row5498Orientation.signs 1 0x8652))).map Grid.toRows)
private def box5498_3_gram41_run0 : Option (Grid 12) := box5498_3_gram41_run0Rows.map Grid.ofRows
private theorem box5498_3_gram41_run0_eq : (box5498_3_gram40_left.bind (run row5498Orientation.signs 1 0x8652)) = box5498_3_gram41_run0 := by decide +kernel

private theorem box5498_3_gram41_run : box5498_3_gram40_left.bind (run row5498Orientation.signs 1 0x8652) = box5498_3_gram41_run0 :=
  box5498_3_gram41_run0_eq

private def box5498_3_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram41_run0 0 0 2 3 (78904284241806) false).map Grid.toRows)
private def box5498_3_gram41_left : Option (Grid 12) := box5498_3_gram41_leftRows.map Grid.ofRows
private theorem box5498_3_gram41_left_eq : splitChild? row5498Orientation.signs box5498_3_gram41_run0 0 0 2 3 (78904284241806) false = box5498_3_gram41_left := by decide +kernel

private def box5498_3_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram41_run0 0 0 2 3 (78904284241806) true).map Grid.toRows)
private def box5498_3_gram41_right : Option (Grid 12) := box5498_3_gram41_rightRows.map Grid.ofRows
private theorem box5498_3_gram41_right_eq : splitChild? row5498Orientation.signs box5498_3_gram41_run0 0 0 2 3 (78904284241806) true = box5498_3_gram41_right := by decide +kernel

private def box5498_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram41_left.bind (run row5498Orientation.signs 8 0x32616130213060323261613060322130))).map Grid.toRows)
private def box5498_3_gram42_run0 : Option (Grid 12) := box5498_3_gram42_run0Rows.map Grid.ofRows
private theorem box5498_3_gram42_run0_eq : (box5498_3_gram41_left.bind (run row5498Orientation.signs 8 0x32616130213060323261613060322130)) = box5498_3_gram42_run0 := by decide +kernel

private theorem box5498_3_gram42_run : box5498_3_gram41_left.bind (run row5498Orientation.signs 8 0x32616130213060323261613060322130) = box5498_3_gram42_run0 :=
  box5498_3_gram42_run0_eq

private def box5498_3_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram42_run0 0 0 3 8 (134601616162643) false).map Grid.toRows)
private def box5498_3_gram42_left : Option (Grid 12) := box5498_3_gram42_leftRows.map Grid.ofRows
private theorem box5498_3_gram42_left_eq : splitChild? row5498Orientation.signs box5498_3_gram42_run0 0 0 3 8 (134601616162643) false = box5498_3_gram42_left := by decide +kernel

private def box5498_3_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram42_run0 0 0 3 8 (134601616162643) true).map Grid.toRows)
private def box5498_3_gram42_right : Option (Grid 12) := box5498_3_gram42_rightRows.map Grid.ofRows
private theorem box5498_3_gram42_right_eq : splitChild? row5498Orientation.signs box5498_3_gram42_run0 0 0 3 8 (134601616162643) true = box5498_3_gram42_right := by decide +kernel

private theorem box5498_3_gram43_run : box5498_3_gram42_left.bind (run row5498Orientation.signs 0 0x0) = box5498_3_gram42_left :=
  run_from_zero row5498Orientation.signs 0 box5498_3_gram42_left

private def box5498_3_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram42_left 0 0 2 8 (-181710956565045) false).map Grid.toRows)
private def box5498_3_gram43_left : Option (Grid 12) := box5498_3_gram43_leftRows.map Grid.ofRows
private theorem box5498_3_gram43_left_eq : splitChild? row5498Orientation.signs box5498_3_gram42_left 0 0 2 8 (-181710956565045) false = box5498_3_gram43_left := by decide +kernel

private def box5498_3_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram42_left 0 0 2 8 (-181710956565045) true).map Grid.toRows)
private def box5498_3_gram43_right : Option (Grid 12) := box5498_3_gram43_rightRows.map Grid.ofRows
private theorem box5498_3_gram43_right_eq : splitChild? row5498Orientation.signs box5498_3_gram42_left 0 0 2 8 (-181710956565045) true = box5498_3_gram43_right := by decide +kernel

private def box5498_3_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram43_left.bind (run row5498Orientation.signs 8 0x536265305387508775b0b5825362b0625062b2836582806286528632))).map Grid.toRows)
private def box5498_3_gram44_run0 : Option (Grid 12) := box5498_3_gram44_run0Rows.map Grid.ofRows
private theorem box5498_3_gram44_run0_eq : (box5498_3_gram43_left.bind (run row5498Orientation.signs 8 0x536265305387508775b0b5825362b0625062b2836582806286528632)) = box5498_3_gram44_run0 := by decide +kernel

private def box5498_3_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram44_run0.bind (run row5498Orientation.signs 6 0x536265305387508775b0b582))).map Grid.toRows)
private def box5498_3_gram44_run8 : Option (Grid 12) := box5498_3_gram44_run8Rows.map Grid.ofRows
private theorem box5498_3_gram44_run8_eq : (box5498_3_gram44_run0.bind (run row5498Orientation.signs 6 0x536265305387508775b0b582)) = box5498_3_gram44_run8 := by decide +kernel

private theorem box5498_3_gram44_run : box5498_3_gram43_left.bind (run row5498Orientation.signs 14 0x536265305387508775b0b5825362b0625062b2836582806286528632) = box5498_3_gram44_run8 :=
  run_from_eq row5498Orientation.signs 8 6 0x536265305387508775b0b5825362b0625062b2836582806286528632 box5498_3_gram44_run0_eq (box5498_3_gram44_run8_eq)

def box5498_3_gram44 : Tree 12 := .close 14 0x536265305387508775b0b5825362b0625062b2836582806286528632
private theorem box5498_3_gram44_checked : box5498_3_gram44.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram43_left = true :=
  Tree.checkToFrom_close_eq box5498_3_gram44_run (by decide +kernel)

private def box5498_3_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram43_right.bind (run row5498Orientation.signs 8 0x538253626532538775435387748353624381658286328132))).map Grid.toRows)
private def box5498_3_gram45_run0 : Option (Grid 12) := box5498_3_gram45_run0Rows.map Grid.ofRows
private theorem box5498_3_gram45_run0_eq : (box5498_3_gram43_right.bind (run row5498Orientation.signs 8 0x538253626532538775435387748353624381658286328132)) = box5498_3_gram45_run0 := by decide +kernel

private def box5498_3_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram45_run0.bind (run row5498Orientation.signs 4 0x5382536265325387))).map Grid.toRows)
private def box5498_3_gram45_run8 : Option (Grid 12) := box5498_3_gram45_run8Rows.map Grid.ofRows
private theorem box5498_3_gram45_run8_eq : (box5498_3_gram45_run0.bind (run row5498Orientation.signs 4 0x5382536265325387)) = box5498_3_gram45_run8 := by decide +kernel

private theorem box5498_3_gram45_run : box5498_3_gram43_right.bind (run row5498Orientation.signs 12 0x538253626532538775435387748353624381658286328132) = box5498_3_gram45_run8 :=
  run_from_eq row5498Orientation.signs 8 4 0x538253626532538775435387748353624381658286328132 box5498_3_gram45_run0_eq (box5498_3_gram45_run8_eq)

def box5498_3_gram45 : Tree 12 := .close 12 0x538253626532538775435387748353624381658286328132
private theorem box5498_3_gram45_checked : box5498_3_gram45.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram43_right = true :=
  Tree.checkToFrom_close_eq box5498_3_gram45_run (by decide +kernel)

def box5498_3_gram43 : Tree 12 := .split 0 0x0 2 8 (-181710956565045) box5498_3_gram44 box5498_3_gram45
private theorem box5498_3_gram43_checked : box5498_3_gram43.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram42_left = true :=
  Tree.checkToFrom_split_eq box5498_3_gram43_run box5498_3_gram43_left_eq box5498_3_gram43_right_eq box5498_3_gram44_checked box5498_3_gram45_checked

private def box5498_3_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram42_right.bind (run row5498Orientation.signs 8 0x21b6b184b4707483b06243814071403143877483b28371838173))).map Grid.toRows)
private def box5498_3_gram46_run0 : Option (Grid 12) := box5498_3_gram46_run0Rows.map Grid.ofRows
private theorem box5498_3_gram46_run0_eq : (box5498_3_gram42_right.bind (run row5498Orientation.signs 8 0x21b6b184b4707483b06243814071403143877483b28371838173)) = box5498_3_gram46_run0 := by decide +kernel

private def box5498_3_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram46_run0.bind (run row5498Orientation.signs 5 0x21b6b184b4707483b062))).map Grid.toRows)
private def box5498_3_gram46_run8 : Option (Grid 12) := box5498_3_gram46_run8Rows.map Grid.ofRows
private theorem box5498_3_gram46_run8_eq : (box5498_3_gram46_run0.bind (run row5498Orientation.signs 5 0x21b6b184b4707483b062)) = box5498_3_gram46_run8 := by decide +kernel

private theorem box5498_3_gram46_run : box5498_3_gram42_right.bind (run row5498Orientation.signs 13 0x21b6b184b4707483b06243814071403143877483b28371838173) = box5498_3_gram46_run8 :=
  run_from_eq row5498Orientation.signs 8 5 0x21b6b184b4707483b06243814071403143877483b28371838173 box5498_3_gram46_run0_eq (box5498_3_gram46_run8_eq)

def box5498_3_gram46 : Tree 12 := .close 13 0x21b6b184b4707483b06243814071403143877483b28371838173
private theorem box5498_3_gram46_checked : box5498_3_gram46.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram42_right = true :=
  Tree.checkToFrom_close_eq box5498_3_gram46_run (by decide +kernel)

def box5498_3_gram42 : Tree 12 := .split 8 0x32616130213060323261613060322130 3 8 (134601616162643) box5498_3_gram43 box5498_3_gram46
private theorem box5498_3_gram42_checked : box5498_3_gram42.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram41_left = true :=
  Tree.checkToFrom_split_eq box5498_3_gram42_run box5498_3_gram42_left_eq box5498_3_gram42_right_eq box5498_3_gram43_checked box5498_3_gram46_checked

private def box5498_3_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram41_right.bind (run row5498Orientation.signs 8 0xb0625062613260323210658286322130321021303210b2832130))).map Grid.toRows)
private def box5498_3_gram47_run0 : Option (Grid 12) := box5498_3_gram47_run0Rows.map Grid.ofRows
private theorem box5498_3_gram47_run0_eq : (box5498_3_gram41_right.bind (run row5498Orientation.signs 8 0xb0625062613260323210658286322130321021303210b2832130)) = box5498_3_gram47_run0 := by decide +kernel

private def box5498_3_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram47_run0.bind (run row5498Orientation.signs 5 0xb0625062613260323210))).map Grid.toRows)
private def box5498_3_gram47_run8 : Option (Grid 12) := box5498_3_gram47_run8Rows.map Grid.ofRows
private theorem box5498_3_gram47_run8_eq : (box5498_3_gram47_run0.bind (run row5498Orientation.signs 5 0xb0625062613260323210)) = box5498_3_gram47_run8 := by decide +kernel

private theorem box5498_3_gram47_run : box5498_3_gram41_right.bind (run row5498Orientation.signs 13 0xb0625062613260323210658286322130321021303210b2832130) = box5498_3_gram47_run8 :=
  run_from_eq row5498Orientation.signs 8 5 0xb0625062613260323210658286322130321021303210b2832130 box5498_3_gram47_run0_eq (box5498_3_gram47_run8_eq)

private def box5498_3_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram47_run8 0 0 3 8 (134601616162643) false).map Grid.toRows)
private def box5498_3_gram47_left : Option (Grid 12) := box5498_3_gram47_leftRows.map Grid.ofRows
private theorem box5498_3_gram47_left_eq : splitChild? row5498Orientation.signs box5498_3_gram47_run8 0 0 3 8 (134601616162643) false = box5498_3_gram47_left := by decide +kernel

private def box5498_3_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram47_run8 0 0 3 8 (134601616162643) true).map Grid.toRows)
private def box5498_3_gram47_right : Option (Grid 12) := box5498_3_gram47_rightRows.map Grid.ofRows
private theorem box5498_3_gram47_right_eq : splitChild? row5498Orientation.signs box5498_3_gram47_run8 0 0 3 8 (134601616162643) true = box5498_3_gram47_right := by decide +kernel

private def box5498_3_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram47_left.bind (run row5498Orientation.signs 2 0x53877183))).map Grid.toRows)
private def box5498_3_gram48_run0 : Option (Grid 12) := box5498_3_gram48_run0Rows.map Grid.ofRows
private theorem box5498_3_gram48_run0_eq : (box5498_3_gram47_left.bind (run row5498Orientation.signs 2 0x53877183)) = box5498_3_gram48_run0 := by decide +kernel

private theorem box5498_3_gram48_run : box5498_3_gram47_left.bind (run row5498Orientation.signs 2 0x53877183) = box5498_3_gram48_run0 :=
  box5498_3_gram48_run0_eq

private def box5498_3_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram48_run0 0 0 2 8 (-181710956565045) false).map Grid.toRows)
private def box5498_3_gram48_left : Option (Grid 12) := box5498_3_gram48_leftRows.map Grid.ofRows
private theorem box5498_3_gram48_left_eq : splitChild? row5498Orientation.signs box5498_3_gram48_run0 0 0 2 8 (-181710956565045) false = box5498_3_gram48_left := by decide +kernel

private def box5498_3_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram48_run0 0 0 2 8 (-181710956565045) true).map Grid.toRows)
private def box5498_3_gram48_right : Option (Grid 12) := box5498_3_gram48_rightRows.map Grid.ofRows
private theorem box5498_3_gram48_right_eq : splitChild? row5498Orientation.signs box5498_3_gram48_run0 0 0 2 8 (-181710956565045) true = box5498_3_gram48_right := by decide +kernel

private def box5498_3_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram48_left.bind (run row5498Orientation.signs 8 0xb184b453432142b85387b453b582b3625362b162438175b0b283b5826582816286528632))).map Grid.toRows)
private def box5498_3_gram49_run0 : Option (Grid 12) := box5498_3_gram49_run0Rows.map Grid.ofRows
private theorem box5498_3_gram49_run0_eq : (box5498_3_gram48_left.bind (run row5498Orientation.signs 8 0xb184b453432142b85387b453b582b3625362b162438175b0b283b5826582816286528632)) = box5498_3_gram49_run0 := by decide +kernel

private def box5498_3_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram49_run0.bind (run row5498Orientation.signs 8 0xb184b453432142b85387b453b582b3625362b162))).map Grid.toRows)
private def box5498_3_gram49_run8 : Option (Grid 12) := box5498_3_gram49_run8Rows.map Grid.ofRows
private theorem box5498_3_gram49_run8_eq : (box5498_3_gram49_run0.bind (run row5498Orientation.signs 8 0xb184b453432142b85387b453b582b3625362b162)) = box5498_3_gram49_run8 := by decide +kernel

private def box5498_3_gram49_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram49_run8.bind (run row5498Orientation.signs 2 0xb184b453))).map Grid.toRows)
private def box5498_3_gram49_run16 : Option (Grid 12) := box5498_3_gram49_run16Rows.map Grid.ofRows
private theorem box5498_3_gram49_run16_eq : (box5498_3_gram49_run8.bind (run row5498Orientation.signs 2 0xb184b453)) = box5498_3_gram49_run16 := by decide +kernel

private theorem box5498_3_gram49_run : box5498_3_gram48_left.bind (run row5498Orientation.signs 18 0xb184b453432142b85387b453b582b3625362b162438175b0b283b5826582816286528632) = box5498_3_gram49_run16 :=
  run_from_eq row5498Orientation.signs 8 10 0xb184b453432142b85387b453b582b3625362b162438175b0b283b5826582816286528632 box5498_3_gram49_run0_eq (run_from_eq row5498Orientation.signs 8 2 0xb184b453432142b85387b453b582b3625362b162 box5498_3_gram49_run8_eq (box5498_3_gram49_run16_eq))

def box5498_3_gram49 : Tree 12 := .close 18 0xb184b453432142b85387b453b582b3625362b162438175b0b283b5826582816286528632
private theorem box5498_3_gram49_checked : box5498_3_gram49.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram48_left = true :=
  Tree.checkToFrom_close_eq box5498_3_gram49_run (by decide +kernel)

private def box5498_3_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram48_right.bind (run row5498Orientation.signs 8 0x43525432425143215120421042b85387506365324071403175b0b4705387748353625062438175b0b582658281628632))).map Grid.toRows)
private def box5498_3_gram50_run0 : Option (Grid 12) := box5498_3_gram50_run0Rows.map Grid.ofRows
private theorem box5498_3_gram50_run0_eq : (box5498_3_gram48_right.bind (run row5498Orientation.signs 8 0x43525432425143215120421042b85387506365324071403175b0b4705387748353625062438175b0b582658281628632)) = box5498_3_gram50_run0 := by decide +kernel

private def box5498_3_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram50_run0.bind (run row5498Orientation.signs 8 0x43525432425143215120421042b85387506365324071403175b0b47053877483))).map Grid.toRows)
private def box5498_3_gram50_run8 : Option (Grid 12) := box5498_3_gram50_run8Rows.map Grid.ofRows
private theorem box5498_3_gram50_run8_eq : (box5498_3_gram50_run0.bind (run row5498Orientation.signs 8 0x43525432425143215120421042b85387506365324071403175b0b47053877483)) = box5498_3_gram50_run8 := by decide +kernel

private def box5498_3_gram50_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram50_run8.bind (run row5498Orientation.signs 8 0x43525432425143215120421042b85387))).map Grid.toRows)
private def box5498_3_gram50_run16 : Option (Grid 12) := box5498_3_gram50_run16Rows.map Grid.ofRows
private theorem box5498_3_gram50_run16_eq : (box5498_3_gram50_run8.bind (run row5498Orientation.signs 8 0x43525432425143215120421042b85387)) = box5498_3_gram50_run16 := by decide +kernel

private theorem box5498_3_gram50_run : box5498_3_gram48_right.bind (run row5498Orientation.signs 24 0x43525432425143215120421042b85387506365324071403175b0b4705387748353625062438175b0b582658281628632) = box5498_3_gram50_run16 :=
  run_from_eq row5498Orientation.signs 8 16 0x43525432425143215120421042b85387506365324071403175b0b4705387748353625062438175b0b582658281628632 box5498_3_gram50_run0_eq (run_from_eq row5498Orientation.signs 8 8 0x43525432425143215120421042b85387506365324071403175b0b47053877483 box5498_3_gram50_run8_eq (box5498_3_gram50_run16_eq))

def box5498_3_gram50 : Tree 12 := .close 24 0x43525432425143215120421042b85387506365324071403175b0b4705387748353625062438175b0b582658281628632
private theorem box5498_3_gram50_checked : box5498_3_gram50.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram48_right = true :=
  Tree.checkToFrom_close_eq box5498_3_gram50_run (by decide +kernel)

def box5498_3_gram48 : Tree 12 := .split 2 0x53877183 2 8 (-181710956565045) box5498_3_gram49 box5498_3_gram50
private theorem box5498_3_gram48_checked : box5498_3_gram48.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram47_left = true :=
  Tree.checkToFrom_split_eq box5498_3_gram48_run box5498_3_gram48_left_eq box5498_3_gram48_right_eq box5498_3_gram49_checked box5498_3_gram50_checked

private def box5498_3_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram47_right.bind (run row5498Orientation.signs 8 0xb1848173b4707483b162b0624071403143877483b2837183))).map Grid.toRows)
private def box5498_3_gram51_run0 : Option (Grid 12) := box5498_3_gram51_run0Rows.map Grid.ofRows
private theorem box5498_3_gram51_run0_eq : (box5498_3_gram47_right.bind (run row5498Orientation.signs 8 0xb1848173b4707483b162b0624071403143877483b2837183)) = box5498_3_gram51_run0 := by decide +kernel

private def box5498_3_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram51_run0.bind (run row5498Orientation.signs 4 0xb1848173b4707483))).map Grid.toRows)
private def box5498_3_gram51_run8 : Option (Grid 12) := box5498_3_gram51_run8Rows.map Grid.ofRows
private theorem box5498_3_gram51_run8_eq : (box5498_3_gram51_run0.bind (run row5498Orientation.signs 4 0xb1848173b4707483)) = box5498_3_gram51_run8 := by decide +kernel

private theorem box5498_3_gram51_run : box5498_3_gram47_right.bind (run row5498Orientation.signs 12 0xb1848173b4707483b162b0624071403143877483b2837183) = box5498_3_gram51_run8 :=
  run_from_eq row5498Orientation.signs 8 4 0xb1848173b4707483b162b0624071403143877483b2837183 box5498_3_gram51_run0_eq (box5498_3_gram51_run8_eq)

def box5498_3_gram51 : Tree 12 := .close 12 0xb1848173b4707483b162b0624071403143877483b2837183
private theorem box5498_3_gram51_checked : box5498_3_gram51.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram47_right = true :=
  Tree.checkToFrom_close_eq box5498_3_gram51_run (by decide +kernel)

def box5498_3_gram47 : Tree 12 := .split 13 0xb0625062613260323210658286322130321021303210b2832130 3 8 (134601616162643) box5498_3_gram48 box5498_3_gram51
private theorem box5498_3_gram47_checked : box5498_3_gram47.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram41_right = true :=
  Tree.checkToFrom_split_eq box5498_3_gram47_run box5498_3_gram47_left_eq box5498_3_gram47_right_eq box5498_3_gram48_checked box5498_3_gram51_checked

def box5498_3_gram41 : Tree 12 := .split 1 0x8652 2 3 (78904284241806) box5498_3_gram42 box5498_3_gram47
private theorem box5498_3_gram41_checked : box5498_3_gram41.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram40_left = true :=
  Tree.checkToFrom_split_eq box5498_3_gram41_run box5498_3_gram41_left_eq box5498_3_gram41_right_eq box5498_3_gram42_checked box5498_3_gram47_checked

private def box5498_3_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram40_right.bind (run row5498Orientation.signs 2 0x42858162))).map Grid.toRows)
private def box5498_3_gram52_run0 : Option (Grid 12) := box5498_3_gram52_run0Rows.map Grid.ofRows
private theorem box5498_3_gram52_run0_eq : (box5498_3_gram40_right.bind (run row5498Orientation.signs 2 0x42858162)) = box5498_3_gram52_run0 := by decide +kernel

private theorem box5498_3_gram52_run : box5498_3_gram40_right.bind (run row5498Orientation.signs 2 0x42858162) = box5498_3_gram52_run0 :=
  box5498_3_gram52_run0_eq

private def box5498_3_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram52_run0 0 0 2 3 (78904284241806) false).map Grid.toRows)
private def box5498_3_gram52_left : Option (Grid 12) := box5498_3_gram52_leftRows.map Grid.ofRows
private theorem box5498_3_gram52_left_eq : splitChild? row5498Orientation.signs box5498_3_gram52_run0 0 0 2 3 (78904284241806) false = box5498_3_gram52_left := by decide +kernel

private def box5498_3_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram52_run0 0 0 2 3 (78904284241806) true).map Grid.toRows)
private def box5498_3_gram52_right : Option (Grid 12) := box5498_3_gram52_rightRows.map Grid.ofRows
private theorem box5498_3_gram52_right_eq : splitChild? row5498Orientation.signs box5498_3_gram52_run0 0 0 2 3 (78904284241806) true = box5498_3_gram52_right := by decide +kernel

private def box5498_3_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram52_left.bind (run row5498Orientation.signs 8 0xb763b372b271726176212130b1877285b1737132326172317540728574834031754050624381403161307483658286328132603243812130813232612130))).map Grid.toRows)
private def box5498_3_gram53_run0 : Option (Grid 12) := box5498_3_gram53_run0Rows.map Grid.ofRows
private theorem box5498_3_gram53_run0_eq : (box5498_3_gram52_left.bind (run row5498Orientation.signs 8 0xb763b372b271726176212130b1877285b1737132326172317540728574834031754050624381403161307483658286328132603243812130813232612130)) = box5498_3_gram53_run0 := by decide +kernel

private def box5498_3_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram53_run0.bind (run row5498Orientation.signs 8 0xb763b372b271726176212130b1877285b17371323261723175407285748340317540506243814031613074836582))).map Grid.toRows)
private def box5498_3_gram53_run8 : Option (Grid 12) := box5498_3_gram53_run8Rows.map Grid.ofRows
private theorem box5498_3_gram53_run8_eq : (box5498_3_gram53_run0.bind (run row5498Orientation.signs 8 0xb763b372b271726176212130b1877285b17371323261723175407285748340317540506243814031613074836582)) = box5498_3_gram53_run8 := by decide +kernel

private def box5498_3_gram53_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram53_run8.bind (run row5498Orientation.signs 8 0xb763b372b271726176212130b1877285b173713232617231754072857483))).map Grid.toRows)
private def box5498_3_gram53_run16 : Option (Grid 12) := box5498_3_gram53_run16Rows.map Grid.ofRows
private theorem box5498_3_gram53_run16_eq : (box5498_3_gram53_run8.bind (run row5498Orientation.signs 8 0xb763b372b271726176212130b1877285b173713232617231754072857483)) = box5498_3_gram53_run16 := by decide +kernel

private def box5498_3_gram53_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram53_run16.bind (run row5498Orientation.signs 7 0xb763b372b271726176212130b187))).map Grid.toRows)
private def box5498_3_gram53_run24 : Option (Grid 12) := box5498_3_gram53_run24Rows.map Grid.ofRows
private theorem box5498_3_gram53_run24_eq : (box5498_3_gram53_run16.bind (run row5498Orientation.signs 7 0xb763b372b271726176212130b187)) = box5498_3_gram53_run24 := by decide +kernel

private theorem box5498_3_gram53_run : box5498_3_gram52_left.bind (run row5498Orientation.signs 31 0xb763b372b271726176212130b1877285b1737132326172317540728574834031754050624381403161307483658286328132603243812130813232612130) = box5498_3_gram53_run24 :=
  run_from_eq row5498Orientation.signs 8 23 0xb763b372b271726176212130b1877285b1737132326172317540728574834031754050624381403161307483658286328132603243812130813232612130 box5498_3_gram53_run0_eq (run_from_eq row5498Orientation.signs 8 15 0xb763b372b271726176212130b1877285b17371323261723175407285748340317540506243814031613074836582 box5498_3_gram53_run8_eq (run_from_eq row5498Orientation.signs 8 7 0xb763b372b271726176212130b1877285b173713232617231754072857483 box5498_3_gram53_run16_eq (box5498_3_gram53_run24_eq)))

def box5498_3_gram53 : Tree 12 := .close 31 0xb763b372b271726176212130b1877285b1737132326172317540728574834031754050624381403161307483658286328132603243812130813232612130
private theorem box5498_3_gram53_checked : box5498_3_gram53.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram52_left = true :=
  Tree.checkToFrom_close_eq box5498_3_gram53_run (by decide +kernel)

private def box5498_3_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram52_right.bind (run row5498Orientation.signs 8 0xb740741040b770637482b072b06276327132b27142714071726176217480b4707285b083b173b06380628632713261324031748075402130421032107285748380625062603243817261803140317540213032107483816250628632613260324381403121303210658281628632438121303210816286322130))).map Grid.toRows)
private def box5498_3_gram54_run0 : Option (Grid 12) := box5498_3_gram54_run0Rows.map Grid.ofRows
private theorem box5498_3_gram54_run0_eq : (box5498_3_gram52_right.bind (run row5498Orientation.signs 8 0xb740741040b770637482b072b06276327132b27142714071726176217480b4707285b083b173b06380628632713261324031748075402130421032107285748380625062603243817261803140317540213032107483816250628632613260324381403121303210658281628632438121303210816286322130)) = box5498_3_gram54_run0 := by decide +kernel

private def box5498_3_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram54_run0.bind (run row5498Orientation.signs 8 0xb740741040b770637482b072b06276327132b27142714071726176217480b4707285b083b173b063806286327132613240317480754021304210321072857483806250626032438172618031403175402130321074838162506286326132603243814031213032106582))).map Grid.toRows)
private def box5498_3_gram54_run8 : Option (Grid 12) := box5498_3_gram54_run8Rows.map Grid.ofRows
private theorem box5498_3_gram54_run8_eq : (box5498_3_gram54_run0.bind (run row5498Orientation.signs 8 0xb740741040b770637482b072b06276327132b27142714071726176217480b4707285b083b173b063806286327132613240317480754021304210321072857483806250626032438172618031403175402130321074838162506286326132603243814031213032106582)) = box5498_3_gram54_run8 := by decide +kernel

private def box5498_3_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram54_run8.bind (run row5498Orientation.signs 8 0xb740741040b770637482b072b06276327132b27142714071726176217480b4707285b083b173b0638062863271326132403174807540213042103210728574838062506260324381726180314031754021303210748381625062))).map Grid.toRows)
private def box5498_3_gram54_run16 : Option (Grid 12) := box5498_3_gram54_run16Rows.map Grid.ofRows
private theorem box5498_3_gram54_run16_eq : (box5498_3_gram54_run8.bind (run row5498Orientation.signs 8 0xb740741040b770637482b072b06276327132b27142714071726176217480b4707285b083b173b0638062863271326132403174807540213042103210728574838062506260324381726180314031754021303210748381625062)) = box5498_3_gram54_run16 := by decide +kernel

private def box5498_3_gram54_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram54_run16.bind (run row5498Orientation.signs 8 0xb740741040b770637482b072b06276327132b27142714071726176217480b4707285b083b173b06380628632713261324031748075402130421032107285748380625062603243817261))).map Grid.toRows)
private def box5498_3_gram54_run24 : Option (Grid 12) := box5498_3_gram54_run24Rows.map Grid.ofRows
private theorem box5498_3_gram54_run24_eq : (box5498_3_gram54_run16.bind (run row5498Orientation.signs 8 0xb740741040b770637482b072b06276327132b27142714071726176217480b4707285b083b173b06380628632713261324031748075402130421032107285748380625062603243817261)) = box5498_3_gram54_run24 := by decide +kernel

private def box5498_3_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram54_run24.bind (run row5498Orientation.signs 8 0xb740741040b770637482b072b06276327132b27142714071726176217480b4707285b083b173b063806286327132613240317480754021304210))).map Grid.toRows)
private def box5498_3_gram54_run32 : Option (Grid 12) := box5498_3_gram54_run32Rows.map Grid.ofRows
private theorem box5498_3_gram54_run32_eq : (box5498_3_gram54_run24.bind (run row5498Orientation.signs 8 0xb740741040b770637482b072b06276327132b27142714071726176217480b4707285b083b173b063806286327132613240317480754021304210)) = box5498_3_gram54_run32 := by decide +kernel

private def box5498_3_gram54_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram54_run32.bind (run row5498Orientation.signs 8 0xb740741040b770637482b072b06276327132b27142714071726176217480b4707285b083b173b0638062))).map Grid.toRows)
private def box5498_3_gram54_run40 : Option (Grid 12) := box5498_3_gram54_run40Rows.map Grid.ofRows
private theorem box5498_3_gram54_run40_eq : (box5498_3_gram54_run32.bind (run row5498Orientation.signs 8 0xb740741040b770637482b072b06276327132b27142714071726176217480b4707285b083b173b0638062)) = box5498_3_gram54_run40 := by decide +kernel

private def box5498_3_gram54_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram54_run40.bind (run row5498Orientation.signs 8 0xb740741040b770637482b072b06276327132b271427140717261))).map Grid.toRows)
private def box5498_3_gram54_run48 : Option (Grid 12) := box5498_3_gram54_run48Rows.map Grid.ofRows
private theorem box5498_3_gram54_run48_eq : (box5498_3_gram54_run40.bind (run row5498Orientation.signs 8 0xb740741040b770637482b072b06276327132b271427140717261)) = box5498_3_gram54_run48 := by decide +kernel

private def box5498_3_gram54_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram54_run48.bind (run row5498Orientation.signs 5 0xb740741040b770637482))).map Grid.toRows)
private def box5498_3_gram54_run56 : Option (Grid 12) := box5498_3_gram54_run56Rows.map Grid.ofRows
private theorem box5498_3_gram54_run56_eq : (box5498_3_gram54_run48.bind (run row5498Orientation.signs 5 0xb740741040b770637482)) = box5498_3_gram54_run56 := by decide +kernel

private theorem box5498_3_gram54_run : box5498_3_gram52_right.bind (run row5498Orientation.signs 61 0xb740741040b770637482b072b06276327132b27142714071726176217480b4707285b083b173b06380628632713261324031748075402130421032107285748380625062603243817261803140317540213032107483816250628632613260324381403121303210658281628632438121303210816286322130) = box5498_3_gram54_run56 :=
  run_from_eq row5498Orientation.signs 8 53 0xb740741040b770637482b072b06276327132b27142714071726176217480b4707285b083b173b06380628632713261324031748075402130421032107285748380625062603243817261803140317540213032107483816250628632613260324381403121303210658281628632438121303210816286322130 box5498_3_gram54_run0_eq (run_from_eq row5498Orientation.signs 8 45 0xb740741040b770637482b072b06276327132b27142714071726176217480b4707285b083b173b063806286327132613240317480754021304210321072857483806250626032438172618031403175402130321074838162506286326132603243814031213032106582 box5498_3_gram54_run8_eq (run_from_eq row5498Orientation.signs 8 37 0xb740741040b770637482b072b06276327132b27142714071726176217480b4707285b083b173b0638062863271326132403174807540213042103210728574838062506260324381726180314031754021303210748381625062 box5498_3_gram54_run16_eq (run_from_eq row5498Orientation.signs 8 29 0xb740741040b770637482b072b06276327132b27142714071726176217480b4707285b083b173b06380628632713261324031748075402130421032107285748380625062603243817261 box5498_3_gram54_run24_eq (run_from_eq row5498Orientation.signs 8 21 0xb740741040b770637482b072b06276327132b27142714071726176217480b4707285b083b173b063806286327132613240317480754021304210 box5498_3_gram54_run32_eq (run_from_eq row5498Orientation.signs 8 13 0xb740741040b770637482b072b06276327132b27142714071726176217480b4707285b083b173b0638062 box5498_3_gram54_run40_eq (run_from_eq row5498Orientation.signs 8 5 0xb740741040b770637482b072b06276327132b271427140717261 box5498_3_gram54_run48_eq (box5498_3_gram54_run56_eq)))))))

def box5498_3_gram54 : Tree 12 := .close 61 0xb740741040b770637482b072b06276327132b27142714071726176217480b4707285b083b173b06380628632713261324031748075402130421032107285748380625062603243817261803140317540213032107483816250628632613260324381403121303210658281628632438121303210816286322130
private theorem box5498_3_gram54_checked : box5498_3_gram54.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram52_right = true :=
  Tree.checkToFrom_close_eq box5498_3_gram54_run (by decide +kernel)

def box5498_3_gram52 : Tree 12 := .split 2 0x42858162 2 3 (78904284241806) box5498_3_gram53 box5498_3_gram54
private theorem box5498_3_gram52_checked : box5498_3_gram52.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram40_right = true :=
  Tree.checkToFrom_split_eq box5498_3_gram52_run box5498_3_gram52_left_eq box5498_3_gram52_right_eq box5498_3_gram53_checked box5498_3_gram54_checked

def box5498_3_gram40 : Tree 12 := .split 2 0x71838173 2 8 (-158156286363845) box5498_3_gram41 box5498_3_gram52
private theorem box5498_3_gram40_checked : box5498_3_gram40.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram39_left = true :=
  Tree.checkToFrom_split_eq box5498_3_gram40_run box5498_3_gram40_left_eq box5498_3_gram40_right_eq box5498_3_gram41_checked box5498_3_gram52_checked

private def box5498_3_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram39_right.bind (run row5498Orientation.signs 8 0x62b1b261b230b130b184b0747480b470748340314310b083b06280314031b3874387b2838173))).map Grid.toRows)
private def box5498_3_gram55_run0 : Option (Grid 12) := box5498_3_gram55_run0Rows.map Grid.ofRows
private theorem box5498_3_gram55_run0_eq : (box5498_3_gram39_right.bind (run row5498Orientation.signs 8 0x62b1b261b230b130b184b0747480b470748340314310b083b06280314031b3874387b2838173)) = box5498_3_gram55_run0 := by decide +kernel

private def box5498_3_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram55_run0.bind (run row5498Orientation.signs 8 0x62b1b261b230b130b184b0747480b470748340314310))).map Grid.toRows)
private def box5498_3_gram55_run8 : Option (Grid 12) := box5498_3_gram55_run8Rows.map Grid.ofRows
private theorem box5498_3_gram55_run8_eq : (box5498_3_gram55_run0.bind (run row5498Orientation.signs 8 0x62b1b261b230b130b184b0747480b470748340314310)) = box5498_3_gram55_run8 := by decide +kernel

private def box5498_3_gram55_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram55_run8.bind (run row5498Orientation.signs 3 0x62b1b261b230))).map Grid.toRows)
private def box5498_3_gram55_run16 : Option (Grid 12) := box5498_3_gram55_run16Rows.map Grid.ofRows
private theorem box5498_3_gram55_run16_eq : (box5498_3_gram55_run8.bind (run row5498Orientation.signs 3 0x62b1b261b230)) = box5498_3_gram55_run16 := by decide +kernel

private theorem box5498_3_gram55_run : box5498_3_gram39_right.bind (run row5498Orientation.signs 19 0x62b1b261b230b130b184b0747480b470748340314310b083b06280314031b3874387b2838173) = box5498_3_gram55_run16 :=
  run_from_eq row5498Orientation.signs 8 11 0x62b1b261b230b130b184b0747480b470748340314310b083b06280314031b3874387b2838173 box5498_3_gram55_run0_eq (run_from_eq row5498Orientation.signs 8 3 0x62b1b261b230b130b184b0747480b470748340314310 box5498_3_gram55_run8_eq (box5498_3_gram55_run16_eq))

def box5498_3_gram55 : Tree 12 := .close 19 0x62b1b261b230b130b184b0747480b470748340314310b083b06280314031b3874387b2838173
private theorem box5498_3_gram55_checked : box5498_3_gram55.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram39_right = true :=
  Tree.checkToFrom_close_eq box5498_3_gram55_run (by decide +kernel)

def box5498_3_gram39 : Tree 12 := .split 1 0x8673 3 8 (158156286363844) box5498_3_gram40 box5498_3_gram55
private theorem box5498_3_gram39_checked : box5498_3_gram39.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box5498_3_gram39_run box5498_3_gram39_left_eq box5498_3_gram39_right_eq box5498_3_gram40_checked box5498_3_gram55_checked

def box5498_3_gram1 : Tree 12 := .split 7 0x3210603221303261213032107263 3 8 (111046945961443) box5498_3_gram2 box5498_3_gram39
private theorem box5498_3_gram1_checked : box5498_3_gram1.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box5498_3_gram1_run box5498_3_gram1_left_eq box5498_3_gram1_right_eq box5498_3_gram2_checked box5498_3_gram39_checked

private def box5498_3_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram0_right.bind (run row5498Orientation.signs 8 0x603232102130321072633261213032103261213032103261213032104285326121303210))).map Grid.toRows)
private def box5498_3_gram56_run0 : Option (Grid 12) := box5498_3_gram56_run0Rows.map Grid.ofRows
private theorem box5498_3_gram56_run0_eq : (box5498_3_gram0_right.bind (run row5498Orientation.signs 8 0x603232102130321072633261213032103261213032103261213032104285326121303210)) = box5498_3_gram56_run0 := by decide +kernel

private def box5498_3_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram56_run0.bind (run row5498Orientation.signs 8 0x6032321021303210726332612130321032612130))).map Grid.toRows)
private def box5498_3_gram56_run8 : Option (Grid 12) := box5498_3_gram56_run8Rows.map Grid.ofRows
private theorem box5498_3_gram56_run8_eq : (box5498_3_gram56_run0.bind (run row5498Orientation.signs 8 0x6032321021303210726332612130321032612130)) = box5498_3_gram56_run8 := by decide +kernel

private def box5498_3_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram56_run8.bind (run row5498Orientation.signs 2 0x60323210))).map Grid.toRows)
private def box5498_3_gram56_run16 : Option (Grid 12) := box5498_3_gram56_run16Rows.map Grid.ofRows
private theorem box5498_3_gram56_run16_eq : (box5498_3_gram56_run8.bind (run row5498Orientation.signs 2 0x60323210)) = box5498_3_gram56_run16 := by decide +kernel

private theorem box5498_3_gram56_run : box5498_3_gram0_right.bind (run row5498Orientation.signs 18 0x603232102130321072633261213032103261213032103261213032104285326121303210) = box5498_3_gram56_run16 :=
  run_from_eq row5498Orientation.signs 8 10 0x603232102130321072633261213032103261213032103261213032104285326121303210 box5498_3_gram56_run0_eq (run_from_eq row5498Orientation.signs 8 2 0x6032321021303210726332612130321032612130 box5498_3_gram56_run8_eq (box5498_3_gram56_run16_eq))

private def box5498_3_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram56_run16 0 0 3 8 (111046945961443) false).map Grid.toRows)
private def box5498_3_gram56_left : Option (Grid 12) := box5498_3_gram56_leftRows.map Grid.ofRows
private theorem box5498_3_gram56_left_eq : splitChild? row5498Orientation.signs box5498_3_gram56_run16 0 0 3 8 (111046945961443) false = box5498_3_gram56_left := by decide +kernel

private def box5498_3_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram56_run16 0 0 3 8 (111046945961443) true).map Grid.toRows)
private def box5498_3_gram56_right : Option (Grid 12) := box5498_3_gram56_rightRows.map Grid.ofRows
private theorem box5498_3_gram56_right_eq : splitChild? row5498Orientation.signs box5498_3_gram56_run16 0 0 3 8 (111046945961443) true = box5498_3_gram56_right := by decide +kernel

private theorem box5498_3_gram57_run : box5498_3_gram56_left.bind (run row5498Orientation.signs 0 0x0) = box5498_3_gram56_left :=
  run_from_zero row5498Orientation.signs 0 box5498_3_gram56_left

private def box5498_3_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram56_left 0 0 2 8 (-63937605559043) false).map Grid.toRows)
private def box5498_3_gram57_left : Option (Grid 12) := box5498_3_gram57_leftRows.map Grid.ofRows
private theorem box5498_3_gram57_left_eq : splitChild? row5498Orientation.signs box5498_3_gram56_left 0 0 2 8 (-63937605559043) false = box5498_3_gram57_left := by decide +kernel

private def box5498_3_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram56_left 0 0 2 8 (-63937605559043) true).map Grid.toRows)
private def box5498_3_gram57_right : Option (Grid 12) := box5498_3_gram57_rightRows.map Grid.ofRows
private theorem box5498_3_gram57_right_eq : splitChild? row5498Orientation.signs box5498_3_gram56_left 0 0 2 8 (-63937605559043) true = box5498_3_gram57_right := by decide +kernel

private def box5498_3_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram57_left.bind (run row5498Orientation.signs 2 0x80628132))).map Grid.toRows)
private def box5498_3_gram58_run0 : Option (Grid 12) := box5498_3_gram58_run0Rows.map Grid.ofRows
private theorem box5498_3_gram58_run0_eq : (box5498_3_gram57_left.bind (run row5498Orientation.signs 2 0x80628132)) = box5498_3_gram58_run0 := by decide +kernel

private theorem box5498_3_gram58_run : box5498_3_gram57_left.bind (run row5498Orientation.signs 2 0x80628132) = box5498_3_gram58_run0 :=
  box5498_3_gram58_run0_eq

private def box5498_3_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram58_run0 0 0 3 8 (63937605559042) false).map Grid.toRows)
private def box5498_3_gram58_left : Option (Grid 12) := box5498_3_gram58_leftRows.map Grid.ofRows
private theorem box5498_3_gram58_left_eq : splitChild? row5498Orientation.signs box5498_3_gram58_run0 0 0 3 8 (63937605559042) false = box5498_3_gram58_left := by decide +kernel

private def box5498_3_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram58_run0 0 0 3 8 (63937605559042) true).map Grid.toRows)
private def box5498_3_gram58_right : Option (Grid 12) := box5498_3_gram58_rightRows.map Grid.ofRows
private theorem box5498_3_gram58_right_eq : splitChild? row5498Orientation.signs box5498_3_gram58_run0 0 0 3 8 (63937605559042) true = box5498_3_gram58_right := by decide +kernel

private def box5498_3_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram58_left.bind (run row5498Orientation.signs 8 0x217321633280728575a474837183807381324381))).map Grid.toRows)
private def box5498_3_gram59_run0 : Option (Grid 12) := box5498_3_gram59_run0Rows.map Grid.ofRows
private theorem box5498_3_gram59_run0_eq : (box5498_3_gram58_left.bind (run row5498Orientation.signs 8 0x217321633280728575a474837183807381324381)) = box5498_3_gram59_run0 := by decide +kernel

private def box5498_3_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram59_run0.bind (run row5498Orientation.signs 2 0x21732163))).map Grid.toRows)
private def box5498_3_gram59_run8 : Option (Grid 12) := box5498_3_gram59_run8Rows.map Grid.ofRows
private theorem box5498_3_gram59_run8_eq : (box5498_3_gram59_run0.bind (run row5498Orientation.signs 2 0x21732163)) = box5498_3_gram59_run8 := by decide +kernel

private theorem box5498_3_gram59_run : box5498_3_gram58_left.bind (run row5498Orientation.signs 10 0x217321633280728575a474837183807381324381) = box5498_3_gram59_run8 :=
  run_from_eq row5498Orientation.signs 8 2 0x217321633280728575a474837183807381324381 box5498_3_gram59_run0_eq (box5498_3_gram59_run8_eq)

def box5498_3_gram59 : Tree 12 := .close 10 0x217321633280728575a474837183807381324381
private theorem box5498_3_gram59_checked : box5498_3_gram59.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram58_left = true :=
  Tree.checkToFrom_close_eq box5498_3_gram59_run (by decide +kernel)

private def box5498_3_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram58_right.bind (run row5498Orientation.signs 1 0x8132))).map Grid.toRows)
private def box5498_3_gram60_run0 : Option (Grid 12) := box5498_3_gram60_run0Rows.map Grid.ofRows
private theorem box5498_3_gram60_run0_eq : (box5498_3_gram58_right.bind (run row5498Orientation.signs 1 0x8132)) = box5498_3_gram60_run0 := by decide +kernel

private theorem box5498_3_gram60_run : box5498_3_gram58_right.bind (run row5498Orientation.signs 1 0x8132) = box5498_3_gram60_run0 :=
  box5498_3_gram60_run0_eq

private def box5498_3_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram60_run0 0 0 2 3 (78904284241806) false).map Grid.toRows)
private def box5498_3_gram60_left : Option (Grid 12) := box5498_3_gram60_leftRows.map Grid.ofRows
private theorem box5498_3_gram60_left_eq : splitChild? row5498Orientation.signs box5498_3_gram60_run0 0 0 2 3 (78904284241806) false = box5498_3_gram60_left := by decide +kernel

private def box5498_3_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram60_run0 0 0 2 3 (78904284241806) true).map Grid.toRows)
private def box5498_3_gram60_right : Option (Grid 12) := box5498_3_gram60_rightRows.map Grid.ofRows
private theorem box5498_3_gram60_right_eq : splitChild? row5498Orientation.signs box5498_3_gram60_run0 0 0 2 3 (78904284241806) true = box5498_3_gram60_right := by decide +kernel

private def box5498_3_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram60_left.bind (run row5498Orientation.signs 7 0x8032328132618231803183212130))).map Grid.toRows)
private def box5498_3_gram61_run0 : Option (Grid 12) := box5498_3_gram61_run0Rows.map Grid.ofRows
private theorem box5498_3_gram61_run0_eq : (box5498_3_gram60_left.bind (run row5498Orientation.signs 7 0x8032328132618231803183212130)) = box5498_3_gram61_run0 := by decide +kernel

private theorem box5498_3_gram61_run : box5498_3_gram60_left.bind (run row5498Orientation.signs 7 0x8032328132618231803183212130) = box5498_3_gram61_run0 :=
  box5498_3_gram61_run0_eq

def box5498_3_gram61 : Tree 12 := .close 7 0x8032328132618231803183212130
private theorem box5498_3_gram61_checked : box5498_3_gram61.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram60_left = true :=
  Tree.checkToFrom_close_eq box5498_3_gram61_run (by decide +kernel)

private def box5498_3_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram60_right.bind (run row5498Orientation.signs 2 0x83212130))).map Grid.toRows)
private def box5498_3_gram62_run0 : Option (Grid 12) := box5498_3_gram62_run0Rows.map Grid.ofRows
private theorem box5498_3_gram62_run0_eq : (box5498_3_gram60_right.bind (run row5498Orientation.signs 2 0x83212130)) = box5498_3_gram62_run0 := by decide +kernel

private theorem box5498_3_gram62_run : box5498_3_gram60_right.bind (run row5498Orientation.signs 2 0x83212130) = box5498_3_gram62_run0 :=
  box5498_3_gram62_run0_eq

def box5498_3_gram62 : Tree 12 := .close 2 0x83212130
private theorem box5498_3_gram62_checked : box5498_3_gram62.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram60_right = true :=
  Tree.checkToFrom_close_eq box5498_3_gram62_run (by decide +kernel)

def box5498_3_gram60 : Tree 12 := .split 1 0x8132 2 3 (78904284241806) box5498_3_gram61 box5498_3_gram62
private theorem box5498_3_gram60_checked : box5498_3_gram60.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram58_right = true :=
  Tree.checkToFrom_split_eq box5498_3_gram60_run box5498_3_gram60_left_eq box5498_3_gram60_right_eq box5498_3_gram61_checked box5498_3_gram62_checked

def box5498_3_gram58 : Tree 12 := .split 2 0x80628132 3 8 (63937605559042) box5498_3_gram59 box5498_3_gram60
private theorem box5498_3_gram58_checked : box5498_3_gram58.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram57_left = true :=
  Tree.checkToFrom_split_eq box5498_3_gram58_run box5498_3_gram58_left_eq box5498_3_gram58_right_eq box5498_3_gram59_checked box5498_3_gram60_checked

private def box5498_3_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram57_right.bind (run row5498Orientation.signs 7 0x6032324142834381832142858132))).map Grid.toRows)
private def box5498_3_gram63_run0 : Option (Grid 12) := box5498_3_gram63_run0Rows.map Grid.ofRows
private theorem box5498_3_gram63_run0_eq : (box5498_3_gram57_right.bind (run row5498Orientation.signs 7 0x6032324142834381832142858132)) = box5498_3_gram63_run0 := by decide +kernel

private theorem box5498_3_gram63_run : box5498_3_gram57_right.bind (run row5498Orientation.signs 7 0x6032324142834381832142858132) = box5498_3_gram63_run0 :=
  box5498_3_gram63_run0_eq

def box5498_3_gram63 : Tree 12 := .close 7 0x6032324142834381832142858132
private theorem box5498_3_gram63_checked : box5498_3_gram63.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram57_right = true :=
  Tree.checkToFrom_close_eq box5498_3_gram63_run (by decide +kernel)

def box5498_3_gram57 : Tree 12 := .split 0 0x0 2 8 (-63937605559043) box5498_3_gram58 box5498_3_gram63
private theorem box5498_3_gram57_checked : box5498_3_gram57.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram56_left = true :=
  Tree.checkToFrom_split_eq box5498_3_gram57_run box5498_3_gram57_left_eq box5498_3_gram57_right_eq box5498_3_gram58_checked box5498_3_gram63_checked

private theorem box5498_3_gram64_run : box5498_3_gram56_right.bind (run row5498Orientation.signs 0 0x0) = box5498_3_gram56_right :=
  run_from_zero row5498Orientation.signs 0 box5498_3_gram56_right

private def box5498_3_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram56_right 0 0 2 8 (-63937605559043) false).map Grid.toRows)
private def box5498_3_gram64_left : Option (Grid 12) := box5498_3_gram64_leftRows.map Grid.ofRows
private theorem box5498_3_gram64_left_eq : splitChild? row5498Orientation.signs box5498_3_gram56_right 0 0 2 8 (-63937605559043) false = box5498_3_gram64_left := by decide +kernel

private def box5498_3_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram56_right 0 0 2 8 (-63937605559043) true).map Grid.toRows)
private def box5498_3_gram64_right : Option (Grid 12) := box5498_3_gram64_rightRows.map Grid.ofRows
private theorem box5498_3_gram64_right_eq : splitChild? row5498Orientation.signs box5498_3_gram56_right 0 0 2 8 (-63937605559043) true = box5498_3_gram64_right := by decide +kernel

private def box5498_3_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram64_left.bind (run row5498Orientation.signs 3 0x816280628632))).map Grid.toRows)
private def box5498_3_gram65_run0 : Option (Grid 12) := box5498_3_gram65_run0Rows.map Grid.ofRows
private theorem box5498_3_gram65_run0_eq : (box5498_3_gram64_left.bind (run row5498Orientation.signs 3 0x816280628632)) = box5498_3_gram65_run0 := by decide +kernel

private theorem box5498_3_gram65_run : box5498_3_gram64_left.bind (run row5498Orientation.signs 3 0x816280628632) = box5498_3_gram65_run0 :=
  box5498_3_gram65_run0_eq

private def box5498_3_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram65_run0 0 0 3 8 (158156286363844) false).map Grid.toRows)
private def box5498_3_gram65_left : Option (Grid 12) := box5498_3_gram65_leftRows.map Grid.ofRows
private theorem box5498_3_gram65_left_eq : splitChild? row5498Orientation.signs box5498_3_gram65_run0 0 0 3 8 (158156286363844) false = box5498_3_gram65_left := by decide +kernel

private def box5498_3_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram65_run0 0 0 3 8 (158156286363844) true).map Grid.toRows)
private def box5498_3_gram65_right : Option (Grid 12) := box5498_3_gram65_rightRows.map Grid.ofRows
private theorem box5498_3_gram65_right_eq : splitChild? row5498Orientation.signs box5498_3_gram65_run0 0 0 3 8 (158156286363844) true = box5498_3_gram65_right := by decide +kernel

private def box5498_3_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram65_left.bind (run row5498Orientation.signs 8 0x3287728575848132726174802130321032877285758480627261803140314321748086302130421032103287728575848062813272614031432174808630213042103287728575848062748086308062403143218630421080624031432186304210806240314321863042108062403143218630421074838062403143218630421080624031863043817261803171838132))).map Grid.toRows)
private def box5498_3_gram66_run0 : Option (Grid 12) := box5498_3_gram66_run0Rows.map Grid.ofRows
private theorem box5498_3_gram66_run0_eq : (box5498_3_gram65_left.bind (run row5498Orientation.signs 8 0x3287728575848132726174802130321032877285758480627261803140314321748086302130421032103287728575848062813272614031432174808630213042103287728575848062748086308062403143218630421080624031432186304210806240314321863042108062403143218630421074838062403143218630421080624031863043817261803171838132)) = box5498_3_gram66_run0 := by decide +kernel

private def box5498_3_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram66_run0.bind (run row5498Orientation.signs 8 0x32877285758481327261748021303210328772857584806272618031403143217480863021304210321032877285758480628132726140314321748086302130421032877285758480627480863080624031432186304210806240314321863042108062403143218630421080624031432186304210748380624031432186304210))).map Grid.toRows)
private def box5498_3_gram66_run8 : Option (Grid 12) := box5498_3_gram66_run8Rows.map Grid.ofRows
private theorem box5498_3_gram66_run8_eq : (box5498_3_gram66_run0.bind (run row5498Orientation.signs 8 0x32877285758481327261748021303210328772857584806272618031403143217480863021304210321032877285758480628132726140314321748086302130421032877285758480627480863080624031432186304210806240314321863042108062403143218630421080624031432186304210748380624031432186304210)) = box5498_3_gram66_run8 := by decide +kernel

private def box5498_3_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram66_run8.bind (run row5498Orientation.signs 8 0x328772857584813272617480213032103287728575848062726180314031432174808630213042103210328772857584806281327261403143217480863021304210328772857584806274808630806240314321863042108062403143218630421080624031432186304210806240314321))).map Grid.toRows)
private def box5498_3_gram66_run16 : Option (Grid 12) := box5498_3_gram66_run16Rows.map Grid.ofRows
private theorem box5498_3_gram66_run16_eq : (box5498_3_gram66_run8.bind (run row5498Orientation.signs 8 0x328772857584813272617480213032103287728575848062726180314031432174808630213042103210328772857584806281327261403143217480863021304210328772857584806274808630806240314321863042108062403143218630421080624031432186304210806240314321)) = box5498_3_gram66_run16 := by decide +kernel

private def box5498_3_gram66_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram66_run16.bind (run row5498Orientation.signs 8 0x3287728575848132726174802130321032877285758480627261803140314321748086302130421032103287728575848062813272614031432174808630213042103287728575848062748086308062403143218630421080624031432186304210))).map Grid.toRows)
private def box5498_3_gram66_run24 : Option (Grid 12) := box5498_3_gram66_run24Rows.map Grid.ofRows
private theorem box5498_3_gram66_run24_eq : (box5498_3_gram66_run16.bind (run row5498Orientation.signs 8 0x3287728575848132726174802130321032877285758480627261803140314321748086302130421032103287728575848062813272614031432174808630213042103287728575848062748086308062403143218630421080624031432186304210)) = box5498_3_gram66_run24 := by decide +kernel

private def box5498_3_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram66_run24.bind (run row5498Orientation.signs 8 0x32877285758481327261748021303210328772857584806272618031403143217480863021304210321032877285758480628132726140314321748086302130421032877285758480627480863080624031))).map Grid.toRows)
private def box5498_3_gram66_run32 : Option (Grid 12) := box5498_3_gram66_run32Rows.map Grid.ofRows
private theorem box5498_3_gram66_run32_eq : (box5498_3_gram66_run24.bind (run row5498Orientation.signs 8 0x32877285758481327261748021303210328772857584806272618031403143217480863021304210321032877285758480628132726140314321748086302130421032877285758480627480863080624031)) = box5498_3_gram66_run32 := by decide +kernel

private def box5498_3_gram66_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram66_run32.bind (run row5498Orientation.signs 8 0x328772857584813272617480213032103287728575848062726180314031432174808630213042103210328772857584806281327261403143217480863021304210))).map Grid.toRows)
private def box5498_3_gram66_run40 : Option (Grid 12) := box5498_3_gram66_run40Rows.map Grid.ofRows
private theorem box5498_3_gram66_run40_eq : (box5498_3_gram66_run32.bind (run row5498Orientation.signs 8 0x328772857584813272617480213032103287728575848062726180314031432174808630213042103210328772857584806281327261403143217480863021304210)) = box5498_3_gram66_run40 := by decide +kernel

private def box5498_3_gram66_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram66_run40.bind (run row5498Orientation.signs 8 0x3287728575848132726174802130321032877285758480627261803140314321748086302130421032103287728575848062))).map Grid.toRows)
private def box5498_3_gram66_run48 : Option (Grid 12) := box5498_3_gram66_run48Rows.map Grid.ofRows
private theorem box5498_3_gram66_run48_eq : (box5498_3_gram66_run40.bind (run row5498Orientation.signs 8 0x3287728575848132726174802130321032877285758480627261803140314321748086302130421032103287728575848062)) = box5498_3_gram66_run48 := by decide +kernel

private def box5498_3_gram66_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram66_run48.bind (run row5498Orientation.signs 8 0x32877285758481327261748021303210328772857584806272618031403143217480))).map Grid.toRows)
private def box5498_3_gram66_run56 : Option (Grid 12) := box5498_3_gram66_run56Rows.map Grid.ofRows
private theorem box5498_3_gram66_run56_eq : (box5498_3_gram66_run48.bind (run row5498Orientation.signs 8 0x32877285758481327261748021303210328772857584806272618031403143217480)) = box5498_3_gram66_run56 := by decide +kernel

private def box5498_3_gram66_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram66_run56.bind (run row5498Orientation.signs 8 0x328772857584813272617480213032103287))).map Grid.toRows)
private def box5498_3_gram66_run64 : Option (Grid 12) := box5498_3_gram66_run64Rows.map Grid.ofRows
private theorem box5498_3_gram66_run64_eq : (box5498_3_gram66_run56.bind (run row5498Orientation.signs 8 0x328772857584813272617480213032103287)) = box5498_3_gram66_run64 := by decide +kernel

private def box5498_3_gram66_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram66_run64.bind (run row5498Orientation.signs 1 0x3287))).map Grid.toRows)
private def box5498_3_gram66_run72 : Option (Grid 12) := box5498_3_gram66_run72Rows.map Grid.ofRows
private theorem box5498_3_gram66_run72_eq : (box5498_3_gram66_run64.bind (run row5498Orientation.signs 1 0x3287)) = box5498_3_gram66_run72 := by decide +kernel

private theorem box5498_3_gram66_run : box5498_3_gram65_left.bind (run row5498Orientation.signs 73 0x3287728575848132726174802130321032877285758480627261803140314321748086302130421032103287728575848062813272614031432174808630213042103287728575848062748086308062403143218630421080624031432186304210806240314321863042108062403143218630421074838062403143218630421080624031863043817261803171838132) = box5498_3_gram66_run72 :=
  run_from_eq row5498Orientation.signs 8 65 0x3287728575848132726174802130321032877285758480627261803140314321748086302130421032103287728575848062813272614031432174808630213042103287728575848062748086308062403143218630421080624031432186304210806240314321863042108062403143218630421074838062403143218630421080624031863043817261803171838132 box5498_3_gram66_run0_eq (run_from_eq row5498Orientation.signs 8 57 0x32877285758481327261748021303210328772857584806272618031403143217480863021304210321032877285758480628132726140314321748086302130421032877285758480627480863080624031432186304210806240314321863042108062403143218630421080624031432186304210748380624031432186304210 box5498_3_gram66_run8_eq (run_from_eq row5498Orientation.signs 8 49 0x328772857584813272617480213032103287728575848062726180314031432174808630213042103210328772857584806281327261403143217480863021304210328772857584806274808630806240314321863042108062403143218630421080624031432186304210806240314321 box5498_3_gram66_run16_eq (run_from_eq row5498Orientation.signs 8 41 0x3287728575848132726174802130321032877285758480627261803140314321748086302130421032103287728575848062813272614031432174808630213042103287728575848062748086308062403143218630421080624031432186304210 box5498_3_gram66_run24_eq (run_from_eq row5498Orientation.signs 8 33 0x32877285758481327261748021303210328772857584806272618031403143217480863021304210321032877285758480628132726140314321748086302130421032877285758480627480863080624031 box5498_3_gram66_run32_eq (run_from_eq row5498Orientation.signs 8 25 0x328772857584813272617480213032103287728575848062726180314031432174808630213042103210328772857584806281327261403143217480863021304210 box5498_3_gram66_run40_eq (run_from_eq row5498Orientation.signs 8 17 0x3287728575848132726174802130321032877285758480627261803140314321748086302130421032103287728575848062 box5498_3_gram66_run48_eq (run_from_eq row5498Orientation.signs 8 9 0x32877285758481327261748021303210328772857584806272618031403143217480 box5498_3_gram66_run56_eq (run_from_eq row5498Orientation.signs 8 1 0x328772857584813272617480213032103287 box5498_3_gram66_run64_eq (box5498_3_gram66_run72_eq)))))))))

private def box5498_3_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram66_run72 0 0 2 3 (85943518690174) false).map Grid.toRows)
private def box5498_3_gram66_left : Option (Grid 12) := box5498_3_gram66_leftRows.map Grid.ofRows
private theorem box5498_3_gram66_left_eq : splitChild? row5498Orientation.signs box5498_3_gram66_run72 0 0 2 3 (85943518690174) false = box5498_3_gram66_left := by decide +kernel

private def box5498_3_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_3_gram66_run72 0 0 2 3 (85943518690174) true).map Grid.toRows)
private def box5498_3_gram66_right : Option (Grid 12) := box5498_3_gram66_rightRows.map Grid.ofRows
private theorem box5498_3_gram66_right_eq : splitChild? row5498Orientation.signs box5498_3_gram66_run72 0 0 2 3 (85943518690174) true = box5498_3_gram66_right := by decide +kernel

private def box5498_3_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram66_left.bind (run row5498Orientation.signs 4 0x8132823183212130))).map Grid.toRows)
private def box5498_3_gram67_run0 : Option (Grid 12) := box5498_3_gram67_run0Rows.map Grid.ofRows
private theorem box5498_3_gram67_run0_eq : (box5498_3_gram66_left.bind (run row5498Orientation.signs 4 0x8132823183212130)) = box5498_3_gram67_run0 := by decide +kernel

private theorem box5498_3_gram67_run : box5498_3_gram66_left.bind (run row5498Orientation.signs 4 0x8132823183212130) = box5498_3_gram67_run0 :=
  box5498_3_gram67_run0_eq

def box5498_3_gram67 : Tree 12 := .close 4 0x8132823183212130
private theorem box5498_3_gram67_checked : box5498_3_gram67.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram66_left = true :=
  Tree.checkToFrom_close_eq box5498_3_gram67_run (by decide +kernel)

private def box5498_3_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram66_right.bind (run row5498Orientation.signs 8 0x318283628162863282318621832121303210))).map Grid.toRows)
private def box5498_3_gram68_run0 : Option (Grid 12) := box5498_3_gram68_run0Rows.map Grid.ofRows
private theorem box5498_3_gram68_run0_eq : (box5498_3_gram66_right.bind (run row5498Orientation.signs 8 0x318283628162863282318621832121303210)) = box5498_3_gram68_run0 := by decide +kernel

private def box5498_3_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram68_run0.bind (run row5498Orientation.signs 1 0x3182))).map Grid.toRows)
private def box5498_3_gram68_run8 : Option (Grid 12) := box5498_3_gram68_run8Rows.map Grid.ofRows
private theorem box5498_3_gram68_run8_eq : (box5498_3_gram68_run0.bind (run row5498Orientation.signs 1 0x3182)) = box5498_3_gram68_run8 := by decide +kernel

private theorem box5498_3_gram68_run : box5498_3_gram66_right.bind (run row5498Orientation.signs 9 0x318283628162863282318621832121303210) = box5498_3_gram68_run8 :=
  run_from_eq row5498Orientation.signs 8 1 0x318283628162863282318621832121303210 box5498_3_gram68_run0_eq (box5498_3_gram68_run8_eq)

def box5498_3_gram68 : Tree 12 := .close 9 0x318283628162863282318621832121303210
private theorem box5498_3_gram68_checked : box5498_3_gram68.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram66_right = true :=
  Tree.checkToFrom_close_eq box5498_3_gram68_run (by decide +kernel)

def box5498_3_gram66 : Tree 12 := .split 73 0x3287728575848132726174802130321032877285758480627261803140314321748086302130421032103287728575848062813272614031432174808630213042103287728575848062748086308062403143218630421080624031432186304210806240314321863042108062403143218630421074838062403143218630421080624031863043817261803171838132 2 3 (85943518690174) box5498_3_gram67 box5498_3_gram68
private theorem box5498_3_gram66_checked : box5498_3_gram66.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram65_left = true :=
  Tree.checkToFrom_split_eq box5498_3_gram66_run box5498_3_gram66_left_eq box5498_3_gram66_right_eq box5498_3_gram67_checked box5498_3_gram68_checked

private def box5498_3_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram65_right.bind (run row5498Orientation.signs 8 0x60323241421042b84387b286b4737481438186314031b3874387718381628631))).map Grid.toRows)
private def box5498_3_gram69_run0 : Option (Grid 12) := box5498_3_gram69_run0Rows.map Grid.ofRows
private theorem box5498_3_gram69_run0_eq : (box5498_3_gram65_right.bind (run row5498Orientation.signs 8 0x60323241421042b84387b286b4737481438186314031b3874387718381628631)) = box5498_3_gram69_run0 := by decide +kernel

private def box5498_3_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram69_run0.bind (run row5498Orientation.signs 8 0x60323241421042b84387b286b4737481))).map Grid.toRows)
private def box5498_3_gram69_run8 : Option (Grid 12) := box5498_3_gram69_run8Rows.map Grid.ofRows
private theorem box5498_3_gram69_run8_eq : (box5498_3_gram69_run0.bind (run row5498Orientation.signs 8 0x60323241421042b84387b286b4737481)) = box5498_3_gram69_run8 := by decide +kernel

private theorem box5498_3_gram69_run : box5498_3_gram65_right.bind (run row5498Orientation.signs 16 0x60323241421042b84387b286b4737481438186314031b3874387718381628631) = box5498_3_gram69_run8 :=
  run_from_eq row5498Orientation.signs 8 8 0x60323241421042b84387b286b4737481438186314031b3874387718381628631 box5498_3_gram69_run0_eq (box5498_3_gram69_run8_eq)

def box5498_3_gram69 : Tree 12 := .close 16 0x60323241421042b84387b286b4737481438186314031b3874387718381628631
private theorem box5498_3_gram69_checked : box5498_3_gram69.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram65_right = true :=
  Tree.checkToFrom_close_eq box5498_3_gram69_run (by decide +kernel)

def box5498_3_gram65 : Tree 12 := .split 3 0x816280628632 3 8 (158156286363844) box5498_3_gram66 box5498_3_gram69
private theorem box5498_3_gram65_checked : box5498_3_gram65.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram64_left = true :=
  Tree.checkToFrom_split_eq box5498_3_gram65_run box5498_3_gram65_left_eq box5498_3_gram65_right_eq box5498_3_gram66_checked box5498_3_gram69_checked

private def box5498_3_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_3_gram64_right.bind (run row5498Orientation.signs 8 0x32103286218383218362816286328621))).map Grid.toRows)
private def box5498_3_gram70_run0 : Option (Grid 12) := box5498_3_gram70_run0Rows.map Grid.ofRows
private theorem box5498_3_gram70_run0_eq : (box5498_3_gram64_right.bind (run row5498Orientation.signs 8 0x32103286218383218362816286328621)) = box5498_3_gram70_run0 := by decide +kernel

private theorem box5498_3_gram70_run : box5498_3_gram64_right.bind (run row5498Orientation.signs 8 0x32103286218383218362816286328621) = box5498_3_gram70_run0 :=
  box5498_3_gram70_run0_eq

def box5498_3_gram70 : Tree 12 := .close 8 0x32103286218383218362816286328621
private theorem box5498_3_gram70_checked : box5498_3_gram70.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram64_right = true :=
  Tree.checkToFrom_close_eq box5498_3_gram70_run (by decide +kernel)

def box5498_3_gram64 : Tree 12 := .split 0 0x0 2 8 (-63937605559043) box5498_3_gram65 box5498_3_gram70
private theorem box5498_3_gram64_checked : box5498_3_gram64.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram56_right = true :=
  Tree.checkToFrom_split_eq box5498_3_gram64_run box5498_3_gram64_left_eq box5498_3_gram64_right_eq box5498_3_gram65_checked box5498_3_gram70_checked

def box5498_3_gram56 : Tree 12 := .split 18 0x603232102130321072633261213032103261213032103261213032104285326121303210 3 8 (111046945961443) box5498_3_gram57 box5498_3_gram64
private theorem box5498_3_gram56_checked : box5498_3_gram56.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box5498_3_gram56_run box5498_3_gram56_left_eq box5498_3_gram56_right_eq box5498_3_gram57_checked box5498_3_gram64_checked

def box5498_3_gram0 : Tree 12 := .split 21 0x21303210b163716332612130321076b3326121303210b37676b32130b37675a476b33261403121303210 2 8 (-111046945961444) box5498_3_gram1 box5498_3_gram56
private theorem box5498_3_gram0_checked : box5498_3_gram0.checkToFrom row5498Orientation.signs (fun _ => false) box5498_3_start = true :=
  Tree.checkToFrom_split_eq box5498_3_gram0_run box5498_3_gram0_left_eq box5498_3_gram0_right_eq box5498_3_gram1_checked box5498_3_gram56_checked

def box5498_3 : CoherenceTree 12 := .box box5498_3_gram0

theorem box5498_3_checked : box5498_3.withAngles row5498Pattern row5498Orientation.signs row5498Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5498Pattern) (s := row5498Orientation.signs) (cuts := row5498Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box5498_3_gram0)
    box5498_3_start_eq box5498_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
