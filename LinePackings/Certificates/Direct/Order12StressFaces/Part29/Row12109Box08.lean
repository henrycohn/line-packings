module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12109 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12109_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12109Pattern row12109Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box12109_8_start : Option (Grid 12) := box12109_8_startRows.map Grid.ofRows
private theorem box12109_8_start_eq : (some (angleStart row12109Pattern row12109Cuts (206743370393976, 207112806300908))) = box12109_8_start := by decide +kernel

private def box12109_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_8_start.bind (run row12109Orientation.signs 6 0x3210213032102130917475a3))).map Grid.toRows)
private def box12109_8_gram0_run0 : Option (Grid 12) := box12109_8_gram0_run0Rows.map Grid.ofRows
private theorem box12109_8_gram0_run0_eq : (box12109_8_start.bind (run row12109Orientation.signs 6 0x3210213032102130917475a3)) = box12109_8_gram0_run0 := by decide +kernel

private theorem box12109_8_gram0_run : box12109_8_start.bind (run row12109Orientation.signs 6 0x3210213032102130917475a3) = box12109_8_gram0_run0 :=
  box12109_8_gram0_run0_eq

private def box12109_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_8_gram0_run0 0 0 2 8 (-114671920349500) false).map Grid.toRows)
private def box12109_8_gram0_left : Option (Grid 12) := box12109_8_gram0_leftRows.map Grid.ofRows
private theorem box12109_8_gram0_left_eq : splitChild? row12109Orientation.signs box12109_8_gram0_run0 0 0 2 8 (-114671920349500) false = box12109_8_gram0_left := by decide +kernel

private def box12109_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_8_gram0_run0 0 0 2 8 (-114671920349500) true).map Grid.toRows)
private def box12109_8_gram0_right : Option (Grid 12) := box12109_8_gram0_rightRows.map Grid.ofRows
private theorem box12109_8_gram0_right_eq : splitChild? row12109Orientation.signs box12109_8_gram0_run0 0 0 2 8 (-114671920349500) true = box12109_8_gram0_right := by decide +kernel

private def box12109_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_8_gram0_left.bind (run row12109Orientation.signs 3 0x72b6b2853280))).map Grid.toRows)
private def box12109_8_gram1_run0 : Option (Grid 12) := box12109_8_gram1_run0Rows.map Grid.ofRows
private theorem box12109_8_gram1_run0_eq : (box12109_8_gram0_left.bind (run row12109Orientation.signs 3 0x72b6b2853280)) = box12109_8_gram1_run0 := by decide +kernel

private theorem box12109_8_gram1_run : box12109_8_gram0_left.bind (run row12109Orientation.signs 3 0x72b6b2853280) = box12109_8_gram1_run0 :=
  box12109_8_gram1_run0_eq

private def box12109_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_8_gram1_run0 0 0 2 3 (78075184483161) false).map Grid.toRows)
private def box12109_8_gram1_left : Option (Grid 12) := box12109_8_gram1_leftRows.map Grid.ofRows
private theorem box12109_8_gram1_left_eq : splitChild? row12109Orientation.signs box12109_8_gram1_run0 0 0 2 3 (78075184483161) false = box12109_8_gram1_left := by decide +kernel

private def box12109_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_8_gram1_run0 0 0 2 3 (78075184483161) true).map Grid.toRows)
private def box12109_8_gram1_right : Option (Grid 12) := box12109_8_gram1_rightRows.map Grid.ofRows
private theorem box12109_8_gram1_right_eq : splitChild? row12109Orientation.signs box12109_8_gram1_run0 0 0 2 3 (78075184483161) true = box12109_8_gram1_right := by decide +kernel

private def box12109_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_8_gram1_left.bind (run row12109Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12109_8_gram2_run0 : Option (Grid 12) := box12109_8_gram2_run0Rows.map Grid.ofRows
private theorem box12109_8_gram2_run0_eq : (box12109_8_gram1_left.bind (run row12109Orientation.signs 1 0x7283)) = box12109_8_gram2_run0 := by decide +kernel

private theorem box12109_8_gram2_run : box12109_8_gram1_left.bind (run row12109Orientation.signs 1 0x7283) = box12109_8_gram2_run0 :=
  box12109_8_gram2_run0_eq

private def box12109_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_8_gram2_run0 0 0 2 8 (-160892363325204) false).map Grid.toRows)
private def box12109_8_gram2_left : Option (Grid 12) := box12109_8_gram2_leftRows.map Grid.ofRows
private theorem box12109_8_gram2_left_eq : splitChild? row12109Orientation.signs box12109_8_gram2_run0 0 0 2 8 (-160892363325204) false = box12109_8_gram2_left := by decide +kernel

private def box12109_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_8_gram2_run0 0 0 2 8 (-160892363325204) true).map Grid.toRows)
private def box12109_8_gram2_right : Option (Grid 12) := box12109_8_gram2_rightRows.map Grid.ofRows
private theorem box12109_8_gram2_right_eq : splitChild? row12109Orientation.signs box12109_8_gram2_run0 0 0 2 8 (-160892363325204) true = box12109_8_gram2_right := by decide +kernel

private def box12109_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_8_gram2_left.bind (run row12109Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12109_8_gram3_run0 : Option (Grid 12) := box12109_8_gram3_run0Rows.map Grid.ofRows
private theorem box12109_8_gram3_run0_eq : (box12109_8_gram2_left.bind (run row12109Orientation.signs 1 0x7283)) = box12109_8_gram3_run0 := by decide +kernel

private theorem box12109_8_gram3_run : box12109_8_gram2_left.bind (run row12109Orientation.signs 1 0x7283) = box12109_8_gram3_run0 :=
  box12109_8_gram3_run0_eq

private def box12109_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_8_gram3_run0 0 0 2 3 (48072044681691) false).map Grid.toRows)
private def box12109_8_gram3_left : Option (Grid 12) := box12109_8_gram3_leftRows.map Grid.ofRows
private theorem box12109_8_gram3_left_eq : splitChild? row12109Orientation.signs box12109_8_gram3_run0 0 0 2 3 (48072044681691) false = box12109_8_gram3_left := by decide +kernel

private def box12109_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_8_gram3_run0 0 0 2 3 (48072044681691) true).map Grid.toRows)
private def box12109_8_gram3_right : Option (Grid 12) := box12109_8_gram3_rightRows.map Grid.ofRows
private theorem box12109_8_gram3_right_eq : splitChild? row12109Orientation.signs box12109_8_gram3_run0 0 0 2 3 (48072044681691) true = box12109_8_gram3_right := by decide +kernel

private def box12109_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_8_gram3_left.bind (run row12109Orientation.signs 6 0x4297b2767283a25392712130))).map Grid.toRows)
private def box12109_8_gram4_run0 : Option (Grid 12) := box12109_8_gram4_run0Rows.map Grid.ofRows
private theorem box12109_8_gram4_run0_eq : (box12109_8_gram3_left.bind (run row12109Orientation.signs 6 0x4297b2767283a25392712130)) = box12109_8_gram4_run0 := by decide +kernel

private theorem box12109_8_gram4_run : box12109_8_gram3_left.bind (run row12109Orientation.signs 6 0x4297b2767283a25392712130) = box12109_8_gram4_run0 :=
  box12109_8_gram4_run0_eq

private def box12109_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_8_gram4_run0 0 0 2 8 (-184002584813056) false).map Grid.toRows)
private def box12109_8_gram4_left : Option (Grid 12) := box12109_8_gram4_leftRows.map Grid.ofRows
private theorem box12109_8_gram4_left_eq : splitChild? row12109Orientation.signs box12109_8_gram4_run0 0 0 2 8 (-184002584813056) false = box12109_8_gram4_left := by decide +kernel

private def box12109_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_8_gram4_run0 0 0 2 8 (-184002584813056) true).map Grid.toRows)
private def box12109_8_gram4_right : Option (Grid 12) := box12109_8_gram4_rightRows.map Grid.ofRows
private theorem box12109_8_gram4_right_eq : splitChild? row12109Orientation.signs box12109_8_gram4_run0 0 0 2 8 (-184002584813056) true = box12109_8_gram4_right := by decide +kernel

private def box12109_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_8_gram4_left.bind (run row12109Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12109_8_gram5_run0 : Option (Grid 12) := box12109_8_gram5_run0Rows.map Grid.ofRows
private theorem box12109_8_gram5_run0_eq : (box12109_8_gram4_left.bind (run row12109Orientation.signs 1 0x8120)) = box12109_8_gram5_run0 := by decide +kernel

private theorem box12109_8_gram5_run : box12109_8_gram4_left.bind (run row12109Orientation.signs 1 0x8120) = box12109_8_gram5_run0 :=
  box12109_8_gram5_run0_eq

def box12109_8_gram5 : Tree 12 := .close 1 0x8120
private theorem box12109_8_gram5_checked : box12109_8_gram5.checkToFrom row12109Orientation.signs (fun _ => false) box12109_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box12109_8_gram5_run (by decide +kernel)

private def box12109_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_8_gram4_right.bind (run row12109Orientation.signs 32 0x92b6b9719271b120b1a9a9b72197b29691a4a194b962a1329271a941a9b72197b296b1a491a4a194a253b962a1329271a9b7219791a4a372b962a1329271a9b7b276a25376b2b4a2a3729172b96292714271219792b672b6b285b082))).map Grid.toRows)
private def box12109_8_gram6_run0 : Option (Grid 12) := box12109_8_gram6_run0Rows.map Grid.ofRows
private theorem box12109_8_gram6_run0_eq : (box12109_8_gram4_right.bind (run row12109Orientation.signs 32 0x92b6b9719271b120b1a9a9b72197b29691a4a194b962a1329271a941a9b72197b296b1a491a4a194a253b962a1329271a9b7219791a4a372b962a1329271a9b7b276a25376b2b4a2a3729172b96292714271219792b672b6b285b082)) = box12109_8_gram6_run0 := by decide +kernel

private def box12109_8_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_8_gram6_run0.bind (run row12109Orientation.signs 14 0x92b6b9719271b120b1a9a9b72197b29691a4a194b962a1329271a941))).map Grid.toRows)
private def box12109_8_gram6_run32 : Option (Grid 12) := box12109_8_gram6_run32Rows.map Grid.ofRows
private theorem box12109_8_gram6_run32_eq : (box12109_8_gram6_run0.bind (run row12109Orientation.signs 14 0x92b6b9719271b120b1a9a9b72197b29691a4a194b962a1329271a941)) = box12109_8_gram6_run32 := by decide +kernel

private theorem box12109_8_gram6_run : box12109_8_gram4_right.bind (run row12109Orientation.signs 46 0x92b6b9719271b120b1a9a9b72197b29691a4a194b962a1329271a941a9b72197b296b1a491a4a194a253b962a1329271a9b7219791a4a372b962a1329271a9b7b276a25376b2b4a2a3729172b96292714271219792b672b6b285b082) = box12109_8_gram6_run32 :=
  run_from_eq row12109Orientation.signs 32 14 0x92b6b9719271b120b1a9a9b72197b29691a4a194b962a1329271a941a9b72197b296b1a491a4a194a253b962a1329271a9b7219791a4a372b962a1329271a9b7b276a25376b2b4a2a3729172b96292714271219792b672b6b285b082 box12109_8_gram6_run0_eq (box12109_8_gram6_run32_eq)

def box12109_8_gram6 : Tree 12 := .close 46 0x92b6b9719271b120b1a9a9b72197b29691a4a194b962a1329271a941a9b72197b296b1a491a4a194a253b962a1329271a9b7219791a4a372b962a1329271a9b7b276a25376b2b4a2a3729172b96292714271219792b672b6b285b082
private theorem box12109_8_gram6_checked : box12109_8_gram6.checkToFrom row12109Orientation.signs (fun _ => false) box12109_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box12109_8_gram6_run (by decide +kernel)

def box12109_8_gram4 : Tree 12 := .split 6 0x4297b2767283a25392712130 2 8 (-184002584813056) box12109_8_gram5 box12109_8_gram6
private theorem box12109_8_gram4_checked : box12109_8_gram4.checkToFrom row12109Orientation.signs (fun _ => false) box12109_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box12109_8_gram4_run box12109_8_gram4_left_eq box12109_8_gram4_right_eq box12109_8_gram5_checked box12109_8_gram6_checked

private def box12109_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_8_gram3_right.bind (run row12109Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12109_8_gram7_run0 : Option (Grid 12) := box12109_8_gram7_run0Rows.map Grid.ofRows
private theorem box12109_8_gram7_run0_eq : (box12109_8_gram3_right.bind (run row12109Orientation.signs 1 0x8032)) = box12109_8_gram7_run0 := by decide +kernel

private theorem box12109_8_gram7_run : box12109_8_gram3_right.bind (run row12109Orientation.signs 1 0x8032) = box12109_8_gram7_run0 :=
  box12109_8_gram7_run0_eq

def box12109_8_gram7 : Tree 12 := .close 1 0x8032
private theorem box12109_8_gram7_checked : box12109_8_gram7.checkToFrom row12109Orientation.signs (fun _ => false) box12109_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box12109_8_gram7_run (by decide +kernel)

def box12109_8_gram3 : Tree 12 := .split 1 0x7283 2 3 (48072044681691) box12109_8_gram4 box12109_8_gram7
private theorem box12109_8_gram3_checked : box12109_8_gram3.checkToFrom row12109Orientation.signs (fun _ => false) box12109_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box12109_8_gram3_run box12109_8_gram3_left_eq box12109_8_gram3_right_eq box12109_8_gram4_checked box12109_8_gram7_checked

private def box12109_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_8_gram2_right.bind (run row12109Orientation.signs 3 0x92b672b6b285))).map Grid.toRows)
private def box12109_8_gram8_run0 : Option (Grid 12) := box12109_8_gram8_run0Rows.map Grid.ofRows
private theorem box12109_8_gram8_run0_eq : (box12109_8_gram2_right.bind (run row12109Orientation.signs 3 0x92b672b6b285)) = box12109_8_gram8_run0 := by decide +kernel

private theorem box12109_8_gram8_run : box12109_8_gram2_right.bind (run row12109Orientation.signs 3 0x92b672b6b285) = box12109_8_gram8_run0 :=
  box12109_8_gram8_run0_eq

private def box12109_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_8_gram8_run0 0 0 2 3 (50153109440626) false).map Grid.toRows)
private def box12109_8_gram8_left : Option (Grid 12) := box12109_8_gram8_leftRows.map Grid.ofRows
private theorem box12109_8_gram8_left_eq : splitChild? row12109Orientation.signs box12109_8_gram8_run0 0 0 2 3 (50153109440626) false = box12109_8_gram8_left := by decide +kernel

private def box12109_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_8_gram8_run0 0 0 2 3 (50153109440626) true).map Grid.toRows)
private def box12109_8_gram8_right : Option (Grid 12) := box12109_8_gram8_rightRows.map Grid.ofRows
private theorem box12109_8_gram8_right_eq : splitChild? row12109Orientation.signs box12109_8_gram8_run0 0 0 2 3 (50153109440626) true = box12109_8_gram8_right := by decide +kernel

private def box12109_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_8_gram8_left.bind (run row12109Orientation.signs 4 0x92717283a2532130))).map Grid.toRows)
private def box12109_8_gram9_run0 : Option (Grid 12) := box12109_8_gram9_run0Rows.map Grid.ofRows
private theorem box12109_8_gram9_run0_eq : (box12109_8_gram8_left.bind (run row12109Orientation.signs 4 0x92717283a2532130)) = box12109_8_gram9_run0 := by decide +kernel

private theorem box12109_8_gram9_run : box12109_8_gram8_left.bind (run row12109Orientation.signs 4 0x92717283a2532130) = box12109_8_gram9_run0 :=
  box12109_8_gram9_run0_eq

private def box12109_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_8_gram9_run0 0 0 2 8 (-137782141837352) false).map Grid.toRows)
private def box12109_8_gram9_left : Option (Grid 12) := box12109_8_gram9_leftRows.map Grid.ofRows
private theorem box12109_8_gram9_left_eq : splitChild? row12109Orientation.signs box12109_8_gram9_run0 0 0 2 8 (-137782141837352) false = box12109_8_gram9_left := by decide +kernel

private def box12109_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_8_gram9_run0 0 0 2 8 (-137782141837352) true).map Grid.toRows)
private def box12109_8_gram9_right : Option (Grid 12) := box12109_8_gram9_rightRows.map Grid.ofRows
private theorem box12109_8_gram9_right_eq : splitChild? row12109Orientation.signs box12109_8_gram9_run0 0 0 2 8 (-137782141837352) true = box12109_8_gram9_right := by decide +kernel

private def box12109_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_8_gram9_left.bind (run row12109Orientation.signs 32 0x72b17291b120b197219792b6b296b9a4b1a491a4a194b4a29172b96292714271a9b7b296728591a4b962a132927175b995b8a9b74297b2969172b962b0329271219792b672b6b28572839582))).map Grid.toRows)
private def box12109_8_gram10_run0 : Option (Grid 12) := box12109_8_gram10_run0Rows.map Grid.ofRows
private theorem box12109_8_gram10_run0_eq : (box12109_8_gram9_left.bind (run row12109Orientation.signs 32 0x72b17291b120b197219792b6b296b9a4b1a491a4a194b4a29172b96292714271a9b7b296728591a4b962a132927175b995b8a9b74297b2969172b962b0329271219792b672b6b28572839582)) = box12109_8_gram10_run0 := by decide +kernel

private def box12109_8_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_8_gram10_run0.bind (run row12109Orientation.signs 6 0x72b17291b120b197219792b6))).map Grid.toRows)
private def box12109_8_gram10_run32 : Option (Grid 12) := box12109_8_gram10_run32Rows.map Grid.ofRows
private theorem box12109_8_gram10_run32_eq : (box12109_8_gram10_run0.bind (run row12109Orientation.signs 6 0x72b17291b120b197219792b6)) = box12109_8_gram10_run32 := by decide +kernel

private theorem box12109_8_gram10_run : box12109_8_gram9_left.bind (run row12109Orientation.signs 38 0x72b17291b120b197219792b6b296b9a4b1a491a4a194b4a29172b96292714271a9b7b296728591a4b962a132927175b995b8a9b74297b2969172b962b0329271219792b672b6b28572839582) = box12109_8_gram10_run32 :=
  run_from_eq row12109Orientation.signs 32 6 0x72b17291b120b197219792b6b296b9a4b1a491a4a194b4a29172b96292714271a9b7b296728591a4b962a132927175b995b8a9b74297b2969172b962b0329271219792b672b6b28572839582 box12109_8_gram10_run0_eq (box12109_8_gram10_run32_eq)

def box12109_8_gram10 : Tree 12 := .close 38 0x72b17291b120b197219792b6b296b9a4b1a491a4a194b4a29172b96292714271a9b7b296728591a4b962a132927175b995b8a9b74297b2969172b962b0329271219792b672b6b28572839582
private theorem box12109_8_gram10_checked : box12109_8_gram10.checkToFrom row12109Orientation.signs (fun _ => false) box12109_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box12109_8_gram10_run (by decide +kernel)

private def box12109_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_8_gram9_right.bind (run row12109Orientation.signs 3 0x42a742977283))).map Grid.toRows)
private def box12109_8_gram11_run0 : Option (Grid 12) := box12109_8_gram11_run0Rows.map Grid.ofRows
private theorem box12109_8_gram11_run0_eq : (box12109_8_gram9_right.bind (run row12109Orientation.signs 3 0x42a742977283)) = box12109_8_gram11_run0 := by decide +kernel

private theorem box12109_8_gram11_run : box12109_8_gram9_right.bind (run row12109Orientation.signs 3 0x42a742977283) = box12109_8_gram11_run0 :=
  box12109_8_gram11_run0_eq

private def box12109_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_8_gram11_run0 0 0 2 3 (36192071919359) false).map Grid.toRows)
private def box12109_8_gram11_left : Option (Grid 12) := box12109_8_gram11_leftRows.map Grid.ofRows
private theorem box12109_8_gram11_left_eq : splitChild? row12109Orientation.signs box12109_8_gram11_run0 0 0 2 3 (36192071919359) false = box12109_8_gram11_left := by decide +kernel

private def box12109_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_8_gram11_run0 0 0 2 3 (36192071919359) true).map Grid.toRows)
private def box12109_8_gram11_right : Option (Grid 12) := box12109_8_gram11_rightRows.map Grid.ofRows
private theorem box12109_8_gram11_right_eq : splitChild? row12109Orientation.signs box12109_8_gram11_run0 0 0 2 3 (36192071919359) true = box12109_8_gram11_right := by decide +kernel

private def box12109_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_8_gram11_left.bind (run row12109Orientation.signs 24 0x724374324310429664824031431084a74372a8324271403142a764977283a25374a243a2869253824372927142712130))).map Grid.toRows)
private def box12109_8_gram12_run0 : Option (Grid 12) := box12109_8_gram12_run0Rows.map Grid.ofRows
private theorem box12109_8_gram12_run0_eq : (box12109_8_gram11_left.bind (run row12109Orientation.signs 24 0x724374324310429664824031431084a74372a8324271403142a764977283a25374a243a2869253824372927142712130)) = box12109_8_gram12_run0 := by decide +kernel

private theorem box12109_8_gram12_run : box12109_8_gram11_left.bind (run row12109Orientation.signs 24 0x724374324310429664824031431084a74372a8324271403142a764977283a25374a243a2869253824372927142712130) = box12109_8_gram12_run0 :=
  box12109_8_gram12_run0_eq

def box12109_8_gram12 : Tree 12 := .close 24 0x724374324310429664824031431084a74372a8324271403142a764977283a25374a243a2869253824372927142712130
private theorem box12109_8_gram12_checked : box12109_8_gram12.checkToFrom row12109Orientation.signs (fun _ => false) box12109_8_gram11_left = true :=
  Tree.checkToFrom_close_eq box12109_8_gram12_run (by decide +kernel)

private def box12109_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_8_gram11_right.bind (run row12109Orientation.signs 12 0x743272917241432142a772a4917443a27132729142712130))).map Grid.toRows)
private def box12109_8_gram13_run0 : Option (Grid 12) := box12109_8_gram13_run0Rows.map Grid.ofRows
private theorem box12109_8_gram13_run0_eq : (box12109_8_gram11_right.bind (run row12109Orientation.signs 12 0x743272917241432142a772a4917443a27132729142712130)) = box12109_8_gram13_run0 := by decide +kernel

private theorem box12109_8_gram13_run : box12109_8_gram11_right.bind (run row12109Orientation.signs 12 0x743272917241432142a772a4917443a27132729142712130) = box12109_8_gram13_run0 :=
  box12109_8_gram13_run0_eq

def box12109_8_gram13 : Tree 12 := .close 12 0x743272917241432142a772a4917443a27132729142712130
private theorem box12109_8_gram13_checked : box12109_8_gram13.checkToFrom row12109Orientation.signs (fun _ => false) box12109_8_gram11_right = true :=
  Tree.checkToFrom_close_eq box12109_8_gram13_run (by decide +kernel)

def box12109_8_gram11 : Tree 12 := .split 3 0x42a742977283 2 3 (36192071919359) box12109_8_gram12 box12109_8_gram13
private theorem box12109_8_gram11_checked : box12109_8_gram11.checkToFrom row12109Orientation.signs (fun _ => false) box12109_8_gram9_right = true :=
  Tree.checkToFrom_split_eq box12109_8_gram11_run box12109_8_gram11_left_eq box12109_8_gram11_right_eq box12109_8_gram12_checked box12109_8_gram13_checked

def box12109_8_gram9 : Tree 12 := .split 4 0x92717283a2532130 2 8 (-137782141837352) box12109_8_gram10 box12109_8_gram11
private theorem box12109_8_gram9_checked : box12109_8_gram9.checkToFrom row12109Orientation.signs (fun _ => false) box12109_8_gram8_left = true :=
  Tree.checkToFrom_split_eq box12109_8_gram9_run box12109_8_gram9_left_eq box12109_8_gram9_right_eq box12109_8_gram10_checked box12109_8_gram11_checked

private def box12109_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_8_gram8_right.bind (run row12109Orientation.signs 9 0x71427132427142a742977283729192712130))).map Grid.toRows)
private def box12109_8_gram14_run0 : Option (Grid 12) := box12109_8_gram14_run0Rows.map Grid.ofRows
private theorem box12109_8_gram14_run0_eq : (box12109_8_gram8_right.bind (run row12109Orientation.signs 9 0x71427132427142a742977283729192712130)) = box12109_8_gram14_run0 := by decide +kernel

private theorem box12109_8_gram14_run : box12109_8_gram8_right.bind (run row12109Orientation.signs 9 0x71427132427142a742977283729192712130) = box12109_8_gram14_run0 :=
  box12109_8_gram14_run0_eq

def box12109_8_gram14 : Tree 12 := .close 9 0x71427132427142a742977283729192712130
private theorem box12109_8_gram14_checked : box12109_8_gram14.checkToFrom row12109Orientation.signs (fun _ => false) box12109_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box12109_8_gram14_run (by decide +kernel)

def box12109_8_gram8 : Tree 12 := .split 3 0x92b672b6b285 2 3 (50153109440626) box12109_8_gram9 box12109_8_gram14
private theorem box12109_8_gram8_checked : box12109_8_gram8.checkToFrom row12109Orientation.signs (fun _ => false) box12109_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box12109_8_gram8_run box12109_8_gram8_left_eq box12109_8_gram8_right_eq box12109_8_gram9_checked box12109_8_gram14_checked

def box12109_8_gram2 : Tree 12 := .split 1 0x7283 2 8 (-160892363325204) box12109_8_gram3 box12109_8_gram8
private theorem box12109_8_gram2_checked : box12109_8_gram2.checkToFrom row12109Orientation.signs (fun _ => false) box12109_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box12109_8_gram2_run box12109_8_gram2_left_eq box12109_8_gram2_right_eq box12109_8_gram3_checked box12109_8_gram8_checked

private def box12109_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_8_gram1_right.bind (run row12109Orientation.signs 9 0x738272912130321092b672b6b28582312130))).map Grid.toRows)
private def box12109_8_gram15_run0 : Option (Grid 12) := box12109_8_gram15_run0Rows.map Grid.ofRows
private theorem box12109_8_gram15_run0_eq : (box12109_8_gram1_right.bind (run row12109Orientation.signs 9 0x738272912130321092b672b6b28582312130)) = box12109_8_gram15_run0 := by decide +kernel

private theorem box12109_8_gram15_run : box12109_8_gram1_right.bind (run row12109Orientation.signs 9 0x738272912130321092b672b6b28582312130) = box12109_8_gram15_run0 :=
  box12109_8_gram15_run0_eq

def box12109_8_gram15 : Tree 12 := .close 9 0x738272912130321092b672b6b28582312130
private theorem box12109_8_gram15_checked : box12109_8_gram15.checkToFrom row12109Orientation.signs (fun _ => false) box12109_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box12109_8_gram15_run (by decide +kernel)

def box12109_8_gram1 : Tree 12 := .split 3 0x72b6b2853280 2 3 (78075184483161) box12109_8_gram2 box12109_8_gram15
private theorem box12109_8_gram1_checked : box12109_8_gram1.checkToFrom row12109Orientation.signs (fun _ => false) box12109_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box12109_8_gram1_run box12109_8_gram1_left_eq box12109_8_gram1_right_eq box12109_8_gram2_checked box12109_8_gram15_checked

private def box12109_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_8_gram0_right.bind (run row12109Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12109_8_gram16_run0 : Option (Grid 12) := box12109_8_gram16_run0Rows.map Grid.ofRows
private theorem box12109_8_gram16_run0_eq : (box12109_8_gram0_right.bind (run row12109Orientation.signs 1 0x4285)) = box12109_8_gram16_run0 := by decide +kernel

private theorem box12109_8_gram16_run : box12109_8_gram0_right.bind (run row12109Orientation.signs 1 0x4285) = box12109_8_gram16_run0 :=
  box12109_8_gram16_run0_eq

private def box12109_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_8_gram16_run0 0 0 2 3 (87516924182672) false).map Grid.toRows)
private def box12109_8_gram16_left : Option (Grid 12) := box12109_8_gram16_leftRows.map Grid.ofRows
private theorem box12109_8_gram16_left_eq : splitChild? row12109Orientation.signs box12109_8_gram16_run0 0 0 2 3 (87516924182672) false = box12109_8_gram16_left := by decide +kernel

private def box12109_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_8_gram16_run0 0 0 2 3 (87516924182672) true).map Grid.toRows)
private def box12109_8_gram16_right : Option (Grid 12) := box12109_8_gram16_rightRows.map Grid.ofRows
private theorem box12109_8_gram16_right_eq : splitChild? row12109Orientation.signs box12109_8_gram16_run0 0 0 2 3 (87516924182672) true = box12109_8_gram16_right := by decide +kernel

private def box12109_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_8_gram16_left.bind (run row12109Orientation.signs 1 0x72a3))).map Grid.toRows)
private def box12109_8_gram17_run0 : Option (Grid 12) := box12109_8_gram17_run0Rows.map Grid.ofRows
private theorem box12109_8_gram17_run0_eq : (box12109_8_gram16_left.bind (run row12109Orientation.signs 1 0x72a3)) = box12109_8_gram17_run0 := by decide +kernel

private theorem box12109_8_gram17_run : box12109_8_gram16_left.bind (run row12109Orientation.signs 1 0x72a3) = box12109_8_gram17_run0 :=
  box12109_8_gram17_run0_eq

private def box12109_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_8_gram17_run0 0 0 2 8 (-68451477373796) false).map Grid.toRows)
private def box12109_8_gram17_left : Option (Grid 12) := box12109_8_gram17_leftRows.map Grid.ofRows
private theorem box12109_8_gram17_left_eq : splitChild? row12109Orientation.signs box12109_8_gram17_run0 0 0 2 8 (-68451477373796) false = box12109_8_gram17_left := by decide +kernel

private def box12109_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_8_gram17_run0 0 0 2 8 (-68451477373796) true).map Grid.toRows)
private def box12109_8_gram17_right : Option (Grid 12) := box12109_8_gram17_rightRows.map Grid.ofRows
private theorem box12109_8_gram17_right_eq : splitChild? row12109Orientation.signs box12109_8_gram17_run0 0 0 2 8 (-68451477373796) true = box12109_8_gram17_right := by decide +kernel

private def box12109_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_8_gram17_left.bind (run row12109Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12109_8_gram18_run0 : Option (Grid 12) := box12109_8_gram18_run0Rows.map Grid.ofRows
private theorem box12109_8_gram18_run0_eq : (box12109_8_gram17_left.bind (run row12109Orientation.signs 1 0x7285)) = box12109_8_gram18_run0 := by decide +kernel

private theorem box12109_8_gram18_run : box12109_8_gram17_left.bind (run row12109Orientation.signs 1 0x7285) = box12109_8_gram18_run0 :=
  box12109_8_gram18_run0_eq

private def box12109_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_8_gram18_run0 0 0 2 3 (54873979290382) false).map Grid.toRows)
private def box12109_8_gram18_left : Option (Grid 12) := box12109_8_gram18_leftRows.map Grid.ofRows
private theorem box12109_8_gram18_left_eq : splitChild? row12109Orientation.signs box12109_8_gram18_run0 0 0 2 3 (54873979290382) false = box12109_8_gram18_left := by decide +kernel

private def box12109_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_8_gram18_run0 0 0 2 3 (54873979290382) true).map Grid.toRows)
private def box12109_8_gram18_right : Option (Grid 12) := box12109_8_gram18_rightRows.map Grid.ofRows
private theorem box12109_8_gram18_right_eq : splitChild? row12109Orientation.signs box12109_8_gram18_run0 0 0 2 3 (54873979290382) true = box12109_8_gram18_right := by decide +kernel

private def box12109_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_8_gram18_left.bind (run row12109Orientation.signs 3 0x72a3a2532130))).map Grid.toRows)
private def box12109_8_gram19_run0 : Option (Grid 12) := box12109_8_gram19_run0Rows.map Grid.ofRows
private theorem box12109_8_gram19_run0_eq : (box12109_8_gram18_left.bind (run row12109Orientation.signs 3 0x72a3a2532130)) = box12109_8_gram19_run0 := by decide +kernel

private theorem box12109_8_gram19_run : box12109_8_gram18_left.bind (run row12109Orientation.signs 3 0x72a3a2532130) = box12109_8_gram19_run0 :=
  box12109_8_gram19_run0_eq

private def box12109_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_8_gram19_run0 0 0 2 8 (-91561698861648) false).map Grid.toRows)
private def box12109_8_gram19_left : Option (Grid 12) := box12109_8_gram19_leftRows.map Grid.ofRows
private theorem box12109_8_gram19_left_eq : splitChild? row12109Orientation.signs box12109_8_gram19_run0 0 0 2 8 (-91561698861648) false = box12109_8_gram19_left := by decide +kernel

private def box12109_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_8_gram19_run0 0 0 2 8 (-91561698861648) true).map Grid.toRows)
private def box12109_8_gram19_right : Option (Grid 12) := box12109_8_gram19_rightRows.map Grid.ofRows
private theorem box12109_8_gram19_right_eq : splitChild? row12109Orientation.signs box12109_8_gram19_run0 0 0 2 8 (-91561698861648) true = box12109_8_gram19_right := by decide +kernel

private def box12109_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_8_gram19_left.bind (run row12109Orientation.signs 7 0x43a24297a285a832927142a77283))).map Grid.toRows)
private def box12109_8_gram20_run0 : Option (Grid 12) := box12109_8_gram20_run0Rows.map Grid.ofRows
private theorem box12109_8_gram20_run0_eq : (box12109_8_gram19_left.bind (run row12109Orientation.signs 7 0x43a24297a285a832927142a77283)) = box12109_8_gram20_run0 := by decide +kernel

private theorem box12109_8_gram20_run : box12109_8_gram19_left.bind (run row12109Orientation.signs 7 0x43a24297a285a832927142a77283) = box12109_8_gram20_run0 :=
  box12109_8_gram20_run0_eq

private def box12109_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_8_gram20_run0 0 0 2 3 (38552506844237) false).map Grid.toRows)
private def box12109_8_gram20_left : Option (Grid 12) := box12109_8_gram20_leftRows.map Grid.ofRows
private theorem box12109_8_gram20_left_eq : splitChild? row12109Orientation.signs box12109_8_gram20_run0 0 0 2 3 (38552506844237) false = box12109_8_gram20_left := by decide +kernel

private def box12109_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_8_gram20_run0 0 0 2 3 (38552506844237) true).map Grid.toRows)
private def box12109_8_gram20_right : Option (Grid 12) := box12109_8_gram20_rightRows.map Grid.ofRows
private theorem box12109_8_gram20_right_eq : splitChild? row12109Orientation.signs box12109_8_gram20_run0 0 0 2 3 (38552506844237) true = box12109_8_gram20_right := by decide +kernel

private def box12109_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_8_gram20_left.bind (run row12109Orientation.signs 12 0x32bab387b296b375b3727532b9a7b8a7a9877283a253a832))).map Grid.toRows)
private def box12109_8_gram21_run0 : Option (Grid 12) := box12109_8_gram21_run0Rows.map Grid.ofRows
private theorem box12109_8_gram21_run0_eq : (box12109_8_gram20_left.bind (run row12109Orientation.signs 12 0x32bab387b296b375b3727532b9a7b8a7a9877283a253a832)) = box12109_8_gram21_run0 := by decide +kernel

private theorem box12109_8_gram21_run : box12109_8_gram20_left.bind (run row12109Orientation.signs 12 0x32bab387b296b375b3727532b9a7b8a7a9877283a253a832) = box12109_8_gram21_run0 :=
  box12109_8_gram21_run0_eq

def box12109_8_gram21 : Tree 12 := .close 12 0x32bab387b296b375b3727532b9a7b8a7a9877283a253a832
private theorem box12109_8_gram21_checked : box12109_8_gram21.checkToFrom row12109Orientation.signs (fun _ => false) box12109_8_gram20_left = true :=
  Tree.checkToFrom_close_eq box12109_8_gram21_run (by decide +kernel)

private def box12109_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_8_gram20_right.bind (run row12109Orientation.signs 4 0x42a3427343212130))).map Grid.toRows)
private def box12109_8_gram22_run0 : Option (Grid 12) := box12109_8_gram22_run0Rows.map Grid.ofRows
private theorem box12109_8_gram22_run0_eq : (box12109_8_gram20_right.bind (run row12109Orientation.signs 4 0x42a3427343212130)) = box12109_8_gram22_run0 := by decide +kernel

private theorem box12109_8_gram22_run : box12109_8_gram20_right.bind (run row12109Orientation.signs 4 0x42a3427343212130) = box12109_8_gram22_run0 :=
  box12109_8_gram22_run0_eq

def box12109_8_gram22 : Tree 12 := .close 4 0x42a3427343212130
private theorem box12109_8_gram22_checked : box12109_8_gram22.checkToFrom row12109Orientation.signs (fun _ => false) box12109_8_gram20_right = true :=
  Tree.checkToFrom_close_eq box12109_8_gram22_run (by decide +kernel)

def box12109_8_gram20 : Tree 12 := .split 7 0x43a24297a285a832927142a77283 2 3 (38552506844237) box12109_8_gram21 box12109_8_gram22
private theorem box12109_8_gram20_checked : box12109_8_gram20.checkToFrom row12109Orientation.signs (fun _ => false) box12109_8_gram19_left = true :=
  Tree.checkToFrom_split_eq box12109_8_gram20_run box12109_8_gram20_left_eq box12109_8_gram20_right_eq box12109_8_gram21_checked box12109_8_gram22_checked

private def box12109_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_8_gram19_right.bind (run row12109Orientation.signs 14 0x32b8b8a7b3a7a387b296b375b37275329271b9a7a987b2857283a832))).map Grid.toRows)
private def box12109_8_gram23_run0 : Option (Grid 12) := box12109_8_gram23_run0Rows.map Grid.ofRows
private theorem box12109_8_gram23_run0_eq : (box12109_8_gram19_right.bind (run row12109Orientation.signs 14 0x32b8b8a7b3a7a387b296b375b37275329271b9a7a987b2857283a832)) = box12109_8_gram23_run0 := by decide +kernel

private theorem box12109_8_gram23_run : box12109_8_gram19_right.bind (run row12109Orientation.signs 14 0x32b8b8a7b3a7a387b296b375b37275329271b9a7a987b2857283a832) = box12109_8_gram23_run0 :=
  box12109_8_gram23_run0_eq

def box12109_8_gram23 : Tree 12 := .close 14 0x32b8b8a7b3a7a387b296b375b37275329271b9a7a987b2857283a832
private theorem box12109_8_gram23_checked : box12109_8_gram23.checkToFrom row12109Orientation.signs (fun _ => false) box12109_8_gram19_right = true :=
  Tree.checkToFrom_close_eq box12109_8_gram23_run (by decide +kernel)

def box12109_8_gram19 : Tree 12 := .split 3 0x72a3a2532130 2 8 (-91561698861648) box12109_8_gram20 box12109_8_gram23
private theorem box12109_8_gram19_checked : box12109_8_gram19.checkToFrom row12109Orientation.signs (fun _ => false) box12109_8_gram18_left = true :=
  Tree.checkToFrom_split_eq box12109_8_gram19_run box12109_8_gram19_left_eq box12109_8_gram19_right_eq box12109_8_gram20_checked box12109_8_gram23_checked

private def box12109_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_8_gram18_right.bind (run row12109Orientation.signs 3 0x927172832130))).map Grid.toRows)
private def box12109_8_gram24_run0 : Option (Grid 12) := box12109_8_gram24_run0Rows.map Grid.ofRows
private theorem box12109_8_gram24_run0_eq : (box12109_8_gram18_right.bind (run row12109Orientation.signs 3 0x927172832130)) = box12109_8_gram24_run0 := by decide +kernel

private theorem box12109_8_gram24_run : box12109_8_gram18_right.bind (run row12109Orientation.signs 3 0x927172832130) = box12109_8_gram24_run0 :=
  box12109_8_gram24_run0_eq

private def box12109_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_8_gram24_run0 0 0 2 8 (-91561698861648) false).map Grid.toRows)
private def box12109_8_gram24_left : Option (Grid 12) := box12109_8_gram24_leftRows.map Grid.ofRows
private theorem box12109_8_gram24_left_eq : splitChild? row12109Orientation.signs box12109_8_gram24_run0 0 0 2 8 (-91561698861648) false = box12109_8_gram24_left := by decide +kernel

private def box12109_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_8_gram24_run0 0 0 2 8 (-91561698861648) true).map Grid.toRows)
private def box12109_8_gram24_right : Option (Grid 12) := box12109_8_gram24_rightRows.map Grid.ofRows
private theorem box12109_8_gram24_right_eq : splitChild? row12109Orientation.signs box12109_8_gram24_run0 0 0 2 8 (-91561698861648) true = box12109_8_gram24_right := by decide +kernel

private def box12109_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_8_gram24_left.bind (run row12109Orientation.signs 3 0xb28572857283))).map Grid.toRows)
private def box12109_8_gram25_run0 : Option (Grid 12) := box12109_8_gram25_run0Rows.map Grid.ofRows
private theorem box12109_8_gram25_run0_eq : (box12109_8_gram24_left.bind (run row12109Orientation.signs 3 0xb28572857283)) = box12109_8_gram25_run0 := by decide +kernel

private theorem box12109_8_gram25_run : box12109_8_gram24_left.bind (run row12109Orientation.signs 3 0xb28572857283) = box12109_8_gram25_run0 :=
  box12109_8_gram25_run0_eq

private def box12109_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_8_gram25_run0 0 0 2 3 (71195451736527) false).map Grid.toRows)
private def box12109_8_gram25_left : Option (Grid 12) := box12109_8_gram25_leftRows.map Grid.ofRows
private theorem box12109_8_gram25_left_eq : splitChild? row12109Orientation.signs box12109_8_gram25_run0 0 0 2 3 (71195451736527) false = box12109_8_gram25_left := by decide +kernel

private def box12109_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_8_gram25_run0 0 0 2 3 (71195451736527) true).map Grid.toRows)
private def box12109_8_gram25_right : Option (Grid 12) := box12109_8_gram25_rightRows.map Grid.ofRows
private theorem box12109_8_gram25_right_eq : splitChild? row12109Orientation.signs box12109_8_gram25_run0 0 0 2 3 (71195451736527) true = box12109_8_gram25_right := by decide +kernel

private def box12109_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_8_gram25_left.bind (run row12109Orientation.signs 8 0x42717241742142a74297728392712130))).map Grid.toRows)
private def box12109_8_gram26_run0 : Option (Grid 12) := box12109_8_gram26_run0Rows.map Grid.ofRows
private theorem box12109_8_gram26_run0_eq : (box12109_8_gram25_left.bind (run row12109Orientation.signs 8 0x42717241742142a74297728392712130)) = box12109_8_gram26_run0 := by decide +kernel

private theorem box12109_8_gram26_run : box12109_8_gram25_left.bind (run row12109Orientation.signs 8 0x42717241742142a74297728392712130) = box12109_8_gram26_run0 :=
  box12109_8_gram26_run0_eq

def box12109_8_gram26 : Tree 12 := .close 8 0x42717241742142a74297728392712130
private theorem box12109_8_gram26_checked : box12109_8_gram26.checkToFrom row12109Orientation.signs (fun _ => false) box12109_8_gram25_left = true :=
  Tree.checkToFrom_close_eq box12109_8_gram26_run (by decide +kernel)

private def box12109_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_8_gram25_right.bind (run row12109Orientation.signs 11 0x7142713272914271429792b6b9857283958292712130))).map Grid.toRows)
private def box12109_8_gram27_run0 : Option (Grid 12) := box12109_8_gram27_run0Rows.map Grid.ofRows
private theorem box12109_8_gram27_run0_eq : (box12109_8_gram25_right.bind (run row12109Orientation.signs 11 0x7142713272914271429792b6b9857283958292712130)) = box12109_8_gram27_run0 := by decide +kernel

private theorem box12109_8_gram27_run : box12109_8_gram25_right.bind (run row12109Orientation.signs 11 0x7142713272914271429792b6b9857283958292712130) = box12109_8_gram27_run0 :=
  box12109_8_gram27_run0_eq

def box12109_8_gram27 : Tree 12 := .close 11 0x7142713272914271429792b6b9857283958292712130
private theorem box12109_8_gram27_checked : box12109_8_gram27.checkToFrom row12109Orientation.signs (fun _ => false) box12109_8_gram25_right = true :=
  Tree.checkToFrom_close_eq box12109_8_gram27_run (by decide +kernel)

def box12109_8_gram25 : Tree 12 := .split 3 0xb28572857283 2 3 (71195451736527) box12109_8_gram26 box12109_8_gram27
private theorem box12109_8_gram25_checked : box12109_8_gram25.checkToFrom row12109Orientation.signs (fun _ => false) box12109_8_gram24_left = true :=
  Tree.checkToFrom_split_eq box12109_8_gram25_run box12109_8_gram25_left_eq box12109_8_gram25_right_eq box12109_8_gram26_checked box12109_8_gram27_checked

private def box12109_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_8_gram24_right.bind (run row12109Orientation.signs 11 0x427142a742979271724142a742977283728575a99582))).map Grid.toRows)
private def box12109_8_gram28_run0 : Option (Grid 12) := box12109_8_gram28_run0Rows.map Grid.ofRows
private theorem box12109_8_gram28_run0_eq : (box12109_8_gram24_right.bind (run row12109Orientation.signs 11 0x427142a742979271724142a742977283728575a99582)) = box12109_8_gram28_run0 := by decide +kernel

private theorem box12109_8_gram28_run : box12109_8_gram24_right.bind (run row12109Orientation.signs 11 0x427142a742979271724142a742977283728575a99582) = box12109_8_gram28_run0 :=
  box12109_8_gram28_run0_eq

def box12109_8_gram28 : Tree 12 := .close 11 0x427142a742979271724142a742977283728575a99582
private theorem box12109_8_gram28_checked : box12109_8_gram28.checkToFrom row12109Orientation.signs (fun _ => false) box12109_8_gram24_right = true :=
  Tree.checkToFrom_close_eq box12109_8_gram28_run (by decide +kernel)

def box12109_8_gram24 : Tree 12 := .split 3 0x927172832130 2 8 (-91561698861648) box12109_8_gram25 box12109_8_gram28
private theorem box12109_8_gram24_checked : box12109_8_gram24.checkToFrom row12109Orientation.signs (fun _ => false) box12109_8_gram18_right = true :=
  Tree.checkToFrom_split_eq box12109_8_gram24_run box12109_8_gram24_left_eq box12109_8_gram24_right_eq box12109_8_gram25_checked box12109_8_gram28_checked

def box12109_8_gram18 : Tree 12 := .split 1 0x7285 2 3 (54873979290382) box12109_8_gram19 box12109_8_gram24
private theorem box12109_8_gram18_checked : box12109_8_gram18.checkToFrom row12109Orientation.signs (fun _ => false) box12109_8_gram17_left = true :=
  Tree.checkToFrom_split_eq box12109_8_gram18_run box12109_8_gram18_left_eq box12109_8_gram18_right_eq box12109_8_gram19_checked box12109_8_gram24_checked

private theorem box12109_8_gram29_run : box12109_8_gram17_right.bind (run row12109Orientation.signs 0 0x0) = box12109_8_gram17_right :=
  run_from_zero row12109Orientation.signs 0 box12109_8_gram17_right

private def box12109_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_8_gram17_right 0 0 2 3 (54873979290382) false).map Grid.toRows)
private def box12109_8_gram29_left : Option (Grid 12) := box12109_8_gram29_leftRows.map Grid.ofRows
private theorem box12109_8_gram29_left_eq : splitChild? row12109Orientation.signs box12109_8_gram17_right 0 0 2 3 (54873979290382) false = box12109_8_gram29_left := by decide +kernel

private def box12109_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_8_gram17_right 0 0 2 3 (54873979290382) true).map Grid.toRows)
private def box12109_8_gram29_right : Option (Grid 12) := box12109_8_gram29_rightRows.map Grid.ofRows
private theorem box12109_8_gram29_right_eq : splitChild? row12109Orientation.signs box12109_8_gram17_right 0 0 2 3 (54873979290382) true = box12109_8_gram29_right := by decide +kernel

private def box12109_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_8_gram29_left.bind (run row12109Orientation.signs 9 0xb296b2839283b3a893a8b9a7a982a832a253))).map Grid.toRows)
private def box12109_8_gram30_run0 : Option (Grid 12) := box12109_8_gram30_run0Rows.map Grid.ofRows
private theorem box12109_8_gram30_run0_eq : (box12109_8_gram29_left.bind (run row12109Orientation.signs 9 0xb296b2839283b3a893a8b9a7a982a832a253)) = box12109_8_gram30_run0 := by decide +kernel

private theorem box12109_8_gram30_run : box12109_8_gram29_left.bind (run row12109Orientation.signs 9 0xb296b2839283b3a893a8b9a7a982a832a253) = box12109_8_gram30_run0 :=
  box12109_8_gram30_run0_eq

def box12109_8_gram30 : Tree 12 := .close 9 0xb296b2839283b3a893a8b9a7a982a832a253
private theorem box12109_8_gram30_checked : box12109_8_gram30.checkToFrom row12109Orientation.signs (fun _ => false) box12109_8_gram29_left = true :=
  Tree.checkToFrom_close_eq box12109_8_gram30_run (by decide +kernel)

private def box12109_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_8_gram29_right.bind (run row12109Orientation.signs 12 0x31b2b382b182b281b296b985b18395828132927172302130))).map Grid.toRows)
private def box12109_8_gram31_run0 : Option (Grid 12) := box12109_8_gram31_run0Rows.map Grid.ofRows
private theorem box12109_8_gram31_run0_eq : (box12109_8_gram29_right.bind (run row12109Orientation.signs 12 0x31b2b382b182b281b296b985b18395828132927172302130)) = box12109_8_gram31_run0 := by decide +kernel

private theorem box12109_8_gram31_run : box12109_8_gram29_right.bind (run row12109Orientation.signs 12 0x31b2b382b182b281b296b985b18395828132927172302130) = box12109_8_gram31_run0 :=
  box12109_8_gram31_run0_eq

def box12109_8_gram31 : Tree 12 := .close 12 0x31b2b382b182b281b296b985b18395828132927172302130
private theorem box12109_8_gram31_checked : box12109_8_gram31.checkToFrom row12109Orientation.signs (fun _ => false) box12109_8_gram29_right = true :=
  Tree.checkToFrom_close_eq box12109_8_gram31_run (by decide +kernel)

def box12109_8_gram29 : Tree 12 := .split 0 0x0 2 3 (54873979290382) box12109_8_gram30 box12109_8_gram31
private theorem box12109_8_gram29_checked : box12109_8_gram29.checkToFrom row12109Orientation.signs (fun _ => false) box12109_8_gram17_right = true :=
  Tree.checkToFrom_split_eq box12109_8_gram29_run box12109_8_gram29_left_eq box12109_8_gram29_right_eq box12109_8_gram30_checked box12109_8_gram31_checked

def box12109_8_gram17 : Tree 12 := .split 1 0x72a3 2 8 (-68451477373796) box12109_8_gram18 box12109_8_gram29
private theorem box12109_8_gram17_checked : box12109_8_gram17.checkToFrom row12109Orientation.signs (fun _ => false) box12109_8_gram16_left = true :=
  Tree.checkToFrom_split_eq box12109_8_gram17_run box12109_8_gram17_left_eq box12109_8_gram17_right_eq box12109_8_gram18_checked box12109_8_gram29_checked

private def box12109_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_8_gram16_right.bind (run row12109Orientation.signs 23 0x40324271724140314321321042a772412130321042a7429772a3729192712130321072a372912130321072302130))).map Grid.toRows)
private def box12109_8_gram32_run0 : Option (Grid 12) := box12109_8_gram32_run0Rows.map Grid.ofRows
private theorem box12109_8_gram32_run0_eq : (box12109_8_gram16_right.bind (run row12109Orientation.signs 23 0x40324271724140314321321042a772412130321042a7429772a3729192712130321072a372912130321072302130)) = box12109_8_gram32_run0 := by decide +kernel

private theorem box12109_8_gram32_run : box12109_8_gram16_right.bind (run row12109Orientation.signs 23 0x40324271724140314321321042a772412130321042a7429772a3729192712130321072a372912130321072302130) = box12109_8_gram32_run0 :=
  box12109_8_gram32_run0_eq

def box12109_8_gram32 : Tree 12 := .close 23 0x40324271724140314321321042a772412130321042a7429772a3729192712130321072a372912130321072302130
private theorem box12109_8_gram32_checked : box12109_8_gram32.checkToFrom row12109Orientation.signs (fun _ => false) box12109_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box12109_8_gram32_run (by decide +kernel)

def box12109_8_gram16 : Tree 12 := .split 1 0x4285 2 3 (87516924182672) box12109_8_gram17 box12109_8_gram32
private theorem box12109_8_gram16_checked : box12109_8_gram16.checkToFrom row12109Orientation.signs (fun _ => false) box12109_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box12109_8_gram16_run box12109_8_gram16_left_eq box12109_8_gram16_right_eq box12109_8_gram17_checked box12109_8_gram32_checked

def box12109_8_gram0 : Tree 12 := .split 6 0x3210213032102130917475a3 2 8 (-114671920349500) box12109_8_gram1 box12109_8_gram16
private theorem box12109_8_gram0_checked : box12109_8_gram0.checkToFrom row12109Orientation.signs (fun _ => false) box12109_8_start = true :=
  Tree.checkToFrom_split_eq box12109_8_gram0_run box12109_8_gram0_left_eq box12109_8_gram0_right_eq box12109_8_gram1_checked box12109_8_gram16_checked

def box12109_8 : CoherenceTree 12 := .box box12109_8_gram0

theorem box12109_8_checked : box12109_8.withAngles row12109Pattern row12109Orientation.signs row12109Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12109Pattern) (s := row12109Orientation.signs) (cuts := row12109Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box12109_8_gram0)
    box12109_8_start_eq box12109_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
