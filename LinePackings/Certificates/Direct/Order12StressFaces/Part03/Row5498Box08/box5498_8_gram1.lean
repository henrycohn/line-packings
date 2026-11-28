module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box08.Bounds

/-! # Gram checks for row 5498 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5498_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram0_left.bind (run row5498Orientation.signs 7 0x6032326121303210726321303210))).map Grid.toRows)
private def box5498_8_gram1_run0 : Option (Grid 12) := box5498_8_gram1_run0Rows.map Grid.ofRows
private theorem box5498_8_gram1_run0_eq : (box5498_8_gram0_left.bind (run row5498Orientation.signs 7 0x6032326121303210726321303210)) = box5498_8_gram1_run0 := by decide +kernel

private theorem box5498_8_gram1_run : box5498_8_gram0_left.bind (run row5498Orientation.signs 7 0x6032326121303210726321303210) = box5498_8_gram1_run0 :=
  box5498_8_gram1_run0_eq

private def box5498_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram1_run0 0 0 3 8 (114671920349500) false).map Grid.toRows)
private def box5498_8_gram1_left : Option (Grid 12) := box5498_8_gram1_leftRows.map Grid.ofRows
private theorem box5498_8_gram1_left_eq : splitChild? row5498Orientation.signs box5498_8_gram1_run0 0 0 3 8 (114671920349500) false = box5498_8_gram1_left := by decide +kernel

private def box5498_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram1_run0 0 0 3 8 (114671920349500) true).map Grid.toRows)
private def box5498_8_gram1_right : Option (Grid 12) := box5498_8_gram1_rightRows.map Grid.ofRows
private theorem box5498_8_gram1_right_eq : splitChild? row5498Orientation.signs box5498_8_gram1_run0 0 0 3 8 (114671920349500) true = box5498_8_gram1_right := by decide +kernel

private theorem box5498_8_gram2_run : box5498_8_gram1_left.bind (run row5498Orientation.signs 0 0x0) = box5498_8_gram1_left :=
  run_from_zero row5498Orientation.signs 0 box5498_8_gram1_left

private def box5498_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram1_left 0 0 2 8 (-160892363325204) false).map Grid.toRows)
private def box5498_8_gram2_left : Option (Grid 12) := box5498_8_gram2_leftRows.map Grid.ofRows
private theorem box5498_8_gram2_left_eq : splitChild? row5498Orientation.signs box5498_8_gram1_left 0 0 2 8 (-160892363325204) false = box5498_8_gram2_left := by decide +kernel

private def box5498_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram1_left 0 0 2 8 (-160892363325204) true).map Grid.toRows)
private def box5498_8_gram2_right : Option (Grid 12) := box5498_8_gram2_rightRows.map Grid.ofRows
private theorem box5498_8_gram2_right_eq : splitChild? row5498Orientation.signs box5498_8_gram1_left 0 0 2 8 (-160892363325204) true = box5498_8_gram2_right := by decide +kernel

private def box5498_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram2_left.bind (run row5498Orientation.signs 1 0x8652))).map Grid.toRows)
private def box5498_8_gram3_run0 : Option (Grid 12) := box5498_8_gram3_run0Rows.map Grid.ofRows
private theorem box5498_8_gram3_run0_eq : (box5498_8_gram2_left.bind (run row5498Orientation.signs 1 0x8652)) = box5498_8_gram3_run0 := by decide +kernel

private theorem box5498_8_gram3_run : box5498_8_gram2_left.bind (run row5498Orientation.signs 1 0x8652) = box5498_8_gram3_run0 :=
  box5498_8_gram3_run0_eq

private def box5498_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram3_run0 0 0 3 8 (68451477373796) false).map Grid.toRows)
private def box5498_8_gram3_left : Option (Grid 12) := box5498_8_gram3_leftRows.map Grid.ofRows
private theorem box5498_8_gram3_left_eq : splitChild? row5498Orientation.signs box5498_8_gram3_run0 0 0 3 8 (68451477373796) false = box5498_8_gram3_left := by decide +kernel

private def box5498_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram3_run0 0 0 3 8 (68451477373796) true).map Grid.toRows)
private def box5498_8_gram3_right : Option (Grid 12) := box5498_8_gram3_rightRows.map Grid.ofRows
private theorem box5498_8_gram3_right_eq : splitChild? row5498Orientation.signs box5498_8_gram3_run0 0 0 3 8 (68451477373796) true = box5498_8_gram3_right := by decide +kernel

private def box5498_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram3_left.bind (run row5498Orientation.signs 1 0x5387))).map Grid.toRows)
private def box5498_8_gram4_run0 : Option (Grid 12) := box5498_8_gram4_run0Rows.map Grid.ofRows
private theorem box5498_8_gram4_run0_eq : (box5498_8_gram3_left.bind (run row5498Orientation.signs 1 0x5387)) = box5498_8_gram4_run0 := by decide +kernel

private theorem box5498_8_gram4_run : box5498_8_gram3_left.bind (run row5498Orientation.signs 1 0x5387) = box5498_8_gram4_run0 :=
  box5498_8_gram4_run0_eq

private def box5498_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram4_run0 0 0 2 3 (82735117254352) false).map Grid.toRows)
private def box5498_8_gram4_left : Option (Grid 12) := box5498_8_gram4_leftRows.map Grid.ofRows
private theorem box5498_8_gram4_left_eq : splitChild? row5498Orientation.signs box5498_8_gram4_run0 0 0 2 3 (82735117254352) false = box5498_8_gram4_left := by decide +kernel

private def box5498_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram4_run0 0 0 2 3 (82735117254352) true).map Grid.toRows)
private def box5498_8_gram4_right : Option (Grid 12) := box5498_8_gram4_rightRows.map Grid.ofRows
private theorem box5498_8_gram4_right_eq : splitChild? row5498Orientation.signs box5498_8_gram4_run0 0 0 2 3 (82735117254352) true = box5498_8_gram4_right := by decide +kernel

private def box5498_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram4_left.bind (run row5498Orientation.signs 1 0x2130))).map Grid.toRows)
private def box5498_8_gram5_run0 : Option (Grid 12) := box5498_8_gram5_run0Rows.map Grid.ofRows
private theorem box5498_8_gram5_run0_eq : (box5498_8_gram4_left.bind (run row5498Orientation.signs 1 0x2130)) = box5498_8_gram5_run0 := by decide +kernel

private theorem box5498_8_gram5_run : box5498_8_gram4_left.bind (run row5498Orientation.signs 1 0x2130) = box5498_8_gram5_run0 :=
  box5498_8_gram5_run0_eq

private def box5498_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram5_run0 0 0 2 8 (-184002584813056) false).map Grid.toRows)
private def box5498_8_gram5_left : Option (Grid 12) := box5498_8_gram5_leftRows.map Grid.ofRows
private theorem box5498_8_gram5_left_eq : splitChild? row5498Orientation.signs box5498_8_gram5_run0 0 0 2 8 (-184002584813056) false = box5498_8_gram5_left := by decide +kernel

private def box5498_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram5_run0 0 0 2 8 (-184002584813056) true).map Grid.toRows)
private def box5498_8_gram5_right : Option (Grid 12) := box5498_8_gram5_rightRows.map Grid.ofRows
private theorem box5498_8_gram5_right_eq : splitChild? row5498Orientation.signs box5498_8_gram5_run0 0 0 2 8 (-184002584813056) true = box5498_8_gram5_right := by decide +kernel

private def box5498_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram5_left.bind (run row5498Orientation.signs 3 0x536265828652))).map Grid.toRows)
private def box5498_8_gram6_run0 : Option (Grid 12) := box5498_8_gram6_run0Rows.map Grid.ofRows
private theorem box5498_8_gram6_run0_eq : (box5498_8_gram5_left.bind (run row5498Orientation.signs 3 0x536265828652)) = box5498_8_gram6_run0 := by decide +kernel

private theorem box5498_8_gram6_run : box5498_8_gram5_left.bind (run row5498Orientation.signs 3 0x536265828652) = box5498_8_gram6_run0 :=
  box5498_8_gram6_run0_eq

private def box5498_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram6_run0 0 0 3 8 (45341255885944) false).map Grid.toRows)
private def box5498_8_gram6_left : Option (Grid 12) := box5498_8_gram6_leftRows.map Grid.ofRows
private theorem box5498_8_gram6_left_eq : splitChild? row5498Orientation.signs box5498_8_gram6_run0 0 0 3 8 (45341255885944) false = box5498_8_gram6_left := by decide +kernel

private def box5498_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram6_run0 0 0 3 8 (45341255885944) true).map Grid.toRows)
private def box5498_8_gram6_right : Option (Grid 12) := box5498_8_gram6_rightRows.map Grid.ofRows
private theorem box5498_8_gram6_right_eq : splitChild? row5498Orientation.signs box5498_8_gram6_run0 0 0 3 8 (45341255885944) true = box5498_8_gram6_right := by decide +kernel

private def box5498_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram6_left.bind (run row5498Orientation.signs 8 0x3172713272312130728532857583718353828132))).map Grid.toRows)
private def box5498_8_gram7_run0 : Option (Grid 12) := box5498_8_gram7_run0Rows.map Grid.ofRows
private theorem box5498_8_gram7_run0_eq : (box5498_8_gram6_left.bind (run row5498Orientation.signs 8 0x3172713272312130728532857583718353828132)) = box5498_8_gram7_run0 := by decide +kernel

private def box5498_8_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram7_run0.bind (run row5498Orientation.signs 2 0x31727132))).map Grid.toRows)
private def box5498_8_gram7_run8 : Option (Grid 12) := box5498_8_gram7_run8Rows.map Grid.ofRows
private theorem box5498_8_gram7_run8_eq : (box5498_8_gram7_run0.bind (run row5498Orientation.signs 2 0x31727132)) = box5498_8_gram7_run8 := by decide +kernel

private theorem box5498_8_gram7_run : box5498_8_gram6_left.bind (run row5498Orientation.signs 10 0x3172713272312130728532857583718353828132) = box5498_8_gram7_run8 :=
  run_from_eq row5498Orientation.signs 8 2 0x3172713272312130728532857583718353828132 box5498_8_gram7_run0_eq (box5498_8_gram7_run8_eq)

def box5498_8_gram7 : Tree 12 := .close 10 0x3172713272312130728532857583718353828132
private theorem box5498_8_gram7_checked : box5498_8_gram7.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box5498_8_gram7_run (by decide +kernel)

private def box5498_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram6_right.bind (run row5498Orientation.signs 4 0x8532538732855382))).map Grid.toRows)
private def box5498_8_gram8_run0 : Option (Grid 12) := box5498_8_gram8_run0Rows.map Grid.ofRows
private theorem box5498_8_gram8_run0_eq : (box5498_8_gram6_right.bind (run row5498Orientation.signs 4 0x8532538732855382)) = box5498_8_gram8_run0 := by decide +kernel

private theorem box5498_8_gram8_run : box5498_8_gram6_right.bind (run row5498Orientation.signs 4 0x8532538732855382) = box5498_8_gram8_run0 :=
  box5498_8_gram8_run0_eq

def box5498_8_gram8 : Tree 12 := .close 4 0x8532538732855382
private theorem box5498_8_gram8_checked : box5498_8_gram8.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box5498_8_gram8_run (by decide +kernel)

def box5498_8_gram6 : Tree 12 := .split 3 0x536265828652 3 8 (45341255885944) box5498_8_gram7 box5498_8_gram8
private theorem box5498_8_gram6_checked : box5498_8_gram6.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram5_left = true :=
  Tree.checkToFrom_split_eq box5498_8_gram6_run box5498_8_gram6_left_eq box5498_8_gram6_right_eq box5498_8_gram7_checked box5498_8_gram8_checked

private def box5498_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram5_right.bind (run row5498Orientation.signs 8 0x713272317285758371835382813221303285538253626582))).map Grid.toRows)
private def box5498_8_gram9_run0 : Option (Grid 12) := box5498_8_gram9_run0Rows.map Grid.ofRows
private theorem box5498_8_gram9_run0_eq : (box5498_8_gram5_right.bind (run row5498Orientation.signs 8 0x713272317285758371835382813221303285538253626582)) = box5498_8_gram9_run0 := by decide +kernel

private def box5498_8_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram9_run0.bind (run row5498Orientation.signs 4 0x7132723172857583))).map Grid.toRows)
private def box5498_8_gram9_run8 : Option (Grid 12) := box5498_8_gram9_run8Rows.map Grid.ofRows
private theorem box5498_8_gram9_run8_eq : (box5498_8_gram9_run0.bind (run row5498Orientation.signs 4 0x7132723172857583)) = box5498_8_gram9_run8 := by decide +kernel

private theorem box5498_8_gram9_run : box5498_8_gram5_right.bind (run row5498Orientation.signs 12 0x713272317285758371835382813221303285538253626582) = box5498_8_gram9_run8 :=
  run_from_eq row5498Orientation.signs 8 4 0x713272317285758371835382813221303285538253626582 box5498_8_gram9_run0_eq (box5498_8_gram9_run8_eq)

def box5498_8_gram9 : Tree 12 := .close 12 0x713272317285758371835382813221303285538253626582
private theorem box5498_8_gram9_checked : box5498_8_gram9.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box5498_8_gram9_run (by decide +kernel)

def box5498_8_gram5 : Tree 12 := .split 1 0x2130 2 8 (-184002584813056) box5498_8_gram6 box5498_8_gram9
private theorem box5498_8_gram5_checked : box5498_8_gram5.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box5498_8_gram5_run box5498_8_gram5_left_eq box5498_8_gram5_right_eq box5498_8_gram6_checked box5498_8_gram9_checked

private def box5498_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram4_right.bind (run row5498Orientation.signs 8 0x32106032213032102130321021303210213032102130))).map Grid.toRows)
private def box5498_8_gram10_run0 : Option (Grid 12) := box5498_8_gram10_run0Rows.map Grid.ofRows
private theorem box5498_8_gram10_run0_eq : (box5498_8_gram4_right.bind (run row5498Orientation.signs 8 0x32106032213032102130321021303210213032102130)) = box5498_8_gram10_run0 := by decide +kernel

private def box5498_8_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram10_run0.bind (run row5498Orientation.signs 3 0x321060322130))).map Grid.toRows)
private def box5498_8_gram10_run8 : Option (Grid 12) := box5498_8_gram10_run8Rows.map Grid.ofRows
private theorem box5498_8_gram10_run8_eq : (box5498_8_gram10_run0.bind (run row5498Orientation.signs 3 0x321060322130)) = box5498_8_gram10_run8 := by decide +kernel

private theorem box5498_8_gram10_run : box5498_8_gram4_right.bind (run row5498Orientation.signs 11 0x32106032213032102130321021303210213032102130) = box5498_8_gram10_run8 :=
  run_from_eq row5498Orientation.signs 8 3 0x32106032213032102130321021303210213032102130 box5498_8_gram10_run0_eq (box5498_8_gram10_run8_eq)

private def box5498_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram10_run8 0 0 2 8 (-184002584813056) false).map Grid.toRows)
private def box5498_8_gram10_left : Option (Grid 12) := box5498_8_gram10_leftRows.map Grid.ofRows
private theorem box5498_8_gram10_left_eq : splitChild? row5498Orientation.signs box5498_8_gram10_run8 0 0 2 8 (-184002584813056) false = box5498_8_gram10_left := by decide +kernel

private def box5498_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram10_run8 0 0 2 8 (-184002584813056) true).map Grid.toRows)
private def box5498_8_gram10_right : Option (Grid 12) := box5498_8_gram10_rightRows.map Grid.ofRows
private theorem box5498_8_gram10_right_eq : splitChild? row5498Orientation.signs box5498_8_gram10_run8 0 0 2 8 (-184002584813056) true = box5498_8_gram10_right := by decide +kernel

private def box5498_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram10_left.bind (run row5498Orientation.signs 8 0xb285b58253625062b2856582816280628652))).map Grid.toRows)
private def box5498_8_gram11_run0 : Option (Grid 12) := box5498_8_gram11_run0Rows.map Grid.ofRows
private theorem box5498_8_gram11_run0_eq : (box5498_8_gram10_left.bind (run row5498Orientation.signs 8 0xb285b58253625062b2856582816280628652)) = box5498_8_gram11_run0 := by decide +kernel

private def box5498_8_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram11_run0.bind (run row5498Orientation.signs 1 0xb285))).map Grid.toRows)
private def box5498_8_gram11_run8 : Option (Grid 12) := box5498_8_gram11_run8Rows.map Grid.ofRows
private theorem box5498_8_gram11_run8_eq : (box5498_8_gram11_run0.bind (run row5498Orientation.signs 1 0xb285)) = box5498_8_gram11_run8 := by decide +kernel

private theorem box5498_8_gram11_run : box5498_8_gram10_left.bind (run row5498Orientation.signs 9 0xb285b58253625062b2856582816280628652) = box5498_8_gram11_run8 :=
  run_from_eq row5498Orientation.signs 8 1 0xb285b58253625062b2856582816280628652 box5498_8_gram11_run0_eq (box5498_8_gram11_run8_eq)

private def box5498_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram11_run8 0 0 3 8 (45341255885944) false).map Grid.toRows)
private def box5498_8_gram11_left : Option (Grid 12) := box5498_8_gram11_leftRows.map Grid.ofRows
private theorem box5498_8_gram11_left_eq : splitChild? row5498Orientation.signs box5498_8_gram11_run8 0 0 3 8 (45341255885944) false = box5498_8_gram11_left := by decide +kernel

private def box5498_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram11_run8 0 0 3 8 (45341255885944) true).map Grid.toRows)
private def box5498_8_gram11_right : Option (Grid 12) := box5498_8_gram11_rightRows.map Grid.ofRows
private theorem box5498_8_gram11_right_eq : splitChild? row5498Orientation.signs box5498_8_gram11_run8 0 0 3 8 (45341255885944) true = box5498_8_gram11_right := by decide +kernel

private def box5498_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram11_left.bind (run row5498Orientation.signs 8 0x7432425174214321512050877285428380524381425172317580512042b8b497508775837483718351837083817380735382813280324381))).map Grid.toRows)
private def box5498_8_gram12_run0 : Option (Grid 12) := box5498_8_gram12_run0Rows.map Grid.ofRows
private theorem box5498_8_gram12_run0_eq : (box5498_8_gram11_left.bind (run row5498Orientation.signs 8 0x7432425174214321512050877285428380524381425172317580512042b8b497508775837483718351837083817380735382813280324381)) = box5498_8_gram12_run0 := by decide +kernel

private def box5498_8_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram12_run0.bind (run row5498Orientation.signs 8 0x7432425174214321512050877285428380524381425172317580512042b8b4975087758374837183))).map Grid.toRows)
private def box5498_8_gram12_run8 : Option (Grid 12) := box5498_8_gram12_run8Rows.map Grid.ofRows
private theorem box5498_8_gram12_run8_eq : (box5498_8_gram12_run0.bind (run row5498Orientation.signs 8 0x7432425174214321512050877285428380524381425172317580512042b8b4975087758374837183)) = box5498_8_gram12_run8 := by decide +kernel

private def box5498_8_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram12_run8.bind (run row5498Orientation.signs 8 0x743242517421432151205087728542838052438142517231))).map Grid.toRows)
private def box5498_8_gram12_run16 : Option (Grid 12) := box5498_8_gram12_run16Rows.map Grid.ofRows
private theorem box5498_8_gram12_run16_eq : (box5498_8_gram12_run8.bind (run row5498Orientation.signs 8 0x743242517421432151205087728542838052438142517231)) = box5498_8_gram12_run16 := by decide +kernel

private def box5498_8_gram12_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram12_run16.bind (run row5498Orientation.signs 4 0x7432425174214321))).map Grid.toRows)
private def box5498_8_gram12_run24 : Option (Grid 12) := box5498_8_gram12_run24Rows.map Grid.ofRows
private theorem box5498_8_gram12_run24_eq : (box5498_8_gram12_run16.bind (run row5498Orientation.signs 4 0x7432425174214321)) = box5498_8_gram12_run24 := by decide +kernel

private theorem box5498_8_gram12_run : box5498_8_gram11_left.bind (run row5498Orientation.signs 28 0x7432425174214321512050877285428380524381425172317580512042b8b497508775837483718351837083817380735382813280324381) = box5498_8_gram12_run24 :=
  run_from_eq row5498Orientation.signs 8 20 0x7432425174214321512050877285428380524381425172317580512042b8b497508775837483718351837083817380735382813280324381 box5498_8_gram12_run0_eq (run_from_eq row5498Orientation.signs 8 12 0x7432425174214321512050877285428380524381425172317580512042b8b4975087758374837183 box5498_8_gram12_run8_eq (run_from_eq row5498Orientation.signs 8 4 0x743242517421432151205087728542838052438142517231 box5498_8_gram12_run16_eq (box5498_8_gram12_run24_eq)))

def box5498_8_gram12 : Tree 12 := .close 28 0x7432425174214321512050877285428380524381425172317580512042b8b497508775837483718351837083817380735382813280324381
private theorem box5498_8_gram12_checked : box5498_8_gram12.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram11_left = true :=
  Tree.checkToFrom_close_eq box5498_8_gram12_run (by decide +kernel)

private def box5498_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram11_right.bind (run row5498Orientation.signs 5 0x85325387758353875382))).map Grid.toRows)
private def box5498_8_gram13_run0 : Option (Grid 12) := box5498_8_gram13_run0Rows.map Grid.ofRows
private theorem box5498_8_gram13_run0_eq : (box5498_8_gram11_right.bind (run row5498Orientation.signs 5 0x85325387758353875382)) = box5498_8_gram13_run0 := by decide +kernel

private theorem box5498_8_gram13_run : box5498_8_gram11_right.bind (run row5498Orientation.signs 5 0x85325387758353875382) = box5498_8_gram13_run0 :=
  box5498_8_gram13_run0_eq

def box5498_8_gram13 : Tree 12 := .close 5 0x85325387758353875382
private theorem box5498_8_gram13_checked : box5498_8_gram13.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram11_right = true :=
  Tree.checkToFrom_close_eq box5498_8_gram13_run (by decide +kernel)

def box5498_8_gram11 : Tree 12 := .split 9 0xb285b58253625062b2856582816280628652 3 8 (45341255885944) box5498_8_gram12 box5498_8_gram13
private theorem box5498_8_gram11_checked : box5498_8_gram11.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram10_left = true :=
  Tree.checkToFrom_split_eq box5498_8_gram11_run box5498_8_gram11_left_eq box5498_8_gram11_right_eq box5498_8_gram12_checked box5498_8_gram13_checked

private def box5498_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram10_right.bind (run row5498Orientation.signs 3 0x536265828062))).map Grid.toRows)
private def box5498_8_gram14_run0 : Option (Grid 12) := box5498_8_gram14_run0Rows.map Grid.ofRows
private theorem box5498_8_gram14_run0_eq : (box5498_8_gram10_right.bind (run row5498Orientation.signs 3 0x536265828062)) = box5498_8_gram14_run0 := by decide +kernel

private theorem box5498_8_gram14_run : box5498_8_gram10_right.bind (run row5498Orientation.signs 3 0x536265828062) = box5498_8_gram14_run0 :=
  box5498_8_gram14_run0_eq

private def box5498_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram14_run0 0 0 3 8 (45341255885944) false).map Grid.toRows)
private def box5498_8_gram14_left : Option (Grid 12) := box5498_8_gram14_leftRows.map Grid.ofRows
private theorem box5498_8_gram14_left_eq : splitChild? row5498Orientation.signs box5498_8_gram14_run0 0 0 3 8 (45341255885944) false = box5498_8_gram14_left := by decide +kernel

private def box5498_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram14_run0 0 0 3 8 (45341255885944) true).map Grid.toRows)
private def box5498_8_gram14_right : Option (Grid 12) := box5498_8_gram14_rightRows.map Grid.ofRows
private theorem box5498_8_gram14_right_eq : splitChild? row5498Orientation.signs box5498_8_gram14_run0 0 0 3 8 (45341255885944) true = box5498_8_gram14_right := by decide +kernel

private def box5498_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram14_left.bind (run row5498Orientation.signs 2 0x83208073))).map Grid.toRows)
private def box5498_8_gram15_run0 : Option (Grid 12) := box5498_8_gram15_run0Rows.map Grid.ofRows
private theorem box5498_8_gram15_run0_eq : (box5498_8_gram14_left.bind (run row5498Orientation.signs 2 0x83208073)) = box5498_8_gram15_run0 := by decide +kernel

private theorem box5498_8_gram15_run : box5498_8_gram14_left.bind (run row5498Orientation.signs 2 0x83208073) = box5498_8_gram15_run0 :=
  box5498_8_gram15_run0_eq

def box5498_8_gram15 : Tree 12 := .close 2 0x83208073
private theorem box5498_8_gram15_checked : box5498_8_gram15.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box5498_8_gram15_run (by decide +kernel)

private def box5498_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram14_right.bind (run row5498Orientation.signs 4 0x8532538775835382))).map Grid.toRows)
private def box5498_8_gram16_run0 : Option (Grid 12) := box5498_8_gram16_run0Rows.map Grid.ofRows
private theorem box5498_8_gram16_run0_eq : (box5498_8_gram14_right.bind (run row5498Orientation.signs 4 0x8532538775835382)) = box5498_8_gram16_run0 := by decide +kernel

private theorem box5498_8_gram16_run : box5498_8_gram14_right.bind (run row5498Orientation.signs 4 0x8532538775835382) = box5498_8_gram16_run0 :=
  box5498_8_gram16_run0_eq

def box5498_8_gram16 : Tree 12 := .close 4 0x8532538775835382
private theorem box5498_8_gram16_checked : box5498_8_gram16.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box5498_8_gram16_run (by decide +kernel)

def box5498_8_gram14 : Tree 12 := .split 3 0x536265828062 3 8 (45341255885944) box5498_8_gram15 box5498_8_gram16
private theorem box5498_8_gram14_checked : box5498_8_gram14.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram10_right = true :=
  Tree.checkToFrom_split_eq box5498_8_gram14_run box5498_8_gram14_left_eq box5498_8_gram14_right_eq box5498_8_gram15_checked box5498_8_gram16_checked

def box5498_8_gram10 : Tree 12 := .split 11 0x32106032213032102130321021303210213032102130 2 8 (-184002584813056) box5498_8_gram11 box5498_8_gram14
private theorem box5498_8_gram10_checked : box5498_8_gram10.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box5498_8_gram10_run box5498_8_gram10_left_eq box5498_8_gram10_right_eq box5498_8_gram11_checked box5498_8_gram14_checked

def box5498_8_gram4 : Tree 12 := .split 1 0x5387 2 3 (82735117254352) box5498_8_gram5 box5498_8_gram10
private theorem box5498_8_gram4_checked : box5498_8_gram4.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box5498_8_gram4_run box5498_8_gram4_left_eq box5498_8_gram4_right_eq box5498_8_gram5_checked box5498_8_gram10_checked

private def box5498_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram3_right.bind (run row5498Orientation.signs 1 0x5387))).map Grid.toRows)
private def box5498_8_gram17_run0 : Option (Grid 12) := box5498_8_gram17_run0Rows.map Grid.ofRows
private theorem box5498_8_gram17_run0_eq : (box5498_8_gram3_right.bind (run row5498Orientation.signs 1 0x5387)) = box5498_8_gram17_run0 := by decide +kernel

private theorem box5498_8_gram17_run : box5498_8_gram3_right.bind (run row5498Orientation.signs 1 0x5387) = box5498_8_gram17_run0 :=
  box5498_8_gram17_run0_eq

private def box5498_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram17_run0 0 0 2 3 (82735117254352) false).map Grid.toRows)
private def box5498_8_gram17_left : Option (Grid 12) := box5498_8_gram17_leftRows.map Grid.ofRows
private theorem box5498_8_gram17_left_eq : splitChild? row5498Orientation.signs box5498_8_gram17_run0 0 0 2 3 (82735117254352) false = box5498_8_gram17_left := by decide +kernel

private def box5498_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram17_run0 0 0 2 3 (82735117254352) true).map Grid.toRows)
private def box5498_8_gram17_right : Option (Grid 12) := box5498_8_gram17_rightRows.map Grid.ofRows
private theorem box5498_8_gram17_right_eq : splitChild? row5498Orientation.signs box5498_8_gram17_run0 0 0 2 3 (82735117254352) true = box5498_8_gram17_right := by decide +kernel

private def box5498_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram17_left.bind (run row5498Orientation.signs 4 0x3261613021306032))).map Grid.toRows)
private def box5498_8_gram18_run0 : Option (Grid 12) := box5498_8_gram18_run0Rows.map Grid.ofRows
private theorem box5498_8_gram18_run0_eq : (box5498_8_gram17_left.bind (run row5498Orientation.signs 4 0x3261613021306032)) = box5498_8_gram18_run0 := by decide +kernel

private theorem box5498_8_gram18_run : box5498_8_gram17_left.bind (run row5498Orientation.signs 4 0x3261613021306032) = box5498_8_gram18_run0 :=
  box5498_8_gram18_run0_eq

private def box5498_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram18_run0 0 0 2 8 (-184002584813056) false).map Grid.toRows)
private def box5498_8_gram18_left : Option (Grid 12) := box5498_8_gram18_leftRows.map Grid.ofRows
private theorem box5498_8_gram18_left_eq : splitChild? row5498Orientation.signs box5498_8_gram18_run0 0 0 2 8 (-184002584813056) false = box5498_8_gram18_left := by decide +kernel

private def box5498_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram18_run0 0 0 2 8 (-184002584813056) true).map Grid.toRows)
private def box5498_8_gram18_right : Option (Grid 12) := box5498_8_gram18_rightRows.map Grid.ofRows
private theorem box5498_8_gram18_right_eq : splitChild? row5498Orientation.signs box5498_8_gram18_run0 0 0 2 8 (-184002584813056) true = box5498_8_gram18_right := by decide +kernel

private def box5498_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram18_left.bind (run row5498Orientation.signs 8 0x75b8b582b285b5825362b28565828652))).map Grid.toRows)
private def box5498_8_gram19_run0 : Option (Grid 12) := box5498_8_gram19_run0Rows.map Grid.ofRows
private theorem box5498_8_gram19_run0_eq : (box5498_8_gram18_left.bind (run row5498Orientation.signs 8 0x75b8b582b285b5825362b28565828652)) = box5498_8_gram19_run0 := by decide +kernel

private theorem box5498_8_gram19_run : box5498_8_gram18_left.bind (run row5498Orientation.signs 8 0x75b8b582b285b5825362b28565828652) = box5498_8_gram19_run0 :=
  box5498_8_gram19_run0_eq

private def box5498_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram19_run0 0 0 3 8 (91561698861648) false).map Grid.toRows)
private def box5498_8_gram19_left : Option (Grid 12) := box5498_8_gram19_leftRows.map Grid.ofRows
private theorem box5498_8_gram19_left_eq : splitChild? row5498Orientation.signs box5498_8_gram19_run0 0 0 3 8 (91561698861648) false = box5498_8_gram19_left := by decide +kernel

private def box5498_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram19_run0 0 0 3 8 (91561698861648) true).map Grid.toRows)
private def box5498_8_gram19_right : Option (Grid 12) := box5498_8_gram19_rightRows.map Grid.ofRows
private theorem box5498_8_gram19_right_eq : splitChild? row5498Orientation.signs box5498_8_gram19_run0 0 0 3 8 (91561698861648) true = box5498_8_gram19_right := by decide +kernel

private def box5498_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram19_left.bind (run row5498Orientation.signs 4 0x8532538732855382))).map Grid.toRows)
private def box5498_8_gram20_run0 : Option (Grid 12) := box5498_8_gram20_run0Rows.map Grid.ofRows
private theorem box5498_8_gram20_run0_eq : (box5498_8_gram19_left.bind (run row5498Orientation.signs 4 0x8532538732855382)) = box5498_8_gram20_run0 := by decide +kernel

private theorem box5498_8_gram20_run : box5498_8_gram19_left.bind (run row5498Orientation.signs 4 0x8532538732855382) = box5498_8_gram20_run0 :=
  box5498_8_gram20_run0_eq

def box5498_8_gram20 : Tree 12 := .close 4 0x8532538732855382
private theorem box5498_8_gram20_checked : box5498_8_gram20.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram19_left = true :=
  Tree.checkToFrom_close_eq box5498_8_gram20_run (by decide +kernel)

private def box5498_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram19_right.bind (run row5498Orientation.signs 7 0x538775b8b5825362b28365828632))).map Grid.toRows)
private def box5498_8_gram21_run0 : Option (Grid 12) := box5498_8_gram21_run0Rows.map Grid.ofRows
private theorem box5498_8_gram21_run0_eq : (box5498_8_gram19_right.bind (run row5498Orientation.signs 7 0x538775b8b5825362b28365828632)) = box5498_8_gram21_run0 := by decide +kernel

private theorem box5498_8_gram21_run : box5498_8_gram19_right.bind (run row5498Orientation.signs 7 0x538775b8b5825362b28365828632) = box5498_8_gram21_run0 :=
  box5498_8_gram21_run0_eq

private def box5498_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram21_run0 0 0 2 3 (67215942646566) false).map Grid.toRows)
private def box5498_8_gram21_left : Option (Grid 12) := box5498_8_gram21_leftRows.map Grid.ofRows
private theorem box5498_8_gram21_left_eq : splitChild? row5498Orientation.signs box5498_8_gram21_run0 0 0 2 3 (67215942646566) false = box5498_8_gram21_left := by decide +kernel

private def box5498_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram21_run0 0 0 2 3 (67215942646566) true).map Grid.toRows)
private def box5498_8_gram21_right : Option (Grid 12) := box5498_8_gram21_rightRows.map Grid.ofRows
private theorem box5498_8_gram21_right_eq : splitChild? row5498Orientation.signs box5498_8_gram21_run0 0 0 2 3 (67215942646566) true = box5498_8_gram21_right := by decide +kernel

private def box5498_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram21_left.bind (run row5498Orientation.signs 2 0x32102163))).map Grid.toRows)
private def box5498_8_gram22_run0 : Option (Grid 12) := box5498_8_gram22_run0Rows.map Grid.ofRows
private theorem box5498_8_gram22_run0_eq : (box5498_8_gram21_left.bind (run row5498Orientation.signs 2 0x32102163)) = box5498_8_gram22_run0 := by decide +kernel

private theorem box5498_8_gram22_run : box5498_8_gram21_left.bind (run row5498Orientation.signs 2 0x32102163) = box5498_8_gram22_run0 :=
  box5498_8_gram22_run0_eq

def box5498_8_gram22 : Tree 12 := .close 2 0x32102163
private theorem box5498_8_gram22_checked : box5498_8_gram22.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram21_left = true :=
  Tree.checkToFrom_close_eq box5498_8_gram22_run (by decide +kernel)

private def box5498_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram21_right.bind (run row5498Orientation.signs 8 0x605250325320538750635362506265327560532050635362506265326032))).map Grid.toRows)
private def box5498_8_gram23_run0 : Option (Grid 12) := box5498_8_gram23_run0Rows.map Grid.ofRows
private theorem box5498_8_gram23_run0_eq : (box5498_8_gram21_right.bind (run row5498Orientation.signs 8 0x605250325320538750635362506265327560532050635362506265326032)) = box5498_8_gram23_run0 := by decide +kernel

private def box5498_8_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram23_run0.bind (run row5498Orientation.signs 7 0x6052503253205387506353625062))).map Grid.toRows)
private def box5498_8_gram23_run8 : Option (Grid 12) := box5498_8_gram23_run8Rows.map Grid.ofRows
private theorem box5498_8_gram23_run8_eq : (box5498_8_gram23_run0.bind (run row5498Orientation.signs 7 0x6052503253205387506353625062)) = box5498_8_gram23_run8 := by decide +kernel

private theorem box5498_8_gram23_run : box5498_8_gram21_right.bind (run row5498Orientation.signs 15 0x605250325320538750635362506265327560532050635362506265326032) = box5498_8_gram23_run8 :=
  run_from_eq row5498Orientation.signs 8 7 0x605250325320538750635362506265327560532050635362506265326032 box5498_8_gram23_run0_eq (box5498_8_gram23_run8_eq)

def box5498_8_gram23 : Tree 12 := .close 15 0x605250325320538750635362506265327560532050635362506265326032
private theorem box5498_8_gram23_checked : box5498_8_gram23.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram21_right = true :=
  Tree.checkToFrom_close_eq box5498_8_gram23_run (by decide +kernel)

def box5498_8_gram21 : Tree 12 := .split 7 0x538775b8b5825362b28365828632 2 3 (67215942646566) box5498_8_gram22 box5498_8_gram23
private theorem box5498_8_gram21_checked : box5498_8_gram21.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram19_right = true :=
  Tree.checkToFrom_split_eq box5498_8_gram21_run box5498_8_gram21_left_eq box5498_8_gram21_right_eq box5498_8_gram22_checked box5498_8_gram23_checked

def box5498_8_gram19 : Tree 12 := .split 8 0x75b8b582b285b5825362b28565828652 3 8 (91561698861648) box5498_8_gram20 box5498_8_gram21
private theorem box5498_8_gram19_checked : box5498_8_gram19.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram18_left = true :=
  Tree.checkToFrom_split_eq box5498_8_gram19_run box5498_8_gram19_left_eq box5498_8_gram19_right_eq box5498_8_gram20_checked box5498_8_gram21_checked

private def box5498_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram18_right.bind (run row5498Orientation.signs 2 0x53626582))).map Grid.toRows)
private def box5498_8_gram24_run0 : Option (Grid 12) := box5498_8_gram24_run0Rows.map Grid.ofRows
private theorem box5498_8_gram24_run0_eq : (box5498_8_gram18_right.bind (run row5498Orientation.signs 2 0x53626582)) = box5498_8_gram24_run0 := by decide +kernel

private theorem box5498_8_gram24_run : box5498_8_gram18_right.bind (run row5498Orientation.signs 2 0x53626582) = box5498_8_gram24_run0 :=
  box5498_8_gram24_run0_eq

private def box5498_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram24_run0 0 0 3 8 (91561698861648) false).map Grid.toRows)
private def box5498_8_gram24_left : Option (Grid 12) := box5498_8_gram24_leftRows.map Grid.ofRows
private theorem box5498_8_gram24_left_eq : splitChild? row5498Orientation.signs box5498_8_gram24_run0 0 0 3 8 (91561698861648) false = box5498_8_gram24_left := by decide +kernel

private def box5498_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram24_run0 0 0 3 8 (91561698861648) true).map Grid.toRows)
private def box5498_8_gram24_right : Option (Grid 12) := box5498_8_gram24_rightRows.map Grid.ofRows
private theorem box5498_8_gram24_right_eq : splitChild? row5498Orientation.signs box5498_8_gram24_run0 0 0 3 8 (91561698861648) true = box5498_8_gram24_right := by decide +kernel

private def box5498_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram24_left.bind (run row5498Orientation.signs 2 0x32855382))).map Grid.toRows)
private def box5498_8_gram25_run0 : Option (Grid 12) := box5498_8_gram25_run0Rows.map Grid.ofRows
private theorem box5498_8_gram25_run0_eq : (box5498_8_gram24_left.bind (run row5498Orientation.signs 2 0x32855382)) = box5498_8_gram25_run0 := by decide +kernel

private theorem box5498_8_gram25_run : box5498_8_gram24_left.bind (run row5498Orientation.signs 2 0x32855382) = box5498_8_gram25_run0 :=
  box5498_8_gram25_run0_eq

def box5498_8_gram25 : Tree 12 := .close 2 0x32855382
private theorem box5498_8_gram25_checked : box5498_8_gram25.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram24_left = true :=
  Tree.checkToFrom_close_eq box5498_8_gram25_run (by decide +kernel)

private def box5498_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram24_right.bind (run row5498Orientation.signs 6 0x853232855382536265828632))).map Grid.toRows)
private def box5498_8_gram26_run0 : Option (Grid 12) := box5498_8_gram26_run0Rows.map Grid.ofRows
private theorem box5498_8_gram26_run0_eq : (box5498_8_gram24_right.bind (run row5498Orientation.signs 6 0x853232855382536265828632)) = box5498_8_gram26_run0 := by decide +kernel

private theorem box5498_8_gram26_run : box5498_8_gram24_right.bind (run row5498Orientation.signs 6 0x853232855382536265828632) = box5498_8_gram26_run0 :=
  box5498_8_gram26_run0_eq

def box5498_8_gram26 : Tree 12 := .close 6 0x853232855382536265828632
private theorem box5498_8_gram26_checked : box5498_8_gram26.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram24_right = true :=
  Tree.checkToFrom_close_eq box5498_8_gram26_run (by decide +kernel)

def box5498_8_gram24 : Tree 12 := .split 2 0x53626582 3 8 (91561698861648) box5498_8_gram25 box5498_8_gram26
private theorem box5498_8_gram24_checked : box5498_8_gram24.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram18_right = true :=
  Tree.checkToFrom_split_eq box5498_8_gram24_run box5498_8_gram24_left_eq box5498_8_gram24_right_eq box5498_8_gram25_checked box5498_8_gram26_checked

def box5498_8_gram18 : Tree 12 := .split 4 0x3261613021306032 2 8 (-184002584813056) box5498_8_gram19 box5498_8_gram24
private theorem box5498_8_gram18_checked : box5498_8_gram18.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram17_left = true :=
  Tree.checkToFrom_split_eq box5498_8_gram18_run box5498_8_gram18_left_eq box5498_8_gram18_right_eq box5498_8_gram19_checked box5498_8_gram24_checked

private def box5498_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram17_right.bind (run row5498Orientation.signs 8 0x32106032213032102130321021303210))).map Grid.toRows)
private def box5498_8_gram27_run0 : Option (Grid 12) := box5498_8_gram27_run0Rows.map Grid.ofRows
private theorem box5498_8_gram27_run0_eq : (box5498_8_gram17_right.bind (run row5498Orientation.signs 8 0x32106032213032102130321021303210)) = box5498_8_gram27_run0 := by decide +kernel

private theorem box5498_8_gram27_run : box5498_8_gram17_right.bind (run row5498Orientation.signs 8 0x32106032213032102130321021303210) = box5498_8_gram27_run0 :=
  box5498_8_gram27_run0_eq

private def box5498_8_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram27_run0 0 0 2 8 (-184002584813056) false).map Grid.toRows)
private def box5498_8_gram27_left : Option (Grid 12) := box5498_8_gram27_leftRows.map Grid.ofRows
private theorem box5498_8_gram27_left_eq : splitChild? row5498Orientation.signs box5498_8_gram27_run0 0 0 2 8 (-184002584813056) false = box5498_8_gram27_left := by decide +kernel

private def box5498_8_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram27_run0 0 0 2 8 (-184002584813056) true).map Grid.toRows)
private def box5498_8_gram27_right : Option (Grid 12) := box5498_8_gram27_rightRows.map Grid.ofRows
private theorem box5498_8_gram27_right_eq : splitChild? row5498Orientation.signs box5498_8_gram27_run0 0 0 2 8 (-184002584813056) true = box5498_8_gram27_right := by decide +kernel

private def box5498_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram27_left.bind (run row5498Orientation.signs 8 0x75b8b582b285b582b285b582b285b582b285b582b285536265828652))).map Grid.toRows)
private def box5498_8_gram28_run0 : Option (Grid 12) := box5498_8_gram28_run0Rows.map Grid.ofRows
private theorem box5498_8_gram28_run0_eq : (box5498_8_gram27_left.bind (run row5498Orientation.signs 8 0x75b8b582b285b582b285b582b285b582b285b582b285536265828652)) = box5498_8_gram28_run0 := by decide +kernel

private def box5498_8_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram28_run0.bind (run row5498Orientation.signs 6 0x75b8b582b285b582b285b582))).map Grid.toRows)
private def box5498_8_gram28_run8 : Option (Grid 12) := box5498_8_gram28_run8Rows.map Grid.ofRows
private theorem box5498_8_gram28_run8_eq : (box5498_8_gram28_run0.bind (run row5498Orientation.signs 6 0x75b8b582b285b582b285b582)) = box5498_8_gram28_run8 := by decide +kernel

private theorem box5498_8_gram28_run : box5498_8_gram27_left.bind (run row5498Orientation.signs 14 0x75b8b582b285b582b285b582b285b582b285b582b285536265828652) = box5498_8_gram28_run8 :=
  run_from_eq row5498Orientation.signs 8 6 0x75b8b582b285b582b285b582b285b582b285b582b285536265828652 box5498_8_gram28_run0_eq (box5498_8_gram28_run8_eq)

private def box5498_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram28_run8 0 0 3 8 (91561698861648) false).map Grid.toRows)
private def box5498_8_gram28_left : Option (Grid 12) := box5498_8_gram28_leftRows.map Grid.ofRows
private theorem box5498_8_gram28_left_eq : splitChild? row5498Orientation.signs box5498_8_gram28_run8 0 0 3 8 (91561698861648) false = box5498_8_gram28_left := by decide +kernel

private def box5498_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram28_run8 0 0 3 8 (91561698861648) true).map Grid.toRows)
private def box5498_8_gram28_right : Option (Grid 12) := box5498_8_gram28_rightRows.map Grid.ofRows
private theorem box5498_8_gram28_right_eq : splitChild? row5498Orientation.signs box5498_8_gram28_run8 0 0 3 8 (91561698861648) true = box5498_8_gram28_right := by decide +kernel

private def box5498_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram28_left.bind (run row5498Orientation.signs 1 0x5387))).map Grid.toRows)
private def box5498_8_gram29_run0 : Option (Grid 12) := box5498_8_gram29_run0Rows.map Grid.ofRows
private theorem box5498_8_gram29_run0_eq : (box5498_8_gram28_left.bind (run row5498Orientation.signs 1 0x5387)) = box5498_8_gram29_run0 := by decide +kernel

private theorem box5498_8_gram29_run : box5498_8_gram28_left.bind (run row5498Orientation.signs 1 0x5387) = box5498_8_gram29_run0 :=
  box5498_8_gram29_run0_eq

private def box5498_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram29_run0 0 0 2 8 (-195557695556982) false).map Grid.toRows)
private def box5498_8_gram29_left : Option (Grid 12) := box5498_8_gram29_leftRows.map Grid.ofRows
private theorem box5498_8_gram29_left_eq : splitChild? row5498Orientation.signs box5498_8_gram29_run0 0 0 2 8 (-195557695556982) false = box5498_8_gram29_left := by decide +kernel

private def box5498_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram29_run0 0 0 2 8 (-195557695556982) true).map Grid.toRows)
private def box5498_8_gram29_right : Option (Grid 12) := box5498_8_gram29_rightRows.map Grid.ofRows
private theorem box5498_8_gram29_right_eq : splitChild? row5498Orientation.signs box5498_8_gram29_run0 0 0 2 8 (-195557695556982) true = box5498_8_gram29_right := by decide +kernel

private def box5498_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram29_left.bind (run row5498Orientation.signs 8 0x21b6b285b184b5747483b453432142b8b365b453b582536243814285b2836582816286528632))).map Grid.toRows)
private def box5498_8_gram30_run0 : Option (Grid 12) := box5498_8_gram30_run0Rows.map Grid.ofRows
private theorem box5498_8_gram30_run0_eq : (box5498_8_gram29_left.bind (run row5498Orientation.signs 8 0x21b6b285b184b5747483b453432142b8b365b453b582536243814285b2836582816286528632)) = box5498_8_gram30_run0 := by decide +kernel

private def box5498_8_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram30_run0.bind (run row5498Orientation.signs 8 0x21b6b285b184b5747483b453432142b8b365b453b582))).map Grid.toRows)
private def box5498_8_gram30_run8 : Option (Grid 12) := box5498_8_gram30_run8Rows.map Grid.ofRows
private theorem box5498_8_gram30_run8_eq : (box5498_8_gram30_run0.bind (run row5498Orientation.signs 8 0x21b6b285b184b5747483b453432142b8b365b453b582)) = box5498_8_gram30_run8 := by decide +kernel

private def box5498_8_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram30_run8.bind (run row5498Orientation.signs 3 0x21b6b285b184))).map Grid.toRows)
private def box5498_8_gram30_run16 : Option (Grid 12) := box5498_8_gram30_run16Rows.map Grid.ofRows
private theorem box5498_8_gram30_run16_eq : (box5498_8_gram30_run8.bind (run row5498Orientation.signs 3 0x21b6b285b184)) = box5498_8_gram30_run16 := by decide +kernel

private theorem box5498_8_gram30_run : box5498_8_gram29_left.bind (run row5498Orientation.signs 19 0x21b6b285b184b5747483b453432142b8b365b453b582536243814285b2836582816286528632) = box5498_8_gram30_run16 :=
  run_from_eq row5498Orientation.signs 8 11 0x21b6b285b184b5747483b453432142b8b365b453b582536243814285b2836582816286528632 box5498_8_gram30_run0_eq (run_from_eq row5498Orientation.signs 8 3 0x21b6b285b184b5747483b453432142b8b365b453b582 box5498_8_gram30_run8_eq (box5498_8_gram30_run16_eq))

def box5498_8_gram30 : Tree 12 := .close 19 0x21b6b285b184b5747483b453432142b8b365b453b582536243814285b2836582816286528632
private theorem box5498_8_gram30_checked : box5498_8_gram30.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram29_left = true :=
  Tree.checkToFrom_close_eq box5498_8_gram30_run (by decide +kernel)

private def box5498_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram29_right.bind (run row5498Orientation.signs 8 0x54616451654164314321512064b842b85063b453b58253828632653261325132603243812130b2853285b365b5826582538281628632))).map Grid.toRows)
private def box5498_8_gram31_run0 : Option (Grid 12) := box5498_8_gram31_run0Rows.map Grid.ofRows
private theorem box5498_8_gram31_run0_eq : (box5498_8_gram29_right.bind (run row5498Orientation.signs 8 0x54616451654164314321512064b842b85063b453b58253828632653261325132603243812130b2853285b365b5826582538281628632)) = box5498_8_gram31_run0 := by decide +kernel

private def box5498_8_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram31_run0.bind (run row5498Orientation.signs 8 0x54616451654164314321512064b842b85063b453b58253828632653261325132603243812130))).map Grid.toRows)
private def box5498_8_gram31_run8 : Option (Grid 12) := box5498_8_gram31_run8Rows.map Grid.ofRows
private theorem box5498_8_gram31_run8_eq : (box5498_8_gram31_run0.bind (run row5498Orientation.signs 8 0x54616451654164314321512064b842b85063b453b58253828632653261325132603243812130)) = box5498_8_gram31_run8 := by decide +kernel

private def box5498_8_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram31_run8.bind (run row5498Orientation.signs 8 0x54616451654164314321512064b842b85063b453b582))).map Grid.toRows)
private def box5498_8_gram31_run16 : Option (Grid 12) := box5498_8_gram31_run16Rows.map Grid.ofRows
private theorem box5498_8_gram31_run16_eq : (box5498_8_gram31_run8.bind (run row5498Orientation.signs 8 0x54616451654164314321512064b842b85063b453b582)) = box5498_8_gram31_run16 := by decide +kernel

private def box5498_8_gram31_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram31_run16.bind (run row5498Orientation.signs 3 0x546164516541))).map Grid.toRows)
private def box5498_8_gram31_run24 : Option (Grid 12) := box5498_8_gram31_run24Rows.map Grid.ofRows
private theorem box5498_8_gram31_run24_eq : (box5498_8_gram31_run16.bind (run row5498Orientation.signs 3 0x546164516541)) = box5498_8_gram31_run24 := by decide +kernel

private theorem box5498_8_gram31_run : box5498_8_gram29_right.bind (run row5498Orientation.signs 27 0x54616451654164314321512064b842b85063b453b58253828632653261325132603243812130b2853285b365b5826582538281628632) = box5498_8_gram31_run24 :=
  run_from_eq row5498Orientation.signs 8 19 0x54616451654164314321512064b842b85063b453b58253828632653261325132603243812130b2853285b365b5826582538281628632 box5498_8_gram31_run0_eq (run_from_eq row5498Orientation.signs 8 11 0x54616451654164314321512064b842b85063b453b58253828632653261325132603243812130 box5498_8_gram31_run8_eq (run_from_eq row5498Orientation.signs 8 3 0x54616451654164314321512064b842b85063b453b582 box5498_8_gram31_run16_eq (box5498_8_gram31_run24_eq)))

def box5498_8_gram31 : Tree 12 := .close 27 0x54616451654164314321512064b842b85063b453b58253828632653261325132603243812130b2853285b365b5826582538281628632
private theorem box5498_8_gram31_checked : box5498_8_gram31.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram29_right = true :=
  Tree.checkToFrom_close_eq box5498_8_gram31_run (by decide +kernel)

def box5498_8_gram29 : Tree 12 := .split 1 0x5387 2 8 (-195557695556982) box5498_8_gram30 box5498_8_gram31
private theorem box5498_8_gram29_checked : box5498_8_gram29.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram28_left = true :=
  Tree.checkToFrom_split_eq box5498_8_gram29_run box5498_8_gram29_left_eq box5498_8_gram29_right_eq box5498_8_gram30_checked box5498_8_gram31_checked

private def box5498_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram28_right.bind (run row5498Orientation.signs 8 0xb184b453b1628152615251324351532051205063538775b0b582b06250624381b283658281628632))).map Grid.toRows)
private def box5498_8_gram32_run0 : Option (Grid 12) := box5498_8_gram32_run0Rows.map Grid.ofRows
private theorem box5498_8_gram32_run0_eq : (box5498_8_gram28_right.bind (run row5498Orientation.signs 8 0xb184b453b1628152615251324351532051205063538775b0b582b06250624381b283658281628632)) = box5498_8_gram32_run0 := by decide +kernel

private def box5498_8_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram32_run0.bind (run row5498Orientation.signs 8 0xb184b453b1628152615251324351532051205063538775b0))).map Grid.toRows)
private def box5498_8_gram32_run8 : Option (Grid 12) := box5498_8_gram32_run8Rows.map Grid.ofRows
private theorem box5498_8_gram32_run8_eq : (box5498_8_gram32_run0.bind (run row5498Orientation.signs 8 0xb184b453b1628152615251324351532051205063538775b0)) = box5498_8_gram32_run8 := by decide +kernel

private def box5498_8_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram32_run8.bind (run row5498Orientation.signs 4 0xb184b453b1628152))).map Grid.toRows)
private def box5498_8_gram32_run16 : Option (Grid 12) := box5498_8_gram32_run16Rows.map Grid.ofRows
private theorem box5498_8_gram32_run16_eq : (box5498_8_gram32_run8.bind (run row5498Orientation.signs 4 0xb184b453b1628152)) = box5498_8_gram32_run16 := by decide +kernel

private theorem box5498_8_gram32_run : box5498_8_gram28_right.bind (run row5498Orientation.signs 20 0xb184b453b1628152615251324351532051205063538775b0b582b06250624381b283658281628632) = box5498_8_gram32_run16 :=
  run_from_eq row5498Orientation.signs 8 12 0xb184b453b1628152615251324351532051205063538775b0b582b06250624381b283658281628632 box5498_8_gram32_run0_eq (run_from_eq row5498Orientation.signs 8 4 0xb184b453b1628152615251324351532051205063538775b0 box5498_8_gram32_run8_eq (box5498_8_gram32_run16_eq))

def box5498_8_gram32 : Tree 12 := .close 20 0xb184b453b1628152615251324351532051205063538775b0b582b06250624381b283658281628632
private theorem box5498_8_gram32_checked : box5498_8_gram32.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram28_right = true :=
  Tree.checkToFrom_close_eq box5498_8_gram32_run (by decide +kernel)

def box5498_8_gram28 : Tree 12 := .split 14 0x75b8b582b285b582b285b582b285b582b285b582b285536265828652 3 8 (91561698861648) box5498_8_gram29 box5498_8_gram32
private theorem box5498_8_gram28_checked : box5498_8_gram28.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram27_left = true :=
  Tree.checkToFrom_split_eq box5498_8_gram28_run box5498_8_gram28_left_eq box5498_8_gram28_right_eq box5498_8_gram29_checked box5498_8_gram32_checked

private def box5498_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram27_right.bind (run row5498Orientation.signs 8 0xb062b2854031438153628132658281628632))).map Grid.toRows)
private def box5498_8_gram33_run0 : Option (Grid 12) := box5498_8_gram33_run0Rows.map Grid.ofRows
private theorem box5498_8_gram33_run0_eq : (box5498_8_gram27_right.bind (run row5498Orientation.signs 8 0xb062b2854031438153628132658281628632)) = box5498_8_gram33_run0 := by decide +kernel

private def box5498_8_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram33_run0.bind (run row5498Orientation.signs 1 0xb062))).map Grid.toRows)
private def box5498_8_gram33_run8 : Option (Grid 12) := box5498_8_gram33_run8Rows.map Grid.ofRows
private theorem box5498_8_gram33_run8_eq : (box5498_8_gram33_run0.bind (run row5498Orientation.signs 1 0xb062)) = box5498_8_gram33_run8 := by decide +kernel

private theorem box5498_8_gram33_run : box5498_8_gram27_right.bind (run row5498Orientation.signs 9 0xb062b2854031438153628132658281628632) = box5498_8_gram33_run8 :=
  run_from_eq row5498Orientation.signs 8 1 0xb062b2854031438153628132658281628632 box5498_8_gram33_run0_eq (box5498_8_gram33_run8_eq)

private def box5498_8_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram33_run8 0 0 3 8 (91561698861648) false).map Grid.toRows)
private def box5498_8_gram33_left : Option (Grid 12) := box5498_8_gram33_leftRows.map Grid.ofRows
private theorem box5498_8_gram33_left_eq : splitChild? row5498Orientation.signs box5498_8_gram33_run8 0 0 3 8 (91561698861648) false = box5498_8_gram33_left := by decide +kernel

private def box5498_8_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram33_run8 0 0 3 8 (91561698861648) true).map Grid.toRows)
private def box5498_8_gram33_right : Option (Grid 12) := box5498_8_gram33_rightRows.map Grid.ofRows
private theorem box5498_8_gram33_right_eq : splitChild? row5498Orientation.signs box5498_8_gram33_run8 0 0 3 8 (91561698861648) true = box5498_8_gram33_right := by decide +kernel

private def box5498_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram33_left.bind (run row5498Orientation.signs 8 0x853253877543438153877483538281324381))).map Grid.toRows)
private def box5498_8_gram34_run0 : Option (Grid 12) := box5498_8_gram34_run0Rows.map Grid.ofRows
private theorem box5498_8_gram34_run0_eq : (box5498_8_gram33_left.bind (run row5498Orientation.signs 8 0x853253877543438153877483538281324381)) = box5498_8_gram34_run0 := by decide +kernel

private def box5498_8_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram34_run0.bind (run row5498Orientation.signs 1 0x8532))).map Grid.toRows)
private def box5498_8_gram34_run8 : Option (Grid 12) := box5498_8_gram34_run8Rows.map Grid.ofRows
private theorem box5498_8_gram34_run8_eq : (box5498_8_gram34_run0.bind (run row5498Orientation.signs 1 0x8532)) = box5498_8_gram34_run8 := by decide +kernel

private theorem box5498_8_gram34_run : box5498_8_gram33_left.bind (run row5498Orientation.signs 9 0x853253877543438153877483538281324381) = box5498_8_gram34_run8 :=
  run_from_eq row5498Orientation.signs 8 1 0x853253877543438153877483538281324381 box5498_8_gram34_run0_eq (box5498_8_gram34_run8_eq)

def box5498_8_gram34 : Tree 12 := .close 9 0x853253877543438153877483538281324381
private theorem box5498_8_gram34_checked : box5498_8_gram34.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram33_left = true :=
  Tree.checkToFrom_close_eq box5498_8_gram34_run (by decide +kernel)

private def box5498_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram33_right.bind (run row5498Orientation.signs 8 0x54324321423042b85387b285b5747483754340314321b47042b874834381b4707483b283428381324381))).map Grid.toRows)
private def box5498_8_gram35_run0 : Option (Grid 12) := box5498_8_gram35_run0Rows.map Grid.ofRows
private theorem box5498_8_gram35_run0_eq : (box5498_8_gram33_right.bind (run row5498Orientation.signs 8 0x54324321423042b85387b285b5747483754340314321b47042b874834381b4707483b283428381324381)) = box5498_8_gram35_run0 := by decide +kernel

private def box5498_8_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram35_run0.bind (run row5498Orientation.signs 8 0x54324321423042b85387b285b5747483754340314321b47042b8))).map Grid.toRows)
private def box5498_8_gram35_run8 : Option (Grid 12) := box5498_8_gram35_run8Rows.map Grid.ofRows
private theorem box5498_8_gram35_run8_eq : (box5498_8_gram35_run0.bind (run row5498Orientation.signs 8 0x54324321423042b85387b285b5747483754340314321b47042b8)) = box5498_8_gram35_run8 := by decide +kernel

private def box5498_8_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram35_run8.bind (run row5498Orientation.signs 5 0x54324321423042b85387))).map Grid.toRows)
private def box5498_8_gram35_run16 : Option (Grid 12) := box5498_8_gram35_run16Rows.map Grid.ofRows
private theorem box5498_8_gram35_run16_eq : (box5498_8_gram35_run8.bind (run row5498Orientation.signs 5 0x54324321423042b85387)) = box5498_8_gram35_run16 := by decide +kernel

private theorem box5498_8_gram35_run : box5498_8_gram33_right.bind (run row5498Orientation.signs 21 0x54324321423042b85387b285b5747483754340314321b47042b874834381b4707483b283428381324381) = box5498_8_gram35_run16 :=
  run_from_eq row5498Orientation.signs 8 13 0x54324321423042b85387b285b5747483754340314321b47042b874834381b4707483b283428381324381 box5498_8_gram35_run0_eq (run_from_eq row5498Orientation.signs 8 5 0x54324321423042b85387b285b5747483754340314321b47042b8 box5498_8_gram35_run8_eq (box5498_8_gram35_run16_eq))

def box5498_8_gram35 : Tree 12 := .close 21 0x54324321423042b85387b285b5747483754340314321b47042b874834381b4707483b283428381324381
private theorem box5498_8_gram35_checked : box5498_8_gram35.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram33_right = true :=
  Tree.checkToFrom_close_eq box5498_8_gram35_run (by decide +kernel)

def box5498_8_gram33 : Tree 12 := .split 9 0xb062b2854031438153628132658281628632 3 8 (91561698861648) box5498_8_gram34 box5498_8_gram35
private theorem box5498_8_gram33_checked : box5498_8_gram33.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram27_right = true :=
  Tree.checkToFrom_split_eq box5498_8_gram33_run box5498_8_gram33_left_eq box5498_8_gram33_right_eq box5498_8_gram34_checked box5498_8_gram35_checked

def box5498_8_gram27 : Tree 12 := .split 8 0x32106032213032102130321021303210 2 8 (-184002584813056) box5498_8_gram28 box5498_8_gram33
private theorem box5498_8_gram27_checked : box5498_8_gram27.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram17_right = true :=
  Tree.checkToFrom_split_eq box5498_8_gram27_run box5498_8_gram27_left_eq box5498_8_gram27_right_eq box5498_8_gram28_checked box5498_8_gram33_checked

def box5498_8_gram17 : Tree 12 := .split 1 0x5387 2 3 (82735117254352) box5498_8_gram18 box5498_8_gram27
private theorem box5498_8_gram17_checked : box5498_8_gram17.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box5498_8_gram17_run box5498_8_gram17_left_eq box5498_8_gram17_right_eq box5498_8_gram18_checked box5498_8_gram27_checked

def box5498_8_gram3 : Tree 12 := .split 1 0x8652 3 8 (68451477373796) box5498_8_gram4 box5498_8_gram17
private theorem box5498_8_gram3_checked : box5498_8_gram3.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box5498_8_gram3_run box5498_8_gram3_left_eq box5498_8_gram3_right_eq box5498_8_gram4_checked box5498_8_gram17_checked

private theorem box5498_8_gram36_run : box5498_8_gram2_right.bind (run row5498Orientation.signs 0 0x0) = box5498_8_gram2_right :=
  run_from_zero row5498Orientation.signs 0 box5498_8_gram2_right

private def box5498_8_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram2_right 0 0 3 8 (68451477373796) false).map Grid.toRows)
private def box5498_8_gram36_left : Option (Grid 12) := box5498_8_gram36_leftRows.map Grid.ofRows
private theorem box5498_8_gram36_left_eq : splitChild? row5498Orientation.signs box5498_8_gram2_right 0 0 3 8 (68451477373796) false = box5498_8_gram36_left := by decide +kernel

private def box5498_8_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram2_right 0 0 3 8 (68451477373796) true).map Grid.toRows)
private def box5498_8_gram36_right : Option (Grid 12) := box5498_8_gram36_rightRows.map Grid.ofRows
private theorem box5498_8_gram36_right_eq : splitChild? row5498Orientation.signs box5498_8_gram2_right 0 0 3 8 (68451477373796) true = box5498_8_gram36_right := by decide +kernel

private def box5498_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram36_left.bind (run row5498Orientation.signs 2 0x53878073))).map Grid.toRows)
private def box5498_8_gram37_run0 : Option (Grid 12) := box5498_8_gram37_run0Rows.map Grid.ofRows
private theorem box5498_8_gram37_run0_eq : (box5498_8_gram36_left.bind (run row5498Orientation.signs 2 0x53878073)) = box5498_8_gram37_run0 := by decide +kernel

private theorem box5498_8_gram37_run : box5498_8_gram36_left.bind (run row5498Orientation.signs 2 0x53878073) = box5498_8_gram37_run0 :=
  box5498_8_gram37_run0_eq

private def box5498_8_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram37_run0 0 0 2 3 (82735117254352) false).map Grid.toRows)
private def box5498_8_gram37_left : Option (Grid 12) := box5498_8_gram37_leftRows.map Grid.ofRows
private theorem box5498_8_gram37_left_eq : splitChild? row5498Orientation.signs box5498_8_gram37_run0 0 0 2 3 (82735117254352) false = box5498_8_gram37_left := by decide +kernel

private def box5498_8_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram37_run0 0 0 2 3 (82735117254352) true).map Grid.toRows)
private def box5498_8_gram37_right : Option (Grid 12) := box5498_8_gram37_rightRows.map Grid.ofRows
private theorem box5498_8_gram37_right_eq : splitChild? row5498Orientation.signs box5498_8_gram37_run0 0 0 2 3 (82735117254352) true = box5498_8_gram37_right := by decide +kernel

private def box5498_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram37_left.bind (run row5498Orientation.signs 8 0x506272312130718365828132603232612130))).map Grid.toRows)
private def box5498_8_gram38_run0 : Option (Grid 12) := box5498_8_gram38_run0Rows.map Grid.ofRows
private theorem box5498_8_gram38_run0_eq : (box5498_8_gram37_left.bind (run row5498Orientation.signs 8 0x506272312130718365828132603232612130)) = box5498_8_gram38_run0 := by decide +kernel

private def box5498_8_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram38_run0.bind (run row5498Orientation.signs 1 0x5062))).map Grid.toRows)
private def box5498_8_gram38_run8 : Option (Grid 12) := box5498_8_gram38_run8Rows.map Grid.ofRows
private theorem box5498_8_gram38_run8_eq : (box5498_8_gram38_run0.bind (run row5498Orientation.signs 1 0x5062)) = box5498_8_gram38_run8 := by decide +kernel

private theorem box5498_8_gram38_run : box5498_8_gram37_left.bind (run row5498Orientation.signs 9 0x506272312130718365828132603232612130) = box5498_8_gram38_run8 :=
  run_from_eq row5498Orientation.signs 8 1 0x506272312130718365828132603232612130 box5498_8_gram38_run0_eq (box5498_8_gram38_run8_eq)

private def box5498_8_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram38_run8 0 0 2 8 (-137782141837352) false).map Grid.toRows)
private def box5498_8_gram38_left : Option (Grid 12) := box5498_8_gram38_leftRows.map Grid.ofRows
private theorem box5498_8_gram38_left_eq : splitChild? row5498Orientation.signs box5498_8_gram38_run8 0 0 2 8 (-137782141837352) false = box5498_8_gram38_left := by decide +kernel

private def box5498_8_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram38_run8 0 0 2 8 (-137782141837352) true).map Grid.toRows)
private def box5498_8_gram38_right : Option (Grid 12) := box5498_8_gram38_rightRows.map Grid.ofRows
private theorem box5498_8_gram38_right_eq : splitChild? row5498Orientation.signs box5498_8_gram38_run8 0 0 2 8 (-137782141837352) true = box5498_8_gram38_right := by decide +kernel

private def box5498_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram38_left.bind (run row5498Orientation.signs 7 0x7231213072853285758353825320))).map Grid.toRows)
private def box5498_8_gram39_run0 : Option (Grid 12) := box5498_8_gram39_run0Rows.map Grid.ofRows
private theorem box5498_8_gram39_run0_eq : (box5498_8_gram38_left.bind (run row5498Orientation.signs 7 0x7231213072853285758353825320)) = box5498_8_gram39_run0 := by decide +kernel

private theorem box5498_8_gram39_run : box5498_8_gram38_left.bind (run row5498Orientation.signs 7 0x7231213072853285758353825320) = box5498_8_gram39_run0 :=
  box5498_8_gram39_run0_eq

def box5498_8_gram39 : Tree 12 := .close 7 0x7231213072853285758353825320
private theorem box5498_8_gram39_checked : box5498_8_gram39.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram38_left = true :=
  Tree.checkToFrom_close_eq box5498_8_gram39_run (by decide +kernel)

private def box5498_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram38_right.bind (run row5498Orientation.signs 4 0x7285758353825320))).map Grid.toRows)
private def box5498_8_gram40_run0 : Option (Grid 12) := box5498_8_gram40_run0Rows.map Grid.ofRows
private theorem box5498_8_gram40_run0_eq : (box5498_8_gram38_right.bind (run row5498Orientation.signs 4 0x7285758353825320)) = box5498_8_gram40_run0 := by decide +kernel

private theorem box5498_8_gram40_run : box5498_8_gram38_right.bind (run row5498Orientation.signs 4 0x7285758353825320) = box5498_8_gram40_run0 :=
  box5498_8_gram40_run0_eq

def box5498_8_gram40 : Tree 12 := .close 4 0x7285758353825320
private theorem box5498_8_gram40_checked : box5498_8_gram40.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram38_right = true :=
  Tree.checkToFrom_close_eq box5498_8_gram40_run (by decide +kernel)

def box5498_8_gram38 : Tree 12 := .split 9 0x506272312130718365828132603232612130 2 8 (-137782141837352) box5498_8_gram39 box5498_8_gram40
private theorem box5498_8_gram38_checked : box5498_8_gram38.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram37_left = true :=
  Tree.checkToFrom_split_eq box5498_8_gram38_run box5498_8_gram38_left_eq box5498_8_gram38_right_eq box5498_8_gram39_checked box5498_8_gram40_checked

private def box5498_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram37_right.bind (run row5498Orientation.signs 8 0x42b8b49774834381823080323210806281326032213032102130))).map Grid.toRows)
private def box5498_8_gram41_run0 : Option (Grid 12) := box5498_8_gram41_run0Rows.map Grid.ofRows
private theorem box5498_8_gram41_run0_eq : (box5498_8_gram37_right.bind (run row5498Orientation.signs 8 0x42b8b49774834381823080323210806281326032213032102130)) = box5498_8_gram41_run0 := by decide +kernel

private def box5498_8_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram41_run0.bind (run row5498Orientation.signs 5 0x42b8b497748343818230))).map Grid.toRows)
private def box5498_8_gram41_run8 : Option (Grid 12) := box5498_8_gram41_run8Rows.map Grid.ofRows
private theorem box5498_8_gram41_run8_eq : (box5498_8_gram41_run0.bind (run row5498Orientation.signs 5 0x42b8b497748343818230)) = box5498_8_gram41_run8 := by decide +kernel

private theorem box5498_8_gram41_run : box5498_8_gram37_right.bind (run row5498Orientation.signs 13 0x42b8b49774834381823080323210806281326032213032102130) = box5498_8_gram41_run8 :=
  run_from_eq row5498Orientation.signs 8 5 0x42b8b49774834381823080323210806281326032213032102130 box5498_8_gram41_run0_eq (box5498_8_gram41_run8_eq)

private def box5498_8_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram41_run8 0 0 3 8 (45341255885944) false).map Grid.toRows)
private def box5498_8_gram41_left : Option (Grid 12) := box5498_8_gram41_leftRows.map Grid.ofRows
private theorem box5498_8_gram41_left_eq : splitChild? row5498Orientation.signs box5498_8_gram41_run8 0 0 3 8 (45341255885944) false = box5498_8_gram41_left := by decide +kernel

private def box5498_8_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram41_run8 0 0 3 8 (45341255885944) true).map Grid.toRows)
private def box5498_8_gram41_right : Option (Grid 12) := box5498_8_gram41_rightRows.map Grid.ofRows
private theorem box5498_8_gram41_right_eq : splitChild? row5498Orientation.signs box5498_8_gram41_run8 0 0 3 8 (45341255885944) true = box5498_8_gram41_right := by decide +kernel

private def box5498_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram41_left.bind (run row5498Orientation.signs 2 0x80738032))).map Grid.toRows)
private def box5498_8_gram42_run0 : Option (Grid 12) := box5498_8_gram42_run0Rows.map Grid.ofRows
private theorem box5498_8_gram42_run0_eq : (box5498_8_gram41_left.bind (run row5498Orientation.signs 2 0x80738032)) = box5498_8_gram42_run0 := by decide +kernel

private theorem box5498_8_gram42_run : box5498_8_gram41_left.bind (run row5498Orientation.signs 2 0x80738032) = box5498_8_gram42_run0 :=
  box5498_8_gram42_run0_eq

def box5498_8_gram42 : Tree 12 := .close 2 0x80738032
private theorem box5498_8_gram42_checked : box5498_8_gram42.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram41_left = true :=
  Tree.checkToFrom_close_eq box5498_8_gram42_run (by decide +kernel)

private def box5498_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram41_right.bind (run row5498Orientation.signs 5 0x32414283438182308130))).map Grid.toRows)
private def box5498_8_gram43_run0 : Option (Grid 12) := box5498_8_gram43_run0Rows.map Grid.ofRows
private theorem box5498_8_gram43_run0_eq : (box5498_8_gram41_right.bind (run row5498Orientation.signs 5 0x32414283438182308130)) = box5498_8_gram43_run0 := by decide +kernel

private theorem box5498_8_gram43_run : box5498_8_gram41_right.bind (run row5498Orientation.signs 5 0x32414283438182308130) = box5498_8_gram43_run0 :=
  box5498_8_gram43_run0_eq

def box5498_8_gram43 : Tree 12 := .close 5 0x32414283438182308130
private theorem box5498_8_gram43_checked : box5498_8_gram43.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram41_right = true :=
  Tree.checkToFrom_close_eq box5498_8_gram43_run (by decide +kernel)

def box5498_8_gram41 : Tree 12 := .split 13 0x42b8b49774834381823080323210806281326032213032102130 3 8 (45341255885944) box5498_8_gram42 box5498_8_gram43
private theorem box5498_8_gram41_checked : box5498_8_gram41.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram37_right = true :=
  Tree.checkToFrom_split_eq box5498_8_gram41_run box5498_8_gram41_left_eq box5498_8_gram41_right_eq box5498_8_gram42_checked box5498_8_gram43_checked

def box5498_8_gram37 : Tree 12 := .split 2 0x53878073 2 3 (82735117254352) box5498_8_gram38 box5498_8_gram41
private theorem box5498_8_gram37_checked : box5498_8_gram37.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram36_left = true :=
  Tree.checkToFrom_split_eq box5498_8_gram37_run box5498_8_gram37_left_eq box5498_8_gram37_right_eq box5498_8_gram38_checked box5498_8_gram41_checked

private theorem box5498_8_gram44_run : box5498_8_gram36_right.bind (run row5498Orientation.signs 0 0x0) = box5498_8_gram36_right :=
  run_from_zero row5498Orientation.signs 0 box5498_8_gram36_right

private def box5498_8_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram36_right 0 0 2 3 (82735117254352) false).map Grid.toRows)
private def box5498_8_gram44_left : Option (Grid 12) := box5498_8_gram44_leftRows.map Grid.ofRows
private theorem box5498_8_gram44_left_eq : splitChild? row5498Orientation.signs box5498_8_gram36_right 0 0 2 3 (82735117254352) false = box5498_8_gram44_left := by decide +kernel

private def box5498_8_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram36_right 0 0 2 3 (82735117254352) true).map Grid.toRows)
private def box5498_8_gram44_right : Option (Grid 12) := box5498_8_gram44_rightRows.map Grid.ofRows
private theorem box5498_8_gram44_right_eq : splitChild? row5498Orientation.signs box5498_8_gram36_right 0 0 2 3 (82735117254352) true = box5498_8_gram44_right := by decide +kernel

private def box5498_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram44_left.bind (run row5498Orientation.signs 8 0x723140312130748371838132438132612130506281323261613021306582863260323261613021306032))).map Grid.toRows)
private def box5498_8_gram45_run0 : Option (Grid 12) := box5498_8_gram45_run0Rows.map Grid.ofRows
private theorem box5498_8_gram45_run0_eq : (box5498_8_gram44_left.bind (run row5498Orientation.signs 8 0x723140312130748371838132438132612130506281323261613021306582863260323261613021306032)) = box5498_8_gram45_run0 := by decide +kernel

private def box5498_8_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram45_run0.bind (run row5498Orientation.signs 8 0x7231403121307483718381324381326121305062813232616130))).map Grid.toRows)
private def box5498_8_gram45_run8 : Option (Grid 12) := box5498_8_gram45_run8Rows.map Grid.ofRows
private theorem box5498_8_gram45_run8_eq : (box5498_8_gram45_run0.bind (run row5498Orientation.signs 8 0x7231403121307483718381324381326121305062813232616130)) = box5498_8_gram45_run8 := by decide +kernel

private def box5498_8_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram45_run8.bind (run row5498Orientation.signs 5 0x72314031213074837183))).map Grid.toRows)
private def box5498_8_gram45_run16 : Option (Grid 12) := box5498_8_gram45_run16Rows.map Grid.ofRows
private theorem box5498_8_gram45_run16_eq : (box5498_8_gram45_run8.bind (run row5498Orientation.signs 5 0x72314031213074837183)) = box5498_8_gram45_run16 := by decide +kernel

private theorem box5498_8_gram45_run : box5498_8_gram44_left.bind (run row5498Orientation.signs 21 0x723140312130748371838132438132612130506281323261613021306582863260323261613021306032) = box5498_8_gram45_run16 :=
  run_from_eq row5498Orientation.signs 8 13 0x723140312130748371838132438132612130506281323261613021306582863260323261613021306032 box5498_8_gram45_run0_eq (run_from_eq row5498Orientation.signs 8 5 0x7231403121307483718381324381326121305062813232616130 box5498_8_gram45_run8_eq (box5498_8_gram45_run16_eq))

private def box5498_8_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram45_run16 0 0 2 8 (-137782141837352) false).map Grid.toRows)
private def box5498_8_gram45_left : Option (Grid 12) := box5498_8_gram45_leftRows.map Grid.ofRows
private theorem box5498_8_gram45_left_eq : splitChild? row5498Orientation.signs box5498_8_gram45_run16 0 0 2 8 (-137782141837352) false = box5498_8_gram45_left := by decide +kernel

private def box5498_8_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram45_run16 0 0 2 8 (-137782141837352) true).map Grid.toRows)
private def box5498_8_gram45_right : Option (Grid 12) := box5498_8_gram45_rightRows.map Grid.ofRows
private theorem box5498_8_gram45_right_eq : splitChild? row5498Orientation.signs box5498_8_gram45_run16 0 0 2 8 (-137782141837352) true = box5498_8_gram45_right := by decide +kernel

private def box5498_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram45_left.bind (run row5498Orientation.signs 6 0x825353825362538765827540))).map Grid.toRows)
private def box5498_8_gram46_run0 : Option (Grid 12) := box5498_8_gram46_run0Rows.map Grid.ofRows
private theorem box5498_8_gram46_run0_eq : (box5498_8_gram45_left.bind (run row5498Orientation.signs 6 0x825353825362538765827540)) = box5498_8_gram46_run0 := by decide +kernel

private theorem box5498_8_gram46_run : box5498_8_gram45_left.bind (run row5498Orientation.signs 6 0x825353825362538765827540) = box5498_8_gram46_run0 :=
  box5498_8_gram46_run0_eq

def box5498_8_gram46 : Tree 12 := .close 6 0x825353825362538765827540
private theorem box5498_8_gram46_checked : box5498_8_gram46.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram45_left = true :=
  Tree.checkToFrom_close_eq box5498_8_gram46_run (by decide +kernel)

private def box5498_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram45_right.bind (run row5498Orientation.signs 6 0x832121303287728572837540))).map Grid.toRows)
private def box5498_8_gram47_run0 : Option (Grid 12) := box5498_8_gram47_run0Rows.map Grid.ofRows
private theorem box5498_8_gram47_run0_eq : (box5498_8_gram45_right.bind (run row5498Orientation.signs 6 0x832121303287728572837540)) = box5498_8_gram47_run0 := by decide +kernel

private theorem box5498_8_gram47_run : box5498_8_gram45_right.bind (run row5498Orientation.signs 6 0x832121303287728572837540) = box5498_8_gram47_run0 :=
  box5498_8_gram47_run0_eq

def box5498_8_gram47 : Tree 12 := .close 6 0x832121303287728572837540
private theorem box5498_8_gram47_checked : box5498_8_gram47.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram45_right = true :=
  Tree.checkToFrom_close_eq box5498_8_gram47_run (by decide +kernel)

def box5498_8_gram45 : Tree 12 := .split 21 0x723140312130748371838132438132612130506281323261613021306582863260323261613021306032 2 8 (-137782141837352) box5498_8_gram46 box5498_8_gram47
private theorem box5498_8_gram45_checked : box5498_8_gram45.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram44_left = true :=
  Tree.checkToFrom_split_eq box5498_8_gram45_run box5498_8_gram45_left_eq box5498_8_gram45_right_eq box5498_8_gram46_checked box5498_8_gram47_checked

private def box5498_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram44_right.bind (run row5498Orientation.signs 8 0x2130321074835062403143816582863281326032213032102130321081622130))).map Grid.toRows)
private def box5498_8_gram48_run0 : Option (Grid 12) := box5498_8_gram48_run0Rows.map Grid.ofRows
private theorem box5498_8_gram48_run0_eq : (box5498_8_gram44_right.bind (run row5498Orientation.signs 8 0x2130321074835062403143816582863281326032213032102130321081622130)) = box5498_8_gram48_run0 := by decide +kernel

private def box5498_8_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram48_run0.bind (run row5498Orientation.signs 8 0x21303210748350624031438165828632))).map Grid.toRows)
private def box5498_8_gram48_run8 : Option (Grid 12) := box5498_8_gram48_run8Rows.map Grid.ofRows
private theorem box5498_8_gram48_run8_eq : (box5498_8_gram48_run0.bind (run row5498Orientation.signs 8 0x21303210748350624031438165828632)) = box5498_8_gram48_run8 := by decide +kernel

private theorem box5498_8_gram48_run : box5498_8_gram44_right.bind (run row5498Orientation.signs 16 0x2130321074835062403143816582863281326032213032102130321081622130) = box5498_8_gram48_run8 :=
  run_from_eq row5498Orientation.signs 8 8 0x2130321074835062403143816582863281326032213032102130321081622130 box5498_8_gram48_run0_eq (box5498_8_gram48_run8_eq)

private def box5498_8_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram48_run8 0 0 2 8 (-137782141837352) false).map Grid.toRows)
private def box5498_8_gram48_left : Option (Grid 12) := box5498_8_gram48_leftRows.map Grid.ofRows
private theorem box5498_8_gram48_left_eq : splitChild? row5498Orientation.signs box5498_8_gram48_run8 0 0 2 8 (-137782141837352) false = box5498_8_gram48_left := by decide +kernel

private def box5498_8_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram48_run8 0 0 2 8 (-137782141837352) true).map Grid.toRows)
private def box5498_8_gram48_right : Option (Grid 12) := box5498_8_gram48_rightRows.map Grid.ofRows
private theorem box5498_8_gram48_right_eq : splitChild? row5498Orientation.signs box5498_8_gram48_run8 0 0 2 8 (-137782141837352) true = box5498_8_gram48_right := by decide +kernel

private def box5498_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram48_left.bind (run row5498Orientation.signs 8 0x32858253538253625387658286327540))).map Grid.toRows)
private def box5498_8_gram49_run0 : Option (Grid 12) := box5498_8_gram49_run0Rows.map Grid.ofRows
private theorem box5498_8_gram49_run0_eq : (box5498_8_gram48_left.bind (run row5498Orientation.signs 8 0x32858253538253625387658286327540)) = box5498_8_gram49_run0 := by decide +kernel

private theorem box5498_8_gram49_run : box5498_8_gram48_left.bind (run row5498Orientation.signs 8 0x32858253538253625387658286327540) = box5498_8_gram49_run0 :=
  box5498_8_gram49_run0_eq

def box5498_8_gram49 : Tree 12 := .close 8 0x32858253538253625387658286327540
private theorem box5498_8_gram49_checked : box5498_8_gram49.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram48_left = true :=
  Tree.checkToFrom_close_eq box5498_8_gram49_run (by decide +kernel)

private def box5498_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram48_right.bind (run row5498Orientation.signs 2 0x83218132))).map Grid.toRows)
private def box5498_8_gram50_run0 : Option (Grid 12) := box5498_8_gram50_run0Rows.map Grid.ofRows
private theorem box5498_8_gram50_run0_eq : (box5498_8_gram48_right.bind (run row5498Orientation.signs 2 0x83218132)) = box5498_8_gram50_run0 := by decide +kernel

private theorem box5498_8_gram50_run : box5498_8_gram48_right.bind (run row5498Orientation.signs 2 0x83218132) = box5498_8_gram50_run0 :=
  box5498_8_gram50_run0_eq

def box5498_8_gram50 : Tree 12 := .close 2 0x83218132
private theorem box5498_8_gram50_checked : box5498_8_gram50.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram48_right = true :=
  Tree.checkToFrom_close_eq box5498_8_gram50_run (by decide +kernel)

def box5498_8_gram48 : Tree 12 := .split 16 0x2130321074835062403143816582863281326032213032102130321081622130 2 8 (-137782141837352) box5498_8_gram49 box5498_8_gram50
private theorem box5498_8_gram48_checked : box5498_8_gram48.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram44_right = true :=
  Tree.checkToFrom_split_eq box5498_8_gram48_run box5498_8_gram48_left_eq box5498_8_gram48_right_eq box5498_8_gram49_checked box5498_8_gram50_checked

def box5498_8_gram44 : Tree 12 := .split 0 0x0 2 3 (82735117254352) box5498_8_gram45 box5498_8_gram48
private theorem box5498_8_gram44_checked : box5498_8_gram44.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram36_right = true :=
  Tree.checkToFrom_split_eq box5498_8_gram44_run box5498_8_gram44_left_eq box5498_8_gram44_right_eq box5498_8_gram45_checked box5498_8_gram48_checked

def box5498_8_gram36 : Tree 12 := .split 0 0x0 3 8 (68451477373796) box5498_8_gram37 box5498_8_gram44
private theorem box5498_8_gram36_checked : box5498_8_gram36.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box5498_8_gram36_run box5498_8_gram36_left_eq box5498_8_gram36_right_eq box5498_8_gram37_checked box5498_8_gram44_checked

def box5498_8_gram2 : Tree 12 := .split 0 0x0 2 8 (-160892363325204) box5498_8_gram3 box5498_8_gram36
private theorem box5498_8_gram2_checked : box5498_8_gram2.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box5498_8_gram2_run box5498_8_gram2_left_eq box5498_8_gram2_right_eq box5498_8_gram3_checked box5498_8_gram36_checked

private theorem box5498_8_gram51_run : box5498_8_gram1_right.bind (run row5498Orientation.signs 0 0x0) = box5498_8_gram1_right :=
  run_from_zero row5498Orientation.signs 0 box5498_8_gram1_right

private def box5498_8_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram1_right 0 0 2 8 (-160892363325204) false).map Grid.toRows)
private def box5498_8_gram51_left : Option (Grid 12) := box5498_8_gram51_leftRows.map Grid.ofRows
private theorem box5498_8_gram51_left_eq : splitChild? row5498Orientation.signs box5498_8_gram1_right 0 0 2 8 (-160892363325204) false = box5498_8_gram51_left := by decide +kernel

private def box5498_8_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram1_right 0 0 2 8 (-160892363325204) true).map Grid.toRows)
private def box5498_8_gram51_right : Option (Grid 12) := box5498_8_gram51_rightRows.map Grid.ofRows
private theorem box5498_8_gram51_right_eq : splitChild? row5498Orientation.signs box5498_8_gram1_right 0 0 2 8 (-160892363325204) true = box5498_8_gram51_right := by decide +kernel

private def box5498_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram51_left.bind (run row5498Orientation.signs 2 0x42858652))).map Grid.toRows)
private def box5498_8_gram52_run0 : Option (Grid 12) := box5498_8_gram52_run0Rows.map Grid.ofRows
private theorem box5498_8_gram52_run0_eq : (box5498_8_gram51_left.bind (run row5498Orientation.signs 2 0x42858652)) = box5498_8_gram52_run0 := by decide +kernel

private theorem box5498_8_gram52_run : box5498_8_gram51_left.bind (run row5498Orientation.signs 2 0x42858652) = box5498_8_gram52_run0 :=
  box5498_8_gram52_run0_eq

private def box5498_8_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram52_run0 0 0 3 8 (160892363325204) false).map Grid.toRows)
private def box5498_8_gram52_left : Option (Grid 12) := box5498_8_gram52_leftRows.map Grid.ofRows
private theorem box5498_8_gram52_left_eq : splitChild? row5498Orientation.signs box5498_8_gram52_run0 0 0 3 8 (160892363325204) false = box5498_8_gram52_left := by decide +kernel

private def box5498_8_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram52_run0 0 0 3 8 (160892363325204) true).map Grid.toRows)
private def box5498_8_gram52_right : Option (Grid 12) := box5498_8_gram52_rightRows.map Grid.ofRows
private theorem box5498_8_gram52_right_eq : splitChild? row5498Orientation.signs box5498_8_gram52_run0 0 0 3 8 (160892363325204) true = box5498_8_gram52_right := by decide +kernel

private theorem box5498_8_gram53_run : box5498_8_gram52_left.bind (run row5498Orientation.signs 0 0x0) = box5498_8_gram52_left :=
  run_from_zero row5498Orientation.signs 0 box5498_8_gram52_left

private def box5498_8_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram52_left 0 0 2 3 (82735117254352) false).map Grid.toRows)
private def box5498_8_gram53_left : Option (Grid 12) := box5498_8_gram53_leftRows.map Grid.ofRows
private theorem box5498_8_gram53_left_eq : splitChild? row5498Orientation.signs box5498_8_gram52_left 0 0 2 3 (82735117254352) false = box5498_8_gram53_left := by decide +kernel

private def box5498_8_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram52_left 0 0 2 3 (82735117254352) true).map Grid.toRows)
private def box5498_8_gram53_right : Option (Grid 12) := box5498_8_gram53_rightRows.map Grid.ofRows
private theorem box5498_8_gram53_right_eq : splitChild? row5498Orientation.signs box5498_8_gram52_left 0 0 2 3 (82735117254352) true = box5498_8_gram53_right := by decide +kernel

private def box5498_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram53_left.bind (run row5498Orientation.signs 8 0xb0622130b283326161302130603232616130603232612130))).map Grid.toRows)
private def box5498_8_gram54_run0 : Option (Grid 12) := box5498_8_gram54_run0Rows.map Grid.ofRows
private theorem box5498_8_gram54_run0_eq : (box5498_8_gram53_left.bind (run row5498Orientation.signs 8 0xb0622130b283326161302130603232616130603232612130)) = box5498_8_gram54_run0 := by decide +kernel

private def box5498_8_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram54_run0.bind (run row5498Orientation.signs 4 0xb0622130b2833261))).map Grid.toRows)
private def box5498_8_gram54_run8 : Option (Grid 12) := box5498_8_gram54_run8Rows.map Grid.ofRows
private theorem box5498_8_gram54_run8_eq : (box5498_8_gram54_run0.bind (run row5498Orientation.signs 4 0xb0622130b2833261)) = box5498_8_gram54_run8 := by decide +kernel

private theorem box5498_8_gram54_run : box5498_8_gram53_left.bind (run row5498Orientation.signs 12 0xb0622130b283326161302130603232616130603232612130) = box5498_8_gram54_run8 :=
  run_from_eq row5498Orientation.signs 8 4 0xb0622130b283326161302130603232616130603232612130 box5498_8_gram54_run0_eq (box5498_8_gram54_run8_eq)

private def box5498_8_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram54_run8 0 0 2 8 (-184002584813056) false).map Grid.toRows)
private def box5498_8_gram54_left : Option (Grid 12) := box5498_8_gram54_leftRows.map Grid.ofRows
private theorem box5498_8_gram54_left_eq : splitChild? row5498Orientation.signs box5498_8_gram54_run8 0 0 2 8 (-184002584813056) false = box5498_8_gram54_left := by decide +kernel

private def box5498_8_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram54_run8 0 0 2 8 (-184002584813056) true).map Grid.toRows)
private def box5498_8_gram54_right : Option (Grid 12) := box5498_8_gram54_rightRows.map Grid.ofRows
private theorem box5498_8_gram54_right_eq : splitChild? row5498Orientation.signs box5498_8_gram54_run8 0 0 2 8 (-184002584813056) true = box5498_8_gram54_right := by decide +kernel

private def box5498_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram54_left.bind (run row5498Orientation.signs 8 0x21636152513251205063538775b0b5825362b0625062b283658286528632))).map Grid.toRows)
private def box5498_8_gram55_run0 : Option (Grid 12) := box5498_8_gram55_run0Rows.map Grid.ofRows
private theorem box5498_8_gram55_run0_eq : (box5498_8_gram54_left.bind (run row5498Orientation.signs 8 0x21636152513251205063538775b0b5825362b0625062b283658286528632)) = box5498_8_gram55_run0 := by decide +kernel

private def box5498_8_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram55_run0.bind (run row5498Orientation.signs 7 0x21636152513251205063538775b0))).map Grid.toRows)
private def box5498_8_gram55_run8 : Option (Grid 12) := box5498_8_gram55_run8Rows.map Grid.ofRows
private theorem box5498_8_gram55_run8_eq : (box5498_8_gram55_run0.bind (run row5498Orientation.signs 7 0x21636152513251205063538775b0)) = box5498_8_gram55_run8 := by decide +kernel

private theorem box5498_8_gram55_run : box5498_8_gram54_left.bind (run row5498Orientation.signs 15 0x21636152513251205063538775b0b5825362b0625062b283658286528632) = box5498_8_gram55_run8 :=
  run_from_eq row5498Orientation.signs 8 7 0x21636152513251205063538775b0b5825362b0625062b283658286528632 box5498_8_gram55_run0_eq (box5498_8_gram55_run8_eq)

def box5498_8_gram55 : Tree 12 := .close 15 0x21636152513251205063538775b0b5825362b0625062b283658286528632
private theorem box5498_8_gram55_checked : box5498_8_gram55.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram54_left = true :=
  Tree.checkToFrom_close_eq box5498_8_gram55_run (by decide +kernel)

private def box5498_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram54_right.bind (run row5498Orientation.signs 5 0x75b8b582658281628632))).map Grid.toRows)
private def box5498_8_gram56_run0 : Option (Grid 12) := box5498_8_gram56_run0Rows.map Grid.ofRows
private theorem box5498_8_gram56_run0_eq : (box5498_8_gram54_right.bind (run row5498Orientation.signs 5 0x75b8b582658281628632)) = box5498_8_gram56_run0 := by decide +kernel

private theorem box5498_8_gram56_run : box5498_8_gram54_right.bind (run row5498Orientation.signs 5 0x75b8b582658281628632) = box5498_8_gram56_run0 :=
  box5498_8_gram56_run0_eq

private def box5498_8_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram56_run0 0 0 3 8 (137782141837352) false).map Grid.toRows)
private def box5498_8_gram56_left : Option (Grid 12) := box5498_8_gram56_leftRows.map Grid.ofRows
private theorem box5498_8_gram56_left_eq : splitChild? row5498Orientation.signs box5498_8_gram56_run0 0 0 3 8 (137782141837352) false = box5498_8_gram56_left := by decide +kernel

private def box5498_8_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram56_run0 0 0 3 8 (137782141837352) true).map Grid.toRows)
private def box5498_8_gram56_right : Option (Grid 12) := box5498_8_gram56_rightRows.map Grid.ofRows
private theorem box5498_8_gram56_right_eq : splitChild? row5498Orientation.signs box5498_8_gram56_run0 0 0 3 8 (137782141837352) true = box5498_8_gram56_right := by decide +kernel

private def box5498_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram56_left.bind (run row5498Orientation.signs 6 0xb47040317483438153878132))).map Grid.toRows)
private def box5498_8_gram57_run0 : Option (Grid 12) := box5498_8_gram57_run0Rows.map Grid.ofRows
private theorem box5498_8_gram57_run0_eq : (box5498_8_gram56_left.bind (run row5498Orientation.signs 6 0xb47040317483438153878132)) = box5498_8_gram57_run0 := by decide +kernel

private theorem box5498_8_gram57_run : box5498_8_gram56_left.bind (run row5498Orientation.signs 6 0xb47040317483438153878132) = box5498_8_gram57_run0 :=
  box5498_8_gram57_run0_eq

private def box5498_8_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram57_run0 0 0 2 3 (67215942646566) false).map Grid.toRows)
private def box5498_8_gram57_left : Option (Grid 12) := box5498_8_gram57_leftRows.map Grid.ofRows
private theorem box5498_8_gram57_left_eq : splitChild? row5498Orientation.signs box5498_8_gram57_run0 0 0 2 3 (67215942646566) false = box5498_8_gram57_left := by decide +kernel

private def box5498_8_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram57_run0 0 0 2 3 (67215942646566) true).map Grid.toRows)
private def box5498_8_gram57_right : Option (Grid 12) := box5498_8_gram57_rightRows.map Grid.ofRows
private theorem box5498_8_gram57_right_eq : splitChild? row5498Orientation.signs box5498_8_gram57_run0 0 0 2 3 (67215942646566) true = box5498_8_gram57_right := by decide +kernel

private def box5498_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram57_left.bind (run row5498Orientation.signs 3 0x328553825362))).map Grid.toRows)
private def box5498_8_gram58_run0 : Option (Grid 12) := box5498_8_gram58_run0Rows.map Grid.ofRows
private theorem box5498_8_gram58_run0_eq : (box5498_8_gram57_left.bind (run row5498Orientation.signs 3 0x328553825362)) = box5498_8_gram58_run0 := by decide +kernel

private theorem box5498_8_gram58_run : box5498_8_gram57_left.bind (run row5498Orientation.signs 3 0x328553825362) = box5498_8_gram58_run0 :=
  box5498_8_gram58_run0_eq

def box5498_8_gram58 : Tree 12 := .close 3 0x328553825362
private theorem box5498_8_gram58_checked : box5498_8_gram58.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram57_left = true :=
  Tree.checkToFrom_close_eq box5498_8_gram58_run (by decide +kernel)

private def box5498_8_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram57_right.bind (run row5498Orientation.signs 8 0x5432432142b8b48753877483428375435362432142b8b2832130))).map Grid.toRows)
private def box5498_8_gram59_run0 : Option (Grid 12) := box5498_8_gram59_run0Rows.map Grid.ofRows
private theorem box5498_8_gram59_run0_eq : (box5498_8_gram57_right.bind (run row5498Orientation.signs 8 0x5432432142b8b48753877483428375435362432142b8b2832130)) = box5498_8_gram59_run0 := by decide +kernel

private def box5498_8_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram59_run0.bind (run row5498Orientation.signs 5 0x5432432142b8b4875387))).map Grid.toRows)
private def box5498_8_gram59_run8 : Option (Grid 12) := box5498_8_gram59_run8Rows.map Grid.ofRows
private theorem box5498_8_gram59_run8_eq : (box5498_8_gram59_run0.bind (run row5498Orientation.signs 5 0x5432432142b8b4875387)) = box5498_8_gram59_run8 := by decide +kernel

private theorem box5498_8_gram59_run : box5498_8_gram57_right.bind (run row5498Orientation.signs 13 0x5432432142b8b48753877483428375435362432142b8b2832130) = box5498_8_gram59_run8 :=
  run_from_eq row5498Orientation.signs 8 5 0x5432432142b8b48753877483428375435362432142b8b2832130 box5498_8_gram59_run0_eq (box5498_8_gram59_run8_eq)

def box5498_8_gram59 : Tree 12 := .close 13 0x5432432142b8b48753877483428375435362432142b8b2832130
private theorem box5498_8_gram59_checked : box5498_8_gram59.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram57_right = true :=
  Tree.checkToFrom_close_eq box5498_8_gram59_run (by decide +kernel)

def box5498_8_gram57 : Tree 12 := .split 6 0xb47040317483438153878132 2 3 (67215942646566) box5498_8_gram58 box5498_8_gram59
private theorem box5498_8_gram57_checked : box5498_8_gram57.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram56_left = true :=
  Tree.checkToFrom_split_eq box5498_8_gram57_run box5498_8_gram57_left_eq box5498_8_gram57_right_eq box5498_8_gram58_checked box5498_8_gram59_checked

private def box5498_8_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram56_right.bind (run row5498Orientation.signs 8 0x321021b6b184b471b4707483b173b162b062438140314387b28371838173))).map Grid.toRows)
private def box5498_8_gram60_run0 : Option (Grid 12) := box5498_8_gram60_run0Rows.map Grid.ofRows
private theorem box5498_8_gram60_run0_eq : (box5498_8_gram56_right.bind (run row5498Orientation.signs 8 0x321021b6b184b471b4707483b173b162b062438140314387b28371838173)) = box5498_8_gram60_run0 := by decide +kernel

private def box5498_8_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram60_run0.bind (run row5498Orientation.signs 7 0x321021b6b184b471b4707483b173))).map Grid.toRows)
private def box5498_8_gram60_run8 : Option (Grid 12) := box5498_8_gram60_run8Rows.map Grid.ofRows
private theorem box5498_8_gram60_run8_eq : (box5498_8_gram60_run0.bind (run row5498Orientation.signs 7 0x321021b6b184b471b4707483b173)) = box5498_8_gram60_run8 := by decide +kernel

private theorem box5498_8_gram60_run : box5498_8_gram56_right.bind (run row5498Orientation.signs 15 0x321021b6b184b471b4707483b173b162b062438140314387b28371838173) = box5498_8_gram60_run8 :=
  run_from_eq row5498Orientation.signs 8 7 0x321021b6b184b471b4707483b173b162b062438140314387b28371838173 box5498_8_gram60_run0_eq (box5498_8_gram60_run8_eq)

def box5498_8_gram60 : Tree 12 := .close 15 0x321021b6b184b471b4707483b173b162b062438140314387b28371838173
private theorem box5498_8_gram60_checked : box5498_8_gram60.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram56_right = true :=
  Tree.checkToFrom_close_eq box5498_8_gram60_run (by decide +kernel)

def box5498_8_gram56 : Tree 12 := .split 5 0x75b8b582658281628632 3 8 (137782141837352) box5498_8_gram57 box5498_8_gram60
private theorem box5498_8_gram56_checked : box5498_8_gram56.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram54_right = true :=
  Tree.checkToFrom_split_eq box5498_8_gram56_run box5498_8_gram56_left_eq box5498_8_gram56_right_eq box5498_8_gram57_checked box5498_8_gram60_checked

def box5498_8_gram54 : Tree 12 := .split 12 0xb0622130b283326161302130603232616130603232612130 2 8 (-184002584813056) box5498_8_gram55 box5498_8_gram56
private theorem box5498_8_gram54_checked : box5498_8_gram54.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram53_left = true :=
  Tree.checkToFrom_split_eq box5498_8_gram54_run box5498_8_gram54_left_eq box5498_8_gram54_right_eq box5498_8_gram55_checked box5498_8_gram56_checked

private def box5498_8_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram53_right.bind (run row5498Orientation.signs 8 0x21307163b062506261326032321076b36582b3622130321021303210b28386322130))).map Grid.toRows)
private def box5498_8_gram61_run0 : Option (Grid 12) := box5498_8_gram61_run0Rows.map Grid.ofRows
private theorem box5498_8_gram61_run0_eq : (box5498_8_gram53_right.bind (run row5498Orientation.signs 8 0x21307163b062506261326032321076b36582b3622130321021303210b28386322130)) = box5498_8_gram61_run0 := by decide +kernel

private def box5498_8_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram61_run0.bind (run row5498Orientation.signs 8 0x21307163b062506261326032321076b36582))).map Grid.toRows)
private def box5498_8_gram61_run8 : Option (Grid 12) := box5498_8_gram61_run8Rows.map Grid.ofRows
private theorem box5498_8_gram61_run8_eq : (box5498_8_gram61_run0.bind (run row5498Orientation.signs 8 0x21307163b062506261326032321076b36582)) = box5498_8_gram61_run8 := by decide +kernel

private def box5498_8_gram61_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram61_run8.bind (run row5498Orientation.signs 1 0x2130))).map Grid.toRows)
private def box5498_8_gram61_run16 : Option (Grid 12) := box5498_8_gram61_run16Rows.map Grid.ofRows
private theorem box5498_8_gram61_run16_eq : (box5498_8_gram61_run8.bind (run row5498Orientation.signs 1 0x2130)) = box5498_8_gram61_run16 := by decide +kernel

private theorem box5498_8_gram61_run : box5498_8_gram53_right.bind (run row5498Orientation.signs 17 0x21307163b062506261326032321076b36582b3622130321021303210b28386322130) = box5498_8_gram61_run16 :=
  run_from_eq row5498Orientation.signs 8 9 0x21307163b062506261326032321076b36582b3622130321021303210b28386322130 box5498_8_gram61_run0_eq (run_from_eq row5498Orientation.signs 8 1 0x21307163b062506261326032321076b36582 box5498_8_gram61_run8_eq (box5498_8_gram61_run16_eq))

private def box5498_8_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram61_run16 0 0 2 8 (-184002584813056) false).map Grid.toRows)
private def box5498_8_gram61_left : Option (Grid 12) := box5498_8_gram61_leftRows.map Grid.ofRows
private theorem box5498_8_gram61_left_eq : splitChild? row5498Orientation.signs box5498_8_gram61_run16 0 0 2 8 (-184002584813056) false = box5498_8_gram61_left := by decide +kernel

private def box5498_8_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram61_run16 0 0 2 8 (-184002584813056) true).map Grid.toRows)
private def box5498_8_gram61_right : Option (Grid 12) := box5498_8_gram61_rightRows.map Grid.ofRows
private theorem box5498_8_gram61_right_eq : splitChild? row5498Orientation.signs box5498_8_gram61_run16 0 0 2 8 (-184002584813056) true = box5498_8_gram61_right := by decide +kernel

private def box5498_8_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram61_left.bind (run row5498Orientation.signs 8 0x324142b8438774b5b485b5325387b582b36275b0b283b582))).map Grid.toRows)
private def box5498_8_gram62_run0 : Option (Grid 12) := box5498_8_gram62_run0Rows.map Grid.ofRows
private theorem box5498_8_gram62_run0_eq : (box5498_8_gram61_left.bind (run row5498Orientation.signs 8 0x324142b8438774b5b485b5325387b582b36275b0b283b582)) = box5498_8_gram62_run0 := by decide +kernel

private def box5498_8_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram62_run0.bind (run row5498Orientation.signs 4 0x324142b8438774b5))).map Grid.toRows)
private def box5498_8_gram62_run8 : Option (Grid 12) := box5498_8_gram62_run8Rows.map Grid.ofRows
private theorem box5498_8_gram62_run8_eq : (box5498_8_gram62_run0.bind (run row5498Orientation.signs 4 0x324142b8438774b5)) = box5498_8_gram62_run8 := by decide +kernel

private theorem box5498_8_gram62_run : box5498_8_gram61_left.bind (run row5498Orientation.signs 12 0x324142b8438774b5b485b5325387b582b36275b0b283b582) = box5498_8_gram62_run8 :=
  run_from_eq row5498Orientation.signs 8 4 0x324142b8438774b5b485b5325387b582b36275b0b283b582 box5498_8_gram62_run0_eq (box5498_8_gram62_run8_eq)

def box5498_8_gram62 : Tree 12 := .close 12 0x324142b8438774b5b485b5325387b582b36275b0b283b582
private theorem box5498_8_gram62_checked : box5498_8_gram62.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram61_left = true :=
  Tree.checkToFrom_close_eq box5498_8_gram62_run (by decide +kernel)

private def box5498_8_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram61_right.bind (run row5498Orientation.signs 8 0x538775b053625062514242b8b58265828632))).map Grid.toRows)
private def box5498_8_gram63_run0 : Option (Grid 12) := box5498_8_gram63_run0Rows.map Grid.ofRows
private theorem box5498_8_gram63_run0_eq : (box5498_8_gram61_right.bind (run row5498Orientation.signs 8 0x538775b053625062514242b8b58265828632)) = box5498_8_gram63_run0 := by decide +kernel

private def box5498_8_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram63_run0.bind (run row5498Orientation.signs 1 0x5387))).map Grid.toRows)
private def box5498_8_gram63_run8 : Option (Grid 12) := box5498_8_gram63_run8Rows.map Grid.ofRows
private theorem box5498_8_gram63_run8_eq : (box5498_8_gram63_run0.bind (run row5498Orientation.signs 1 0x5387)) = box5498_8_gram63_run8 := by decide +kernel

private theorem box5498_8_gram63_run : box5498_8_gram61_right.bind (run row5498Orientation.signs 9 0x538775b053625062514242b8b58265828632) = box5498_8_gram63_run8 :=
  run_from_eq row5498Orientation.signs 8 1 0x538775b053625062514242b8b58265828632 box5498_8_gram63_run0_eq (box5498_8_gram63_run8_eq)

private def box5498_8_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram63_run8 0 0 3 8 (137782141837352) false).map Grid.toRows)
private def box5498_8_gram63_left : Option (Grid 12) := box5498_8_gram63_leftRows.map Grid.ofRows
private theorem box5498_8_gram63_left_eq : splitChild? row5498Orientation.signs box5498_8_gram63_run8 0 0 3 8 (137782141837352) false = box5498_8_gram63_left := by decide +kernel

private def box5498_8_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram63_run8 0 0 3 8 (137782141837352) true).map Grid.toRows)
private def box5498_8_gram63_right : Option (Grid 12) := box5498_8_gram63_rightRows.map Grid.ofRows
private theorem box5498_8_gram63_right_eq : splitChild? row5498Orientation.signs box5498_8_gram63_run8 0 0 3 8 (137782141837352) true = box5498_8_gram63_right := by decide +kernel

private def box5498_8_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram63_left.bind (run row5498Orientation.signs 8 0x21b6b285b184b5747483b453815261525132435153205120b3655063536265325387))).map Grid.toRows)
private def box5498_8_gram64_run0 : Option (Grid 12) := box5498_8_gram64_run0Rows.map Grid.ofRows
private theorem box5498_8_gram64_run0_eq : (box5498_8_gram63_left.bind (run row5498Orientation.signs 8 0x21b6b285b184b5747483b453815261525132435153205120b3655063536265325387)) = box5498_8_gram64_run0 := by decide +kernel

private def box5498_8_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram64_run0.bind (run row5498Orientation.signs 8 0x21b6b285b184b5747483b453815261525132))).map Grid.toRows)
private def box5498_8_gram64_run8 : Option (Grid 12) := box5498_8_gram64_run8Rows.map Grid.ofRows
private theorem box5498_8_gram64_run8_eq : (box5498_8_gram64_run0.bind (run row5498Orientation.signs 8 0x21b6b285b184b5747483b453815261525132)) = box5498_8_gram64_run8 := by decide +kernel

private def box5498_8_gram64_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram64_run8.bind (run row5498Orientation.signs 1 0x21b6))).map Grid.toRows)
private def box5498_8_gram64_run16 : Option (Grid 12) := box5498_8_gram64_run16Rows.map Grid.ofRows
private theorem box5498_8_gram64_run16_eq : (box5498_8_gram64_run8.bind (run row5498Orientation.signs 1 0x21b6)) = box5498_8_gram64_run16 := by decide +kernel

private theorem box5498_8_gram64_run : box5498_8_gram63_left.bind (run row5498Orientation.signs 17 0x21b6b285b184b5747483b453815261525132435153205120b3655063536265325387) = box5498_8_gram64_run16 :=
  run_from_eq row5498Orientation.signs 8 9 0x21b6b285b184b5747483b453815261525132435153205120b3655063536265325387 box5498_8_gram64_run0_eq (run_from_eq row5498Orientation.signs 8 1 0x21b6b285b184b5747483b453815261525132 box5498_8_gram64_run8_eq (box5498_8_gram64_run16_eq))

def box5498_8_gram64 : Tree 12 := .close 17 0x21b6b285b184b5747483b453815261525132435153205120b3655063536265325387
private theorem box5498_8_gram64_checked : box5498_8_gram64.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram63_left = true :=
  Tree.checkToFrom_close_eq box5498_8_gram64_run (by decide +kernel)

private def box5498_8_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram63_right.bind (run row5498Orientation.signs 8 0x104340624352643242716451743164314031432164b842b85387728575b3b453b582b362536243814251512053874387b583b2837183817350636582b3828632))).map Grid.toRows)
private def box5498_8_gram65_run0 : Option (Grid 12) := box5498_8_gram65_run0Rows.map Grid.ofRows
private theorem box5498_8_gram65_run0_eq : (box5498_8_gram63_right.bind (run row5498Orientation.signs 8 0x104340624352643242716451743164314031432164b842b85387728575b3b453b582b362536243814251512053874387b583b2837183817350636582b3828632)) = box5498_8_gram65_run0 := by decide +kernel

private def box5498_8_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram65_run0.bind (run row5498Orientation.signs 8 0x104340624352643242716451743164314031432164b842b85387728575b3b453b582b362536243814251512053874387))).map Grid.toRows)
private def box5498_8_gram65_run8 : Option (Grid 12) := box5498_8_gram65_run8Rows.map Grid.ofRows
private theorem box5498_8_gram65_run8_eq : (box5498_8_gram65_run0.bind (run row5498Orientation.signs 8 0x104340624352643242716451743164314031432164b842b85387728575b3b453b582b362536243814251512053874387)) = box5498_8_gram65_run8 := by decide +kernel

private def box5498_8_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram65_run8.bind (run row5498Orientation.signs 8 0x104340624352643242716451743164314031432164b842b85387728575b3b453))).map Grid.toRows)
private def box5498_8_gram65_run16 : Option (Grid 12) := box5498_8_gram65_run16Rows.map Grid.ofRows
private theorem box5498_8_gram65_run16_eq : (box5498_8_gram65_run8.bind (run row5498Orientation.signs 8 0x104340624352643242716451743164314031432164b842b85387728575b3b453)) = box5498_8_gram65_run16 := by decide +kernel

private def box5498_8_gram65_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram65_run16.bind (run row5498Orientation.signs 8 0x10434062435264324271645174316431))).map Grid.toRows)
private def box5498_8_gram65_run24 : Option (Grid 12) := box5498_8_gram65_run24Rows.map Grid.ofRows
private theorem box5498_8_gram65_run24_eq : (box5498_8_gram65_run16.bind (run row5498Orientation.signs 8 0x10434062435264324271645174316431)) = box5498_8_gram65_run24 := by decide +kernel

private theorem box5498_8_gram65_run : box5498_8_gram63_right.bind (run row5498Orientation.signs 32 0x104340624352643242716451743164314031432164b842b85387728575b3b453b582b362536243814251512053874387b583b2837183817350636582b3828632) = box5498_8_gram65_run24 :=
  run_from_eq row5498Orientation.signs 8 24 0x104340624352643242716451743164314031432164b842b85387728575b3b453b582b362536243814251512053874387b583b2837183817350636582b3828632 box5498_8_gram65_run0_eq (run_from_eq row5498Orientation.signs 8 16 0x104340624352643242716451743164314031432164b842b85387728575b3b453b582b362536243814251512053874387 box5498_8_gram65_run8_eq (run_from_eq row5498Orientation.signs 8 8 0x104340624352643242716451743164314031432164b842b85387728575b3b453 box5498_8_gram65_run16_eq (box5498_8_gram65_run24_eq)))

def box5498_8_gram65 : Tree 12 := .close 32 0x104340624352643242716451743164314031432164b842b85387728575b3b453b582b362536243814251512053874387b583b2837183817350636582b3828632
private theorem box5498_8_gram65_checked : box5498_8_gram65.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram63_right = true :=
  Tree.checkToFrom_close_eq box5498_8_gram65_run (by decide +kernel)

def box5498_8_gram63 : Tree 12 := .split 9 0x538775b053625062514242b8b58265828632 3 8 (137782141837352) box5498_8_gram64 box5498_8_gram65
private theorem box5498_8_gram63_checked : box5498_8_gram63.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram61_right = true :=
  Tree.checkToFrom_split_eq box5498_8_gram63_run box5498_8_gram63_left_eq box5498_8_gram63_right_eq box5498_8_gram64_checked box5498_8_gram65_checked

def box5498_8_gram61 : Tree 12 := .split 17 0x21307163b062506261326032321076b36582b3622130321021303210b28386322130 2 8 (-184002584813056) box5498_8_gram62 box5498_8_gram63
private theorem box5498_8_gram61_checked : box5498_8_gram61.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram53_right = true :=
  Tree.checkToFrom_split_eq box5498_8_gram61_run box5498_8_gram61_left_eq box5498_8_gram61_right_eq box5498_8_gram62_checked box5498_8_gram63_checked

def box5498_8_gram53 : Tree 12 := .split 0 0x0 2 3 (82735117254352) box5498_8_gram54 box5498_8_gram61
private theorem box5498_8_gram53_checked : box5498_8_gram53.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram52_left = true :=
  Tree.checkToFrom_split_eq box5498_8_gram53_run box5498_8_gram53_left_eq box5498_8_gram53_right_eq box5498_8_gram54_checked box5498_8_gram61_checked

private def box5498_8_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram52_right.bind (run row5498Orientation.signs 8 0xb07440317480b470431040b74387b49580b3b562b062806274814031b3874387b28371838163))).map Grid.toRows)
private def box5498_8_gram66_run0 : Option (Grid 12) := box5498_8_gram66_run0Rows.map Grid.ofRows
private theorem box5498_8_gram66_run0_eq : (box5498_8_gram52_right.bind (run row5498Orientation.signs 8 0xb07440317480b470431040b74387b49580b3b562b062806274814031b3874387b28371838163)) = box5498_8_gram66_run0 := by decide +kernel

private def box5498_8_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram66_run0.bind (run row5498Orientation.signs 8 0xb07440317480b470431040b74387b49580b3b562b062))).map Grid.toRows)
private def box5498_8_gram66_run8 : Option (Grid 12) := box5498_8_gram66_run8Rows.map Grid.ofRows
private theorem box5498_8_gram66_run8_eq : (box5498_8_gram66_run0.bind (run row5498Orientation.signs 8 0xb07440317480b470431040b74387b49580b3b562b062)) = box5498_8_gram66_run8 := by decide +kernel

private def box5498_8_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram66_run8.bind (run row5498Orientation.signs 3 0xb07440317480))).map Grid.toRows)
private def box5498_8_gram66_run16 : Option (Grid 12) := box5498_8_gram66_run16Rows.map Grid.ofRows
private theorem box5498_8_gram66_run16_eq : (box5498_8_gram66_run8.bind (run row5498Orientation.signs 3 0xb07440317480)) = box5498_8_gram66_run16 := by decide +kernel

private theorem box5498_8_gram66_run : box5498_8_gram52_right.bind (run row5498Orientation.signs 19 0xb07440317480b470431040b74387b49580b3b562b062806274814031b3874387b28371838163) = box5498_8_gram66_run16 :=
  run_from_eq row5498Orientation.signs 8 11 0xb07440317480b470431040b74387b49580b3b562b062806274814031b3874387b28371838163 box5498_8_gram66_run0_eq (run_from_eq row5498Orientation.signs 8 3 0xb07440317480b470431040b74387b49580b3b562b062 box5498_8_gram66_run8_eq (box5498_8_gram66_run16_eq))

def box5498_8_gram66 : Tree 12 := .close 19 0xb07440317480b470431040b74387b49580b3b562b062806274814031b3874387b28371838163
private theorem box5498_8_gram66_checked : box5498_8_gram66.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram52_right = true :=
  Tree.checkToFrom_close_eq box5498_8_gram66_run (by decide +kernel)

def box5498_8_gram52 : Tree 12 := .split 2 0x42858652 3 8 (160892363325204) box5498_8_gram53 box5498_8_gram66
private theorem box5498_8_gram52_checked : box5498_8_gram52.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram51_left = true :=
  Tree.checkToFrom_split_eq box5498_8_gram52_run box5498_8_gram52_left_eq box5498_8_gram52_right_eq box5498_8_gram53_checked box5498_8_gram66_checked

private theorem box5498_8_gram67_run : box5498_8_gram51_right.bind (run row5498Orientation.signs 0 0x0) = box5498_8_gram51_right :=
  run_from_zero row5498Orientation.signs 0 box5498_8_gram51_right

private def box5498_8_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram51_right 0 0 3 8 (160892363325204) false).map Grid.toRows)
private def box5498_8_gram67_left : Option (Grid 12) := box5498_8_gram67_leftRows.map Grid.ofRows
private theorem box5498_8_gram67_left_eq : splitChild? row5498Orientation.signs box5498_8_gram51_right 0 0 3 8 (160892363325204) false = box5498_8_gram67_left := by decide +kernel

private def box5498_8_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram51_right 0 0 3 8 (160892363325204) true).map Grid.toRows)
private def box5498_8_gram67_right : Option (Grid 12) := box5498_8_gram67_rightRows.map Grid.ofRows
private theorem box5498_8_gram67_right_eq : splitChild? row5498Orientation.signs box5498_8_gram51_right 0 0 3 8 (160892363325204) true = box5498_8_gram67_right := by decide +kernel

private def box5498_8_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram67_left.bind (run row5498Orientation.signs 2 0x53877183))).map Grid.toRows)
private def box5498_8_gram68_run0 : Option (Grid 12) := box5498_8_gram68_run0Rows.map Grid.ofRows
private theorem box5498_8_gram68_run0_eq : (box5498_8_gram67_left.bind (run row5498Orientation.signs 2 0x53877183)) = box5498_8_gram68_run0 := by decide +kernel

private theorem box5498_8_gram68_run : box5498_8_gram67_left.bind (run row5498Orientation.signs 2 0x53877183) = box5498_8_gram68_run0 :=
  box5498_8_gram68_run0_eq

private def box5498_8_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram68_run0 0 0 2 3 (82735117254352) false).map Grid.toRows)
private def box5498_8_gram68_left : Option (Grid 12) := box5498_8_gram68_leftRows.map Grid.ofRows
private theorem box5498_8_gram68_left_eq : splitChild? row5498Orientation.signs box5498_8_gram68_run0 0 0 2 3 (82735117254352) false = box5498_8_gram68_left := by decide +kernel

private def box5498_8_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram68_run0 0 0 2 3 (82735117254352) true).map Grid.toRows)
private def box5498_8_gram68_right : Option (Grid 12) := box5498_8_gram68_rightRows.map Grid.ofRows
private theorem box5498_8_gram68_right_eq : splitChild? row5498Orientation.signs box5498_8_gram68_run0 0 0 2 3 (82735117254352) true = box5498_8_gram68_right := by decide +kernel

private def box5498_8_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram68_left.bind (run row5498Orientation.signs 8 0x43818162723121308632326161302130603232612130))).map Grid.toRows)
private def box5498_8_gram69_run0 : Option (Grid 12) := box5498_8_gram69_run0Rows.map Grid.ofRows
private theorem box5498_8_gram69_run0_eq : (box5498_8_gram68_left.bind (run row5498Orientation.signs 8 0x43818162723121308632326161302130603232612130)) = box5498_8_gram69_run0 := by decide +kernel

private def box5498_8_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram69_run0.bind (run row5498Orientation.signs 3 0x438181627231))).map Grid.toRows)
private def box5498_8_gram69_run8 : Option (Grid 12) := box5498_8_gram69_run8Rows.map Grid.ofRows
private theorem box5498_8_gram69_run8_eq : (box5498_8_gram69_run0.bind (run row5498Orientation.signs 3 0x438181627231)) = box5498_8_gram69_run8 := by decide +kernel

private theorem box5498_8_gram69_run : box5498_8_gram68_left.bind (run row5498Orientation.signs 11 0x43818162723121308632326161302130603232612130) = box5498_8_gram69_run8 :=
  run_from_eq row5498Orientation.signs 8 3 0x43818162723121308632326161302130603232612130 box5498_8_gram69_run0_eq (box5498_8_gram69_run8_eq)

private def box5498_8_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram69_run8 0 0 2 8 (-137782141837352) false).map Grid.toRows)
private def box5498_8_gram69_left : Option (Grid 12) := box5498_8_gram69_leftRows.map Grid.ofRows
private theorem box5498_8_gram69_left_eq : splitChild? row5498Orientation.signs box5498_8_gram69_run8 0 0 2 8 (-137782141837352) false = box5498_8_gram69_left := by decide +kernel

private def box5498_8_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram69_run8 0 0 2 8 (-137782141837352) true).map Grid.toRows)
private def box5498_8_gram69_right : Option (Grid 12) := box5498_8_gram69_rightRows.map Grid.ofRows
private theorem box5498_8_gram69_right_eq : splitChild? row5498Orientation.signs box5498_8_gram69_run8 0 0 2 8 (-137782141837352) true = box5498_8_gram69_right := by decide +kernel

private def box5498_8_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram69_left.bind (run row5498Orientation.signs 8 0xb7417480b470b1737063b172b062b27140717621b18771327285754040317483506243816582816280628632))).map Grid.toRows)
private def box5498_8_gram70_run0 : Option (Grid 12) := box5498_8_gram70_run0Rows.map Grid.ofRows
private theorem box5498_8_gram70_run0_eq : (box5498_8_gram69_left.bind (run row5498Orientation.signs 8 0xb7417480b470b1737063b172b062b27140717621b18771327285754040317483506243816582816280628632)) = box5498_8_gram70_run0 := by decide +kernel

private def box5498_8_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram70_run0.bind (run row5498Orientation.signs 8 0xb7417480b470b1737063b172b062b27140717621b187713272857540))).map Grid.toRows)
private def box5498_8_gram70_run8 : Option (Grid 12) := box5498_8_gram70_run8Rows.map Grid.ofRows
private theorem box5498_8_gram70_run8_eq : (box5498_8_gram70_run0.bind (run row5498Orientation.signs 8 0xb7417480b470b1737063b172b062b27140717621b187713272857540)) = box5498_8_gram70_run8 := by decide +kernel

private def box5498_8_gram70_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram70_run8.bind (run row5498Orientation.signs 6 0xb7417480b470b1737063b172))).map Grid.toRows)
private def box5498_8_gram70_run16 : Option (Grid 12) := box5498_8_gram70_run16Rows.map Grid.ofRows
private theorem box5498_8_gram70_run16_eq : (box5498_8_gram70_run8.bind (run row5498Orientation.signs 6 0xb7417480b470b1737063b172)) = box5498_8_gram70_run16 := by decide +kernel

private theorem box5498_8_gram70_run : box5498_8_gram69_left.bind (run row5498Orientation.signs 22 0xb7417480b470b1737063b172b062b27140717621b18771327285754040317483506243816582816280628632) = box5498_8_gram70_run16 :=
  run_from_eq row5498Orientation.signs 8 14 0xb7417480b470b1737063b172b062b27140717621b18771327285754040317483506243816582816280628632 box5498_8_gram70_run0_eq (run_from_eq row5498Orientation.signs 8 6 0xb7417480b470b1737063b172b062b27140717621b187713272857540 box5498_8_gram70_run8_eq (box5498_8_gram70_run16_eq))

def box5498_8_gram70 : Tree 12 := .close 22 0xb7417480b470b1737063b172b062b27140717621b18771327285754040317483506243816582816280628632
private theorem box5498_8_gram70_checked : box5498_8_gram70.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram69_left = true :=
  Tree.checkToFrom_close_eq box5498_8_gram70_run (by decide +kernel)

private def box5498_8_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram69_right.bind (run row5498Orientation.signs 8 0x754374b253824382b47254728372437274525342b27142717241742174802130421042b853873287b286b173863271328031403183214321421042b8b28672858162806286324031))).map Grid.toRows)
private def box5498_8_gram71_run0 : Option (Grid 12) := box5498_8_gram71_run0Rows.map Grid.ofRows
private theorem box5498_8_gram71_run0_eq : (box5498_8_gram69_right.bind (run row5498Orientation.signs 8 0x754374b253824382b47254728372437274525342b27142717241742174802130421042b853873287b286b173863271328031403183214321421042b8b28672858162806286324031)) = box5498_8_gram71_run0 := by decide +kernel

private def box5498_8_gram71_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram71_run0.bind (run row5498Orientation.signs 8 0x754374b253824382b47254728372437274525342b27142717241742174802130421042b853873287b286b173863271328031403183214321))).map Grid.toRows)
private def box5498_8_gram71_run8 : Option (Grid 12) := box5498_8_gram71_run8Rows.map Grid.ofRows
private theorem box5498_8_gram71_run8_eq : (box5498_8_gram71_run0.bind (run row5498Orientation.signs 8 0x754374b253824382b47254728372437274525342b27142717241742174802130421042b853873287b286b173863271328031403183214321)) = box5498_8_gram71_run8 := by decide +kernel

private def box5498_8_gram71_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram71_run8.bind (run row5498Orientation.signs 8 0x754374b253824382b47254728372437274525342b27142717241742174802130421042b853873287))).map Grid.toRows)
private def box5498_8_gram71_run16 : Option (Grid 12) := box5498_8_gram71_run16Rows.map Grid.ofRows
private theorem box5498_8_gram71_run16_eq : (box5498_8_gram71_run8.bind (run row5498Orientation.signs 8 0x754374b253824382b47254728372437274525342b27142717241742174802130421042b853873287)) = box5498_8_gram71_run16 := by decide +kernel

private def box5498_8_gram71_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram71_run16.bind (run row5498Orientation.signs 8 0x754374b253824382b47254728372437274525342b2714271))).map Grid.toRows)
private def box5498_8_gram71_run24 : Option (Grid 12) := box5498_8_gram71_run24Rows.map Grid.ofRows
private theorem box5498_8_gram71_run24_eq : (box5498_8_gram71_run16.bind (run row5498Orientation.signs 8 0x754374b253824382b47254728372437274525342b2714271)) = box5498_8_gram71_run24 := by decide +kernel

private def box5498_8_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram71_run24.bind (run row5498Orientation.signs 4 0x754374b253824382))).map Grid.toRows)
private def box5498_8_gram71_run32 : Option (Grid 12) := box5498_8_gram71_run32Rows.map Grid.ofRows
private theorem box5498_8_gram71_run32_eq : (box5498_8_gram71_run24.bind (run row5498Orientation.signs 4 0x754374b253824382)) = box5498_8_gram71_run32 := by decide +kernel

private theorem box5498_8_gram71_run : box5498_8_gram69_right.bind (run row5498Orientation.signs 36 0x754374b253824382b47254728372437274525342b27142717241742174802130421042b853873287b286b173863271328031403183214321421042b8b28672858162806286324031) = box5498_8_gram71_run32 :=
  run_from_eq row5498Orientation.signs 8 28 0x754374b253824382b47254728372437274525342b27142717241742174802130421042b853873287b286b173863271328031403183214321421042b8b28672858162806286324031 box5498_8_gram71_run0_eq (run_from_eq row5498Orientation.signs 8 20 0x754374b253824382b47254728372437274525342b27142717241742174802130421042b853873287b286b173863271328031403183214321 box5498_8_gram71_run8_eq (run_from_eq row5498Orientation.signs 8 12 0x754374b253824382b47254728372437274525342b27142717241742174802130421042b853873287 box5498_8_gram71_run16_eq (run_from_eq row5498Orientation.signs 8 4 0x754374b253824382b47254728372437274525342b2714271 box5498_8_gram71_run24_eq (box5498_8_gram71_run32_eq))))

def box5498_8_gram71 : Tree 12 := .close 36 0x754374b253824382b47254728372437274525342b27142717241742174802130421042b853873287b286b173863271328031403183214321421042b8b28672858162806286324031
private theorem box5498_8_gram71_checked : box5498_8_gram71.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram69_right = true :=
  Tree.checkToFrom_close_eq box5498_8_gram71_run (by decide +kernel)

def box5498_8_gram69 : Tree 12 := .split 11 0x43818162723121308632326161302130603232612130 2 8 (-137782141837352) box5498_8_gram70 box5498_8_gram71
private theorem box5498_8_gram69_checked : box5498_8_gram69.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram68_left = true :=
  Tree.checkToFrom_split_eq box5498_8_gram69_run box5498_8_gram69_left_eq box5498_8_gram69_right_eq box5498_8_gram70_checked box5498_8_gram71_checked

private def box5498_8_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram68_right.bind (run row5498Orientation.signs 8 0x4031748353626032438180316582816286323210213032102130))).map Grid.toRows)
private def box5498_8_gram72_run0 : Option (Grid 12) := box5498_8_gram72_run0Rows.map Grid.ofRows
private theorem box5498_8_gram72_run0_eq : (box5498_8_gram68_right.bind (run row5498Orientation.signs 8 0x4031748353626032438180316582816286323210213032102130)) = box5498_8_gram72_run0 := by decide +kernel

private def box5498_8_gram72_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram72_run0.bind (run row5498Orientation.signs 5 0x40317483536260324381))).map Grid.toRows)
private def box5498_8_gram72_run8 : Option (Grid 12) := box5498_8_gram72_run8Rows.map Grid.ofRows
private theorem box5498_8_gram72_run8_eq : (box5498_8_gram72_run0.bind (run row5498Orientation.signs 5 0x40317483536260324381)) = box5498_8_gram72_run8 := by decide +kernel

private theorem box5498_8_gram72_run : box5498_8_gram68_right.bind (run row5498Orientation.signs 13 0x4031748353626032438180316582816286323210213032102130) = box5498_8_gram72_run8 :=
  run_from_eq row5498Orientation.signs 8 5 0x4031748353626032438180316582816286323210213032102130 box5498_8_gram72_run0_eq (box5498_8_gram72_run8_eq)

private def box5498_8_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram72_run8 0 0 2 8 (-137782141837352) false).map Grid.toRows)
private def box5498_8_gram72_left : Option (Grid 12) := box5498_8_gram72_leftRows.map Grid.ofRows
private theorem box5498_8_gram72_left_eq : splitChild? row5498Orientation.signs box5498_8_gram72_run8 0 0 2 8 (-137782141837352) false = box5498_8_gram72_left := by decide +kernel

private def box5498_8_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram72_run8 0 0 2 8 (-137782141837352) true).map Grid.toRows)
private def box5498_8_gram72_right : Option (Grid 12) := box5498_8_gram72_rightRows.map Grid.ofRows
private theorem box5498_8_gram72_right_eq : splitChild? row5498Orientation.signs box5498_8_gram72_run8 0 0 2 8 (-137782141837352) true = box5498_8_gram72_right := by decide +kernel

private def box5498_8_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram72_left.bind (run row5498Orientation.signs 8 0x54324321423042b85387754353427480b4704210b06280314031432142b8b2838162806286324210))).map Grid.toRows)
private def box5498_8_gram73_run0 : Option (Grid 12) := box5498_8_gram73_run0Rows.map Grid.ofRows
private theorem box5498_8_gram73_run0_eq : (box5498_8_gram72_left.bind (run row5498Orientation.signs 8 0x54324321423042b85387754353427480b4704210b06280314031432142b8b2838162806286324210)) = box5498_8_gram73_run0 := by decide +kernel

private def box5498_8_gram73_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram73_run0.bind (run row5498Orientation.signs 8 0x54324321423042b85387754353427480b4704210b0628031))).map Grid.toRows)
private def box5498_8_gram73_run8 : Option (Grid 12) := box5498_8_gram73_run8Rows.map Grid.ofRows
private theorem box5498_8_gram73_run8_eq : (box5498_8_gram73_run0.bind (run row5498Orientation.signs 8 0x54324321423042b85387754353427480b4704210b0628031)) = box5498_8_gram73_run8 := by decide +kernel

private def box5498_8_gram73_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram73_run8.bind (run row5498Orientation.signs 4 0x54324321423042b8))).map Grid.toRows)
private def box5498_8_gram73_run16 : Option (Grid 12) := box5498_8_gram73_run16Rows.map Grid.ofRows
private theorem box5498_8_gram73_run16_eq : (box5498_8_gram73_run8.bind (run row5498Orientation.signs 4 0x54324321423042b8)) = box5498_8_gram73_run16 := by decide +kernel

private theorem box5498_8_gram73_run : box5498_8_gram72_left.bind (run row5498Orientation.signs 20 0x54324321423042b85387754353427480b4704210b06280314031432142b8b2838162806286324210) = box5498_8_gram73_run16 :=
  run_from_eq row5498Orientation.signs 8 12 0x54324321423042b85387754353427480b4704210b06280314031432142b8b2838162806286324210 box5498_8_gram73_run0_eq (run_from_eq row5498Orientation.signs 8 4 0x54324321423042b85387754353427480b4704210b0628031 box5498_8_gram73_run8_eq (box5498_8_gram73_run16_eq))

def box5498_8_gram73 : Tree 12 := .close 20 0x54324321423042b85387754353427480b4704210b06280314031432142b8b2838162806286324210
private theorem box5498_8_gram73_checked : box5498_8_gram73.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram72_left = true :=
  Tree.checkToFrom_close_eq box5498_8_gram73_run (by decide +kernel)

private def box5498_8_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram72_right.bind (run row5498Orientation.signs 8 0x7421213042b8b4877285718375437243534283214321748042b8b2868162806286324210))).map Grid.toRows)
private def box5498_8_gram74_run0 : Option (Grid 12) := box5498_8_gram74_run0Rows.map Grid.ofRows
private theorem box5498_8_gram74_run0_eq : (box5498_8_gram72_right.bind (run row5498Orientation.signs 8 0x7421213042b8b4877285718375437243534283214321748042b8b2868162806286324210)) = box5498_8_gram74_run0 := by decide +kernel

private def box5498_8_gram74_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram74_run0.bind (run row5498Orientation.signs 8 0x7421213042b8b487728571837543724353428321))).map Grid.toRows)
private def box5498_8_gram74_run8 : Option (Grid 12) := box5498_8_gram74_run8Rows.map Grid.ofRows
private theorem box5498_8_gram74_run8_eq : (box5498_8_gram74_run0.bind (run row5498Orientation.signs 8 0x7421213042b8b487728571837543724353428321)) = box5498_8_gram74_run8 := by decide +kernel

private def box5498_8_gram74_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram74_run8.bind (run row5498Orientation.signs 2 0x74212130))).map Grid.toRows)
private def box5498_8_gram74_run16 : Option (Grid 12) := box5498_8_gram74_run16Rows.map Grid.ofRows
private theorem box5498_8_gram74_run16_eq : (box5498_8_gram74_run8.bind (run row5498Orientation.signs 2 0x74212130)) = box5498_8_gram74_run16 := by decide +kernel

private theorem box5498_8_gram74_run : box5498_8_gram72_right.bind (run row5498Orientation.signs 18 0x7421213042b8b4877285718375437243534283214321748042b8b2868162806286324210) = box5498_8_gram74_run16 :=
  run_from_eq row5498Orientation.signs 8 10 0x7421213042b8b4877285718375437243534283214321748042b8b2868162806286324210 box5498_8_gram74_run0_eq (run_from_eq row5498Orientation.signs 8 2 0x7421213042b8b487728571837543724353428321 box5498_8_gram74_run8_eq (box5498_8_gram74_run16_eq))

def box5498_8_gram74 : Tree 12 := .close 18 0x7421213042b8b4877285718375437243534283214321748042b8b2868162806286324210
private theorem box5498_8_gram74_checked : box5498_8_gram74.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram72_right = true :=
  Tree.checkToFrom_close_eq box5498_8_gram74_run (by decide +kernel)

def box5498_8_gram72 : Tree 12 := .split 13 0x4031748353626032438180316582816286323210213032102130 2 8 (-137782141837352) box5498_8_gram73 box5498_8_gram74
private theorem box5498_8_gram72_checked : box5498_8_gram72.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram68_right = true :=
  Tree.checkToFrom_split_eq box5498_8_gram72_run box5498_8_gram72_left_eq box5498_8_gram72_right_eq box5498_8_gram73_checked box5498_8_gram74_checked

def box5498_8_gram68 : Tree 12 := .split 2 0x53877183 2 3 (82735117254352) box5498_8_gram69 box5498_8_gram72
private theorem box5498_8_gram68_checked : box5498_8_gram68.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram67_left = true :=
  Tree.checkToFrom_split_eq box5498_8_gram68_run box5498_8_gram68_left_eq box5498_8_gram68_right_eq box5498_8_gram69_checked box5498_8_gram72_checked

private def box5498_8_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram67_right.bind (run row5498Orientation.signs 8 0x312021b6b184b470b062748140314387b28371838163))).map Grid.toRows)
private def box5498_8_gram75_run0 : Option (Grid 12) := box5498_8_gram75_run0Rows.map Grid.ofRows
private theorem box5498_8_gram75_run0_eq : (box5498_8_gram67_right.bind (run row5498Orientation.signs 8 0x312021b6b184b470b062748140314387b28371838163)) = box5498_8_gram75_run0 := by decide +kernel

private def box5498_8_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram75_run0.bind (run row5498Orientation.signs 3 0x312021b6b184))).map Grid.toRows)
private def box5498_8_gram75_run8 : Option (Grid 12) := box5498_8_gram75_run8Rows.map Grid.ofRows
private theorem box5498_8_gram75_run8_eq : (box5498_8_gram75_run0.bind (run row5498Orientation.signs 3 0x312021b6b184)) = box5498_8_gram75_run8 := by decide +kernel

private theorem box5498_8_gram75_run : box5498_8_gram67_right.bind (run row5498Orientation.signs 11 0x312021b6b184b470b062748140314387b28371838163) = box5498_8_gram75_run8 :=
  run_from_eq row5498Orientation.signs 8 3 0x312021b6b184b470b062748140314387b28371838163 box5498_8_gram75_run0_eq (box5498_8_gram75_run8_eq)

def box5498_8_gram75 : Tree 12 := .close 11 0x312021b6b184b470b062748140314387b28371838163
private theorem box5498_8_gram75_checked : box5498_8_gram75.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram67_right = true :=
  Tree.checkToFrom_close_eq box5498_8_gram75_run (by decide +kernel)

def box5498_8_gram67 : Tree 12 := .split 0 0x0 3 8 (160892363325204) box5498_8_gram68 box5498_8_gram75
private theorem box5498_8_gram67_checked : box5498_8_gram67.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram51_right = true :=
  Tree.checkToFrom_split_eq box5498_8_gram67_run box5498_8_gram67_left_eq box5498_8_gram67_right_eq box5498_8_gram68_checked box5498_8_gram75_checked

def box5498_8_gram51 : Tree 12 := .split 0 0x0 2 8 (-160892363325204) box5498_8_gram52 box5498_8_gram67
private theorem box5498_8_gram51_checked : box5498_8_gram51.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box5498_8_gram51_run box5498_8_gram51_left_eq box5498_8_gram51_right_eq box5498_8_gram52_checked box5498_8_gram67_checked

def box5498_8_gram1 : Tree 12 := .split 7 0x6032326121303210726321303210 3 8 (114671920349500) box5498_8_gram2 box5498_8_gram51
theorem box5498_8_gram1_checked : box5498_8_gram1.checkToFrom row5498Orientation.signs (fun _ => false) box5498_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box5498_8_gram1_run box5498_8_gram1_left_eq box5498_8_gram1_right_eq box5498_8_gram2_checked box5498_8_gram51_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
