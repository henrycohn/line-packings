module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34500Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34500Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 34500 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box34500_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row34500Pattern row34500Cuts (199805979788291, 200235844854287)))).map Grid.toRows)
private def box34500_13_start : Option (Grid 11) := box34500_13_startRows.map Grid.ofRows
private theorem box34500_13_start_eq : (some (angleStart row34500Pattern row34500Cuts (199805979788291, 200235844854287))) = box34500_13_start := by decide +kernel

private def box34500_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_start.bind (run row34500Orientation.signs 4 0xa165549391539043))).map Grid.toRows)
private def box34500_13_gram0_run0 : Option (Grid 11) := box34500_13_gram0_run0Rows.map Grid.ofRows
private theorem box34500_13_gram0_run0_eq : (box34500_13_start.bind (run row34500Orientation.signs 4 0xa165549391539043)) = box34500_13_gram0_run0 := by decide +kernel

private theorem box34500_13_gram0_run : box34500_13_start.bind (run row34500Orientation.signs 4 0xa165549391539043) = box34500_13_gram0_run0 :=
  box34500_13_gram0_run0_eq

private def box34500_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram0_run0 0 0 0 7 (101213395657588) false).map Grid.toRows)
private def box34500_13_gram0_left : Option (Grid 11) := box34500_13_gram0_leftRows.map Grid.ofRows
private theorem box34500_13_gram0_left_eq : splitChild? row34500Orientation.signs box34500_13_gram0_run0 0 0 0 7 (101213395657588) false = box34500_13_gram0_left := by decide +kernel

private def box34500_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram0_run0 0 0 0 7 (101213395657588) true).map Grid.toRows)
private def box34500_13_gram0_right : Option (Grid 11) := box34500_13_gram0_rightRows.map Grid.ofRows
private theorem box34500_13_gram0_right_eq : splitChild? row34500Orientation.signs box34500_13_gram0_run0 0 0 0 7 (101213395657588) true = box34500_13_gram0_right := by decide +kernel

private def box34500_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram0_left.bind (run row34500Orientation.signs 1 0x9072))).map Grid.toRows)
private def box34500_13_gram1_run0 : Option (Grid 11) := box34500_13_gram1_run0Rows.map Grid.ofRows
private theorem box34500_13_gram1_run0_eq : (box34500_13_gram0_left.bind (run row34500Orientation.signs 1 0x9072)) = box34500_13_gram1_run0 := by decide +kernel

private theorem box34500_13_gram1_run : box34500_13_gram0_left.bind (run row34500Orientation.signs 1 0x9072) = box34500_13_gram1_run0 :=
  box34500_13_gram1_run0_eq

private def box34500_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram1_run0 0 0 4 7 (-101213395657589) false).map Grid.toRows)
private def box34500_13_gram1_left : Option (Grid 11) := box34500_13_gram1_leftRows.map Grid.ofRows
private theorem box34500_13_gram1_left_eq : splitChild? row34500Orientation.signs box34500_13_gram1_run0 0 0 4 7 (-101213395657589) false = box34500_13_gram1_left := by decide +kernel

private def box34500_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram1_run0 0 0 4 7 (-101213395657589) true).map Grid.toRows)
private def box34500_13_gram1_right : Option (Grid 11) := box34500_13_gram1_rightRows.map Grid.ofRows
private theorem box34500_13_gram1_right_eq : splitChild? row34500Orientation.signs box34500_13_gram1_run0 0 0 4 7 (-101213395657589) true = box34500_13_gram1_right := by decide +kernel

private def box34500_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram1_left.bind (run row34500Orientation.signs 3 0x713071947340))).map Grid.toRows)
private def box34500_13_gram2_run0 : Option (Grid 11) := box34500_13_gram2_run0Rows.map Grid.ofRows
private theorem box34500_13_gram2_run0_eq : (box34500_13_gram1_left.bind (run row34500Orientation.signs 3 0x713071947340)) = box34500_13_gram2_run0 := by decide +kernel

private theorem box34500_13_gram2_run : box34500_13_gram1_left.bind (run row34500Orientation.signs 3 0x713071947340) = box34500_13_gram2_run0 :=
  box34500_13_gram2_run0_eq

private def box34500_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram2_run0 0 0 0 7 (51702171059239) false).map Grid.toRows)
private def box34500_13_gram2_left : Option (Grid 11) := box34500_13_gram2_leftRows.map Grid.ofRows
private theorem box34500_13_gram2_left_eq : splitChild? row34500Orientation.signs box34500_13_gram2_run0 0 0 0 7 (51702171059239) false = box34500_13_gram2_left := by decide +kernel

private def box34500_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram2_run0 0 0 0 7 (51702171059239) true).map Grid.toRows)
private def box34500_13_gram2_right : Option (Grid 11) := box34500_13_gram2_rightRows.map Grid.ofRows
private theorem box34500_13_gram2_right_eq : splitChild? row34500Orientation.signs box34500_13_gram2_run0 0 0 0 7 (51702171059239) true = box34500_13_gram2_right := by decide +kernel

private def box34500_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram2_left.bind (run row34500Orientation.signs 5 0x70417490714074307310))).map Grid.toRows)
private def box34500_13_gram3_run0 : Option (Grid 11) := box34500_13_gram3_run0Rows.map Grid.ofRows
private theorem box34500_13_gram3_run0_eq : (box34500_13_gram2_left.bind (run row34500Orientation.signs 5 0x70417490714074307310)) = box34500_13_gram3_run0 := by decide +kernel

private theorem box34500_13_gram3_run : box34500_13_gram2_left.bind (run row34500Orientation.signs 5 0x70417490714074307310) = box34500_13_gram3_run0 :=
  box34500_13_gram3_run0_eq

def box34500_13_gram3 : Tree 11 := .close 5 0x70417490714074307310
private theorem box34500_13_gram3_checked : box34500_13_gram3.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box34500_13_gram3_run (by decide +kernel)

private def box34500_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram2_right.bind (run row34500Orientation.signs 8 0x754171407430731071a570947593a78173407130))).map Grid.toRows)
private def box34500_13_gram4_run0 : Option (Grid 11) := box34500_13_gram4_run0Rows.map Grid.ofRows
private theorem box34500_13_gram4_run0_eq : (box34500_13_gram2_right.bind (run row34500Orientation.signs 8 0x754171407430731071a570947593a78173407130)) = box34500_13_gram4_run0 := by decide +kernel

private def box34500_13_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram4_run0.bind (run row34500Orientation.signs 2 0x75417140))).map Grid.toRows)
private def box34500_13_gram4_run8 : Option (Grid 11) := box34500_13_gram4_run8Rows.map Grid.ofRows
private theorem box34500_13_gram4_run8_eq : (box34500_13_gram4_run0.bind (run row34500Orientation.signs 2 0x75417140)) = box34500_13_gram4_run8 := by decide +kernel

private theorem box34500_13_gram4_run : box34500_13_gram2_right.bind (run row34500Orientation.signs 10 0x754171407430731071a570947593a78173407130) = box34500_13_gram4_run8 :=
  run_from_eq row34500Orientation.signs 8 2 0x754171407430731071a570947593a78173407130 box34500_13_gram4_run0_eq (box34500_13_gram4_run8_eq)

def box34500_13_gram4 : Tree 11 := .close 10 0x754171407430731071a570947593a78173407130
private theorem box34500_13_gram4_checked : box34500_13_gram4.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram2_right = true :=
  Tree.checkToFrom_close_eq box34500_13_gram4_run (by decide +kernel)

def box34500_13_gram2 : Tree 11 := .split 3 0x713071947340 0 7 (51702171059239) box34500_13_gram3 box34500_13_gram4
private theorem box34500_13_gram2_checked : box34500_13_gram2.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box34500_13_gram2_run box34500_13_gram2_left_eq box34500_13_gram2_right_eq box34500_13_gram3_checked box34500_13_gram4_checked

private theorem box34500_13_gram5_run : box34500_13_gram1_right.bind (run row34500Orientation.signs 0 0x0) = box34500_13_gram1_right :=
  run_from_zero row34500Orientation.signs 0 box34500_13_gram1_right

private def box34500_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram1_right 0 0 4 7 (-51702171059240) false).map Grid.toRows)
private def box34500_13_gram5_left : Option (Grid 11) := box34500_13_gram5_leftRows.map Grid.ofRows
private theorem box34500_13_gram5_left_eq : splitChild? row34500Orientation.signs box34500_13_gram1_right 0 0 4 7 (-51702171059240) false = box34500_13_gram5_left := by decide +kernel

private def box34500_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram1_right 0 0 4 7 (-51702171059240) true).map Grid.toRows)
private def box34500_13_gram5_right : Option (Grid 11) := box34500_13_gram5_rightRows.map Grid.ofRows
private theorem box34500_13_gram5_right_eq : splitChild? row34500Orientation.signs box34500_13_gram1_right 0 0 4 7 (-51702171059240) true = box34500_13_gram5_right := by decide +kernel

private def box34500_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram5_left.bind (run row34500Orientation.signs 8 0x71949174914071407130719490747340))).map Grid.toRows)
private def box34500_13_gram6_run0 : Option (Grid 11) := box34500_13_gram6_run0Rows.map Grid.ofRows
private theorem box34500_13_gram6_run0_eq : (box34500_13_gram5_left.bind (run row34500Orientation.signs 8 0x71949174914071407130719490747340)) = box34500_13_gram6_run0 := by decide +kernel

private theorem box34500_13_gram6_run : box34500_13_gram5_left.bind (run row34500Orientation.signs 8 0x71949174914071407130719490747340) = box34500_13_gram6_run0 :=
  box34500_13_gram6_run0_eq

def box34500_13_gram6 : Tree 11 := .close 8 0x71949174914071407130719490747340
private theorem box34500_13_gram6_checked : box34500_13_gram6.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box34500_13_gram6_run (by decide +kernel)

private def box34500_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram5_right.bind (run row34500Orientation.signs 2 0x92744270))).map Grid.toRows)
private def box34500_13_gram7_run0 : Option (Grid 11) := box34500_13_gram7_run0Rows.map Grid.ofRows
private theorem box34500_13_gram7_run0_eq : (box34500_13_gram5_right.bind (run row34500Orientation.signs 2 0x92744270)) = box34500_13_gram7_run0 := by decide +kernel

private theorem box34500_13_gram7_run : box34500_13_gram5_right.bind (run row34500Orientation.signs 2 0x92744270) = box34500_13_gram7_run0 :=
  box34500_13_gram7_run0_eq

private def box34500_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram7_run0 0 0 0 7 (51702171059239) false).map Grid.toRows)
private def box34500_13_gram7_left : Option (Grid 11) := box34500_13_gram7_leftRows.map Grid.ofRows
private theorem box34500_13_gram7_left_eq : splitChild? row34500Orientation.signs box34500_13_gram7_run0 0 0 0 7 (51702171059239) false = box34500_13_gram7_left := by decide +kernel

private def box34500_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram7_run0 0 0 0 7 (51702171059239) true).map Grid.toRows)
private def box34500_13_gram7_right : Option (Grid 11) := box34500_13_gram7_rightRows.map Grid.ofRows
private theorem box34500_13_gram7_right_eq : splitChild? row34500Orientation.signs box34500_13_gram7_run0 0 0 0 7 (51702171059239) true = box34500_13_gram7_right := by decide +kernel

private def box34500_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram7_left.bind (run row34500Orientation.signs 7 0x3120324042303210427032707340))).map Grid.toRows)
private def box34500_13_gram8_run0 : Option (Grid 11) := box34500_13_gram8_run0Rows.map Grid.ofRows
private theorem box34500_13_gram8_run0_eq : (box34500_13_gram7_left.bind (run row34500Orientation.signs 7 0x3120324042303210427032707340)) = box34500_13_gram8_run0 := by decide +kernel

private theorem box34500_13_gram8_run : box34500_13_gram7_left.bind (run row34500Orientation.signs 7 0x3120324042303210427032707340) = box34500_13_gram8_run0 :=
  box34500_13_gram8_run0_eq

def box34500_13_gram8 : Tree 11 := .close 7 0x3120324042303210427032707340
private theorem box34500_13_gram8_checked : box34500_13_gram8.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box34500_13_gram8_run (by decide +kernel)

private def box34500_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram7_right.bind (run row34500Orientation.signs 8 0x218381a2a152a2818271a261218071406140612032105297a1956074829352938093a9537541762160217490a39092802180987082303210a0987195a98585938093a0517541987075409340914054302130521032105093804390729041847091409230913021303210927421748073907242703270734071407130))).map Grid.toRows)
private def box34500_13_gram9_run0 : Option (Grid 11) := box34500_13_gram9_run0Rows.map Grid.ofRows
private theorem box34500_13_gram9_run0_eq : (box34500_13_gram7_right.bind (run row34500Orientation.signs 8 0x218381a2a152a2818271a261218071406140612032105297a1956074829352938093a9537541762160217490a39092802180987082303210a0987195a98585938093a0517541987075409340914054302130521032105093804390729041847091409230913021303210927421748073907242703270734071407130)) = box34500_13_gram9_run0 := by decide +kernel

private def box34500_13_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram9_run0.bind (run row34500Orientation.signs 8 0x218381a2a152a2818271a261218071406140612032105297a1956074829352938093a9537541762160217490a39092802180987082303210a0987195a98585938093a05175419870754093409140543021305210321050938043907290418470914092309130213032109274))).map Grid.toRows)
private def box34500_13_gram9_run8 : Option (Grid 11) := box34500_13_gram9_run8Rows.map Grid.ofRows
private theorem box34500_13_gram9_run8_eq : (box34500_13_gram9_run0.bind (run row34500Orientation.signs 8 0x218381a2a152a2818271a261218071406140612032105297a1956074829352938093a9537541762160217490a39092802180987082303210a0987195a98585938093a05175419870754093409140543021305210321050938043907290418470914092309130213032109274)) = box34500_13_gram9_run8 := by decide +kernel

private def box34500_13_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram9_run8.bind (run row34500Orientation.signs 8 0x218381a2a152a2818271a261218071406140612032105297a1956074829352938093a9537541762160217490a39092802180987082303210a0987195a98585938093a051754198707540934091405430213052103210509380439072))).map Grid.toRows)
private def box34500_13_gram9_run16 : Option (Grid 11) := box34500_13_gram9_run16Rows.map Grid.ofRows
private theorem box34500_13_gram9_run16_eq : (box34500_13_gram9_run8.bind (run row34500Orientation.signs 8 0x218381a2a152a2818271a261218071406140612032105297a1956074829352938093a9537541762160217490a39092802180987082303210a0987195a98585938093a051754198707540934091405430213052103210509380439072)) = box34500_13_gram9_run16 := by decide +kernel

private def box34500_13_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram9_run16.bind (run row34500Orientation.signs 8 0x218381a2a152a2818271a261218071406140612032105297a1956074829352938093a9537541762160217490a39092802180987082303210a0987195a98585938093a0517541987075409340))).map Grid.toRows)
private def box34500_13_gram9_run24 : Option (Grid 11) := box34500_13_gram9_run24Rows.map Grid.ofRows
private theorem box34500_13_gram9_run24_eq : (box34500_13_gram9_run16.bind (run row34500Orientation.signs 8 0x218381a2a152a2818271a261218071406140612032105297a1956074829352938093a9537541762160217490a39092802180987082303210a0987195a98585938093a0517541987075409340)) = box34500_13_gram9_run24 := by decide +kernel

private def box34500_13_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram9_run24.bind (run row34500Orientation.signs 8 0x218381a2a152a2818271a261218071406140612032105297a1956074829352938093a9537541762160217490a39092802180987082303210a0987195))).map Grid.toRows)
private def box34500_13_gram9_run32 : Option (Grid 11) := box34500_13_gram9_run32Rows.map Grid.ofRows
private theorem box34500_13_gram9_run32_eq : (box34500_13_gram9_run24.bind (run row34500Orientation.signs 8 0x218381a2a152a2818271a261218071406140612032105297a1956074829352938093a9537541762160217490a39092802180987082303210a0987195)) = box34500_13_gram9_run32 := by decide +kernel

private def box34500_13_gram9_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram9_run32.bind (run row34500Orientation.signs 8 0x218381a2a152a2818271a261218071406140612032105297a1956074829352938093a9537541762160217490))).map Grid.toRows)
private def box34500_13_gram9_run40 : Option (Grid 11) := box34500_13_gram9_run40Rows.map Grid.ofRows
private theorem box34500_13_gram9_run40_eq : (box34500_13_gram9_run32.bind (run row34500Orientation.signs 8 0x218381a2a152a2818271a261218071406140612032105297a1956074829352938093a9537541762160217490)) = box34500_13_gram9_run40 := by decide +kernel

private def box34500_13_gram9_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram9_run40.bind (run row34500Orientation.signs 8 0x218381a2a152a2818271a261218071406140612032105297a1956074))).map Grid.toRows)
private def box34500_13_gram9_run48 : Option (Grid 11) := box34500_13_gram9_run48Rows.map Grid.ofRows
private theorem box34500_13_gram9_run48_eq : (box34500_13_gram9_run40.bind (run row34500Orientation.signs 8 0x218381a2a152a2818271a261218071406140612032105297a1956074)) = box34500_13_gram9_run48 := by decide +kernel

private def box34500_13_gram9_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram9_run48.bind (run row34500Orientation.signs 6 0x218381a2a152a2818271a261))).map Grid.toRows)
private def box34500_13_gram9_run56 : Option (Grid 11) := box34500_13_gram9_run56Rows.map Grid.ofRows
private theorem box34500_13_gram9_run56_eq : (box34500_13_gram9_run48.bind (run row34500Orientation.signs 6 0x218381a2a152a2818271a261)) = box34500_13_gram9_run56 := by decide +kernel

private theorem box34500_13_gram9_run : box34500_13_gram7_right.bind (run row34500Orientation.signs 62 0x218381a2a152a2818271a261218071406140612032105297a1956074829352938093a9537541762160217490a39092802180987082303210a0987195a98585938093a0517541987075409340914054302130521032105093804390729041847091409230913021303210927421748073907242703270734071407130) = box34500_13_gram9_run56 :=
  run_from_eq row34500Orientation.signs 8 54 0x218381a2a152a2818271a261218071406140612032105297a1956074829352938093a9537541762160217490a39092802180987082303210a0987195a98585938093a0517541987075409340914054302130521032105093804390729041847091409230913021303210927421748073907242703270734071407130 box34500_13_gram9_run0_eq (run_from_eq row34500Orientation.signs 8 46 0x218381a2a152a2818271a261218071406140612032105297a1956074829352938093a9537541762160217490a39092802180987082303210a0987195a98585938093a05175419870754093409140543021305210321050938043907290418470914092309130213032109274 box34500_13_gram9_run8_eq (run_from_eq row34500Orientation.signs 8 38 0x218381a2a152a2818271a261218071406140612032105297a1956074829352938093a9537541762160217490a39092802180987082303210a0987195a98585938093a051754198707540934091405430213052103210509380439072 box34500_13_gram9_run16_eq (run_from_eq row34500Orientation.signs 8 30 0x218381a2a152a2818271a261218071406140612032105297a1956074829352938093a9537541762160217490a39092802180987082303210a0987195a98585938093a0517541987075409340 box34500_13_gram9_run24_eq (run_from_eq row34500Orientation.signs 8 22 0x218381a2a152a2818271a261218071406140612032105297a1956074829352938093a9537541762160217490a39092802180987082303210a0987195 box34500_13_gram9_run32_eq (run_from_eq row34500Orientation.signs 8 14 0x218381a2a152a2818271a261218071406140612032105297a1956074829352938093a9537541762160217490 box34500_13_gram9_run40_eq (run_from_eq row34500Orientation.signs 8 6 0x218381a2a152a2818271a261218071406140612032105297a1956074 box34500_13_gram9_run48_eq (box34500_13_gram9_run56_eq)))))))

def box34500_13_gram9 : Tree 11 := .close 62 0x218381a2a152a2818271a261218071406140612032105297a1956074829352938093a9537541762160217490a39092802180987082303210a0987195a98585938093a0517541987075409340914054302130521032105093804390729041847091409230913021303210927421748073907242703270734071407130
private theorem box34500_13_gram9_checked : box34500_13_gram9.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram7_right = true :=
  Tree.checkToFrom_close_eq box34500_13_gram9_run (by decide +kernel)

def box34500_13_gram7 : Tree 11 := .split 2 0x92744270 0 7 (51702171059239) box34500_13_gram8 box34500_13_gram9
private theorem box34500_13_gram7_checked : box34500_13_gram7.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box34500_13_gram7_run box34500_13_gram7_left_eq box34500_13_gram7_right_eq box34500_13_gram8_checked box34500_13_gram9_checked

def box34500_13_gram5 : Tree 11 := .split 0 0x0 4 7 (-51702171059240) box34500_13_gram6 box34500_13_gram7
private theorem box34500_13_gram5_checked : box34500_13_gram5.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box34500_13_gram5_run box34500_13_gram5_left_eq box34500_13_gram5_right_eq box34500_13_gram6_checked box34500_13_gram7_checked

def box34500_13_gram1 : Tree 11 := .split 1 0x9072 4 7 (-101213395657589) box34500_13_gram2 box34500_13_gram5
private theorem box34500_13_gram1_checked : box34500_13_gram1.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box34500_13_gram1_run box34500_13_gram1_left_eq box34500_13_gram1_right_eq box34500_13_gram2_checked box34500_13_gram5_checked

private theorem box34500_13_gram10_run : box34500_13_gram0_right.bind (run row34500Orientation.signs 0 0x0) = box34500_13_gram0_right :=
  run_from_zero row34500Orientation.signs 0 box34500_13_gram0_right

private def box34500_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram0_right 0 0 4 7 (-101213395657589) false).map Grid.toRows)
private def box34500_13_gram10_left : Option (Grid 11) := box34500_13_gram10_leftRows.map Grid.ofRows
private theorem box34500_13_gram10_left_eq : splitChild? row34500Orientation.signs box34500_13_gram0_right 0 0 4 7 (-101213395657589) false = box34500_13_gram10_left := by decide +kernel

private def box34500_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram0_right 0 0 4 7 (-101213395657589) true).map Grid.toRows)
private def box34500_13_gram10_right : Option (Grid 11) := box34500_13_gram10_rightRows.map Grid.ofRows
private theorem box34500_13_gram10_right_eq : splitChild? row34500Orientation.signs box34500_13_gram0_right 0 0 4 7 (-101213395657589) true = box34500_13_gram10_right := by decide +kernel

private theorem box34500_13_gram11_run : box34500_13_gram10_left.bind (run row34500Orientation.signs 0 0x0) = box34500_13_gram10_left :=
  run_from_zero row34500Orientation.signs 0 box34500_13_gram10_left

private def box34500_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram10_left 0 0 0 7 (150724620255937) false).map Grid.toRows)
private def box34500_13_gram11_left : Option (Grid 11) := box34500_13_gram11_leftRows.map Grid.ofRows
private theorem box34500_13_gram11_left_eq : splitChild? row34500Orientation.signs box34500_13_gram10_left 0 0 0 7 (150724620255937) false = box34500_13_gram11_left := by decide +kernel

private def box34500_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram10_left 0 0 0 7 (150724620255937) true).map Grid.toRows)
private def box34500_13_gram11_right : Option (Grid 11) := box34500_13_gram11_rightRows.map Grid.ofRows
private theorem box34500_13_gram11_right_eq : splitChild? row34500Orientation.signs box34500_13_gram10_left 0 0 0 7 (150724620255937) true = box34500_13_gram11_right := by decide +kernel

private def box34500_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram11_left.bind (run row34500Orientation.signs 2 0x71307340))).map Grid.toRows)
private def box34500_13_gram12_run0 : Option (Grid 11) := box34500_13_gram12_run0Rows.map Grid.ofRows
private theorem box34500_13_gram12_run0_eq : (box34500_13_gram11_left.bind (run row34500Orientation.signs 2 0x71307340)) = box34500_13_gram12_run0 := by decide +kernel

private theorem box34500_13_gram12_run : box34500_13_gram11_left.bind (run row34500Orientation.signs 2 0x71307340) = box34500_13_gram12_run0 :=
  box34500_13_gram12_run0_eq

private def box34500_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram12_run0 0 0 4 7 (-150724620255938) false).map Grid.toRows)
private def box34500_13_gram12_left : Option (Grid 11) := box34500_13_gram12_leftRows.map Grid.ofRows
private theorem box34500_13_gram12_left_eq : splitChild? row34500Orientation.signs box34500_13_gram12_run0 0 0 4 7 (-150724620255938) false = box34500_13_gram12_left := by decide +kernel

private def box34500_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram12_run0 0 0 4 7 (-150724620255938) true).map Grid.toRows)
private def box34500_13_gram12_right : Option (Grid 11) := box34500_13_gram12_rightRows.map Grid.ofRows
private theorem box34500_13_gram12_right_eq : splitChild? row34500Orientation.signs box34500_13_gram12_run0 0 0 4 7 (-150724620255938) true = box34500_13_gram12_right := by decide +kernel

private def box34500_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram12_left.bind (run row34500Orientation.signs 8 0x731071a5a184a781a460a1756072a781a761a061a0517690964090879875a1655073804360726571847185417130549771a5a4758475769475937340))).map Grid.toRows)
private def box34500_13_gram13_run0 : Option (Grid 11) := box34500_13_gram13_run0Rows.map Grid.ofRows
private theorem box34500_13_gram13_run0_eq : (box34500_13_gram12_left.bind (run row34500Orientation.signs 8 0x731071a5a184a781a460a1756072a781a761a061a0517690964090879875a1655073804360726571847185417130549771a5a4758475769475937340)) = box34500_13_gram13_run0 := by decide +kernel

private def box34500_13_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram13_run0.bind (run row34500Orientation.signs 8 0x731071a5a184a781a460a1756072a781a761a061a0517690964090879875a165507380436072657184718541))).map Grid.toRows)
private def box34500_13_gram13_run8 : Option (Grid 11) := box34500_13_gram13_run8Rows.map Grid.ofRows
private theorem box34500_13_gram13_run8_eq : (box34500_13_gram13_run0.bind (run row34500Orientation.signs 8 0x731071a5a184a781a460a1756072a781a761a061a0517690964090879875a165507380436072657184718541)) = box34500_13_gram13_run8 := by decide +kernel

private def box34500_13_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram13_run8.bind (run row34500Orientation.signs 8 0x731071a5a184a781a460a1756072a781a761a061a051769096409087))).map Grid.toRows)
private def box34500_13_gram13_run16 : Option (Grid 11) := box34500_13_gram13_run16Rows.map Grid.ofRows
private theorem box34500_13_gram13_run16_eq : (box34500_13_gram13_run8.bind (run row34500Orientation.signs 8 0x731071a5a184a781a460a1756072a781a761a061a051769096409087)) = box34500_13_gram13_run16 := by decide +kernel

private def box34500_13_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram13_run16.bind (run row34500Orientation.signs 6 0x731071a5a184a781a460a175))).map Grid.toRows)
private def box34500_13_gram13_run24 : Option (Grid 11) := box34500_13_gram13_run24Rows.map Grid.ofRows
private theorem box34500_13_gram13_run24_eq : (box34500_13_gram13_run16.bind (run row34500Orientation.signs 6 0x731071a5a184a781a460a175)) = box34500_13_gram13_run24 := by decide +kernel

private theorem box34500_13_gram13_run : box34500_13_gram12_left.bind (run row34500Orientation.signs 30 0x731071a5a184a781a460a1756072a781a761a061a0517690964090879875a1655073804360726571847185417130549771a5a4758475769475937340) = box34500_13_gram13_run24 :=
  run_from_eq row34500Orientation.signs 8 22 0x731071a5a184a781a460a1756072a781a761a061a0517690964090879875a1655073804360726571847185417130549771a5a4758475769475937340 box34500_13_gram13_run0_eq (run_from_eq row34500Orientation.signs 8 14 0x731071a5a184a781a460a1756072a781a761a061a0517690964090879875a165507380436072657184718541 box34500_13_gram13_run8_eq (run_from_eq row34500Orientation.signs 8 6 0x731071a5a184a781a460a1756072a781a761a061a051769096409087 box34500_13_gram13_run16_eq (box34500_13_gram13_run24_eq)))

def box34500_13_gram13 : Tree 11 := .close 30 0x731071a5a184a781a460a1756072a781a761a061a0517690964090879875a1655073804360726571847185417130549771a5a4758475769475937340
private theorem box34500_13_gram13_checked : box34500_13_gram13.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram12_left = true :=
  Tree.checkToFrom_close_eq box34500_13_gram13_run (by decide +kernel)

private def box34500_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram12_right.bind (run row34500Orientation.signs 2 0x75947194))).map Grid.toRows)
private def box34500_13_gram14_run0 : Option (Grid 11) := box34500_13_gram14_run0Rows.map Grid.ofRows
private theorem box34500_13_gram14_run0_eq : (box34500_13_gram12_right.bind (run row34500Orientation.signs 2 0x75947194)) = box34500_13_gram14_run0 := by decide +kernel

private theorem box34500_13_gram14_run : box34500_13_gram12_right.bind (run row34500Orientation.signs 2 0x75947194) = box34500_13_gram14_run0 :=
  box34500_13_gram14_run0_eq

private def box34500_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram14_run0 0 0 0 7 (125969007956762) false).map Grid.toRows)
private def box34500_13_gram14_left : Option (Grid 11) := box34500_13_gram14_leftRows.map Grid.ofRows
private theorem box34500_13_gram14_left_eq : splitChild? row34500Orientation.signs box34500_13_gram14_run0 0 0 0 7 (125969007956762) false = box34500_13_gram14_left := by decide +kernel

private def box34500_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram14_run0 0 0 0 7 (125969007956762) true).map Grid.toRows)
private def box34500_13_gram14_right : Option (Grid 11) := box34500_13_gram14_rightRows.map Grid.ofRows
private theorem box34500_13_gram14_right_eq : splitChild? row34500Orientation.signs box34500_13_gram14_run0 0 0 0 7 (125969007956762) true = box34500_13_gram14_right := by decide +kernel

private def box34500_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram14_left.bind (run row34500Orientation.signs 3 0x709490749072))).map Grid.toRows)
private def box34500_13_gram15_run0 : Option (Grid 11) := box34500_13_gram15_run0Rows.map Grid.ofRows
private theorem box34500_13_gram15_run0_eq : (box34500_13_gram14_left.bind (run row34500Orientation.signs 3 0x709490749072)) = box34500_13_gram15_run0 := by decide +kernel

private theorem box34500_13_gram15_run : box34500_13_gram14_left.bind (run row34500Orientation.signs 3 0x709490749072) = box34500_13_gram15_run0 :=
  box34500_13_gram15_run0_eq

def box34500_13_gram15 : Tree 11 := .close 3 0x709490749072
private theorem box34500_13_gram15_checked : box34500_13_gram15.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box34500_13_gram15_run (by decide +kernel)

private def box34500_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram14_right.bind (run row34500Orientation.signs 8 0x70949074905450435471759373407140))).map Grid.toRows)
private def box34500_13_gram16_run0 : Option (Grid 11) := box34500_13_gram16_run0Rows.map Grid.ofRows
private theorem box34500_13_gram16_run0_eq : (box34500_13_gram14_right.bind (run row34500Orientation.signs 8 0x70949074905450435471759373407140)) = box34500_13_gram16_run0 := by decide +kernel

private theorem box34500_13_gram16_run : box34500_13_gram14_right.bind (run row34500Orientation.signs 8 0x70949074905450435471759373407140) = box34500_13_gram16_run0 :=
  box34500_13_gram16_run0_eq

def box34500_13_gram16 : Tree 11 := .close 8 0x70949074905450435471759373407140
private theorem box34500_13_gram16_checked : box34500_13_gram16.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box34500_13_gram16_run (by decide +kernel)

def box34500_13_gram14 : Tree 11 := .split 2 0x75947194 0 7 (125969007956762) box34500_13_gram15 box34500_13_gram16
private theorem box34500_13_gram14_checked : box34500_13_gram14.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram12_right = true :=
  Tree.checkToFrom_split_eq box34500_13_gram14_run box34500_13_gram14_left_eq box34500_13_gram14_right_eq box34500_13_gram15_checked box34500_13_gram16_checked

def box34500_13_gram12 : Tree 11 := .split 2 0x71307340 4 7 (-150724620255938) box34500_13_gram13 box34500_13_gram14
private theorem box34500_13_gram12_checked : box34500_13_gram12.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram11_left = true :=
  Tree.checkToFrom_split_eq box34500_13_gram12_run box34500_13_gram12_left_eq box34500_13_gram12_right_eq box34500_13_gram13_checked box34500_13_gram14_checked

private def box34500_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram11_right.bind (run row34500Orientation.signs 1 0x7320))).map Grid.toRows)
private def box34500_13_gram17_run0 : Option (Grid 11) := box34500_13_gram17_run0Rows.map Grid.ofRows
private theorem box34500_13_gram17_run0_eq : (box34500_13_gram11_right.bind (run row34500Orientation.signs 1 0x7320)) = box34500_13_gram17_run0 := by decide +kernel

private theorem box34500_13_gram17_run : box34500_13_gram11_right.bind (run row34500Orientation.signs 1 0x7320) = box34500_13_gram17_run0 :=
  box34500_13_gram17_run0_eq

private def box34500_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram17_run0 0 0 4 7 (-150724620255938) false).map Grid.toRows)
private def box34500_13_gram17_left : Option (Grid 11) := box34500_13_gram17_leftRows.map Grid.ofRows
private theorem box34500_13_gram17_left_eq : splitChild? row34500Orientation.signs box34500_13_gram17_run0 0 0 4 7 (-150724620255938) false = box34500_13_gram17_left := by decide +kernel

private def box34500_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram17_run0 0 0 4 7 (-150724620255938) true).map Grid.toRows)
private def box34500_13_gram17_right : Option (Grid 11) := box34500_13_gram17_rightRows.map Grid.ofRows
private theorem box34500_13_gram17_right_eq : splitChild? row34500Orientation.signs box34500_13_gram17_run0 0 0 4 7 (-150724620255938) true = box34500_13_gram17_right := by decide +kernel

private def box34500_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram17_left.bind (run row34500Orientation.signs 8 0x9273607232907620927360729062329076209273607290623290762092736072329076206072906276209273925360725273762052877593607282703270769473948074))).map Grid.toRows)
private def box34500_13_gram18_run0 : Option (Grid 11) := box34500_13_gram18_run0Rows.map Grid.ofRows
private theorem box34500_13_gram18_run0_eq : (box34500_13_gram17_left.bind (run row34500Orientation.signs 8 0x9273607232907620927360729062329076209273607290623290762092736072329076206072906276209273925360725273762052877593607282703270769473948074)) = box34500_13_gram18_run0 := by decide +kernel

private def box34500_13_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram18_run0.bind (run row34500Orientation.signs 8 0x92736072329076209273607290623290762092736072906232907620927360723290762060729062762092739253607252737620))).map Grid.toRows)
private def box34500_13_gram18_run8 : Option (Grid 11) := box34500_13_gram18_run8Rows.map Grid.ofRows
private theorem box34500_13_gram18_run8_eq : (box34500_13_gram18_run0.bind (run row34500Orientation.signs 8 0x92736072329076209273607290623290762092736072906232907620927360723290762060729062762092739253607252737620)) = box34500_13_gram18_run8 := by decide +kernel

private def box34500_13_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram18_run8.bind (run row34500Orientation.signs 8 0x927360723290762092736072906232907620927360729062329076209273607232907620))).map Grid.toRows)
private def box34500_13_gram18_run16 : Option (Grid 11) := box34500_13_gram18_run16Rows.map Grid.ofRows
private theorem box34500_13_gram18_run16_eq : (box34500_13_gram18_run8.bind (run row34500Orientation.signs 8 0x927360723290762092736072906232907620927360729062329076209273607232907620)) = box34500_13_gram18_run16 := by decide +kernel

private def box34500_13_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram18_run16.bind (run row34500Orientation.signs 8 0x9273607232907620927360729062329076209273))).map Grid.toRows)
private def box34500_13_gram18_run24 : Option (Grid 11) := box34500_13_gram18_run24Rows.map Grid.ofRows
private theorem box34500_13_gram18_run24_eq : (box34500_13_gram18_run16.bind (run row34500Orientation.signs 8 0x9273607232907620927360729062329076209273)) = box34500_13_gram18_run24 := by decide +kernel

private def box34500_13_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram18_run24.bind (run row34500Orientation.signs 2 0x92736072))).map Grid.toRows)
private def box34500_13_gram18_run32 : Option (Grid 11) := box34500_13_gram18_run32Rows.map Grid.ofRows
private theorem box34500_13_gram18_run32_eq : (box34500_13_gram18_run24.bind (run row34500Orientation.signs 2 0x92736072)) = box34500_13_gram18_run32 := by decide +kernel

private theorem box34500_13_gram18_run : box34500_13_gram17_left.bind (run row34500Orientation.signs 34 0x9273607232907620927360729062329076209273607290623290762092736072329076206072906276209273925360725273762052877593607282703270769473948074) = box34500_13_gram18_run32 :=
  run_from_eq row34500Orientation.signs 8 26 0x9273607232907620927360729062329076209273607290623290762092736072329076206072906276209273925360725273762052877593607282703270769473948074 box34500_13_gram18_run0_eq (run_from_eq row34500Orientation.signs 8 18 0x92736072329076209273607290623290762092736072906232907620927360723290762060729062762092739253607252737620 box34500_13_gram18_run8_eq (run_from_eq row34500Orientation.signs 8 10 0x927360723290762092736072906232907620927360729062329076209273607232907620 box34500_13_gram18_run16_eq (run_from_eq row34500Orientation.signs 8 2 0x9273607232907620927360729062329076209273 box34500_13_gram18_run24_eq (box34500_13_gram18_run32_eq))))

private def box34500_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram18_run32 0 0 0 7 (175480232555112) false).map Grid.toRows)
private def box34500_13_gram18_left : Option (Grid 11) := box34500_13_gram18_leftRows.map Grid.ofRows
private theorem box34500_13_gram18_left_eq : splitChild? row34500Orientation.signs box34500_13_gram18_run32 0 0 0 7 (175480232555112) false = box34500_13_gram18_left := by decide +kernel

private def box34500_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram18_run32 0 0 0 7 (175480232555112) true).map Grid.toRows)
private def box34500_13_gram18_right : Option (Grid 11) := box34500_13_gram18_rightRows.map Grid.ofRows
private theorem box34500_13_gram18_right_eq : splitChild? row34500Orientation.signs box34500_13_gram18_run32 0 0 0 7 (175480232555112) true = box34500_13_gram18_right := by decide +kernel

private def box34500_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram18_left.bind (run row34500Orientation.signs 8 0xa261a251213032102196a186a1755293927386a1a781329096408640914061407130213084979087a195a975719475939273807360729832913282703270734021307620))).map Grid.toRows)
private def box34500_13_gram19_run0 : Option (Grid 11) := box34500_13_gram19_run0Rows.map Grid.ofRows
private theorem box34500_13_gram19_run0_eq : (box34500_13_gram18_left.bind (run row34500Orientation.signs 8 0xa261a251213032102196a186a1755293927386a1a781329096408640914061407130213084979087a195a975719475939273807360729832913282703270734021307620)) = box34500_13_gram19_run0 := by decide +kernel

private def box34500_13_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram19_run0.bind (run row34500Orientation.signs 8 0xa261a251213032102196a186a1755293927386a1a781329096408640914061407130213084979087a195a9757194759392738073))).map Grid.toRows)
private def box34500_13_gram19_run8 : Option (Grid 11) := box34500_13_gram19_run8Rows.map Grid.ofRows
private theorem box34500_13_gram19_run8_eq : (box34500_13_gram19_run0.bind (run row34500Orientation.signs 8 0xa261a251213032102196a186a1755293927386a1a781329096408640914061407130213084979087a195a9757194759392738073)) = box34500_13_gram19_run8 := by decide +kernel

private def box34500_13_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram19_run8.bind (run row34500Orientation.signs 8 0xa261a251213032102196a186a1755293927386a1a7813290964086409140614071302130))).map Grid.toRows)
private def box34500_13_gram19_run16 : Option (Grid 11) := box34500_13_gram19_run16Rows.map Grid.ofRows
private theorem box34500_13_gram19_run16_eq : (box34500_13_gram19_run8.bind (run row34500Orientation.signs 8 0xa261a251213032102196a186a1755293927386a1a7813290964086409140614071302130)) = box34500_13_gram19_run16 := by decide +kernel

private def box34500_13_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram19_run16.bind (run row34500Orientation.signs 8 0xa261a251213032102196a186a1755293927386a1))).map Grid.toRows)
private def box34500_13_gram19_run24 : Option (Grid 11) := box34500_13_gram19_run24Rows.map Grid.ofRows
private theorem box34500_13_gram19_run24_eq : (box34500_13_gram19_run16.bind (run row34500Orientation.signs 8 0xa261a251213032102196a186a1755293927386a1)) = box34500_13_gram19_run24 := by decide +kernel

private def box34500_13_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram19_run24.bind (run row34500Orientation.signs 2 0xa261a251))).map Grid.toRows)
private def box34500_13_gram19_run32 : Option (Grid 11) := box34500_13_gram19_run32Rows.map Grid.ofRows
private theorem box34500_13_gram19_run32_eq : (box34500_13_gram19_run24.bind (run row34500Orientation.signs 2 0xa261a251)) = box34500_13_gram19_run32 := by decide +kernel

private theorem box34500_13_gram19_run : box34500_13_gram18_left.bind (run row34500Orientation.signs 34 0xa261a251213032102196a186a1755293927386a1a781329096408640914061407130213084979087a195a975719475939273807360729832913282703270734021307620) = box34500_13_gram19_run32 :=
  run_from_eq row34500Orientation.signs 8 26 0xa261a251213032102196a186a1755293927386a1a781329096408640914061407130213084979087a195a975719475939273807360729832913282703270734021307620 box34500_13_gram19_run0_eq (run_from_eq row34500Orientation.signs 8 18 0xa261a251213032102196a186a1755293927386a1a781329096408640914061407130213084979087a195a9757194759392738073 box34500_13_gram19_run8_eq (run_from_eq row34500Orientation.signs 8 10 0xa261a251213032102196a186a1755293927386a1a7813290964086409140614071302130 box34500_13_gram19_run16_eq (run_from_eq row34500Orientation.signs 8 2 0xa261a251213032102196a186a1755293927386a1 box34500_13_gram19_run24_eq (box34500_13_gram19_run32_eq))))

def box34500_13_gram19 : Tree 11 := .close 34 0xa261a251213032102196a186a1755293927386a1a781329096408640914061407130213084979087a195a975719475939273807360729832913282703270734021307620
private theorem box34500_13_gram19_checked : box34500_13_gram19.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box34500_13_gram19_run (by decide +kernel)

private def box34500_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram18_right.bind (run row34500Orientation.signs 8 0x81a6a175a7818640614071308497a195a975759398736072983291328270327076407340213076207320))).map Grid.toRows)
private def box34500_13_gram20_run0 : Option (Grid 11) := box34500_13_gram20_run0Rows.map Grid.ofRows
private theorem box34500_13_gram20_run0_eq : (box34500_13_gram18_right.bind (run row34500Orientation.signs 8 0x81a6a175a7818640614071308497a195a975759398736072983291328270327076407340213076207320)) = box34500_13_gram20_run0 := by decide +kernel

private def box34500_13_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram20_run0.bind (run row34500Orientation.signs 8 0x81a6a175a7818640614071308497a195a9757593987360729832))).map Grid.toRows)
private def box34500_13_gram20_run8 : Option (Grid 11) := box34500_13_gram20_run8Rows.map Grid.ofRows
private theorem box34500_13_gram20_run8_eq : (box34500_13_gram20_run0.bind (run row34500Orientation.signs 8 0x81a6a175a7818640614071308497a195a9757593987360729832)) = box34500_13_gram20_run8 := by decide +kernel

private def box34500_13_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram20_run8.bind (run row34500Orientation.signs 5 0x81a6a175a78186406140))).map Grid.toRows)
private def box34500_13_gram20_run16 : Option (Grid 11) := box34500_13_gram20_run16Rows.map Grid.ofRows
private theorem box34500_13_gram20_run16_eq : (box34500_13_gram20_run8.bind (run row34500Orientation.signs 5 0x81a6a175a78186406140)) = box34500_13_gram20_run16 := by decide +kernel

private theorem box34500_13_gram20_run : box34500_13_gram18_right.bind (run row34500Orientation.signs 21 0x81a6a175a7818640614071308497a195a975759398736072983291328270327076407340213076207320) = box34500_13_gram20_run16 :=
  run_from_eq row34500Orientation.signs 8 13 0x81a6a175a7818640614071308497a195a975759398736072983291328270327076407340213076207320 box34500_13_gram20_run0_eq (run_from_eq row34500Orientation.signs 8 5 0x81a6a175a7818640614071308497a195a9757593987360729832 box34500_13_gram20_run8_eq (box34500_13_gram20_run16_eq))

def box34500_13_gram20 : Tree 11 := .close 21 0x81a6a175a7818640614071308497a195a975759398736072983291328270327076407340213076207320
private theorem box34500_13_gram20_checked : box34500_13_gram20.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box34500_13_gram20_run (by decide +kernel)

def box34500_13_gram18 : Tree 11 := .split 34 0x9273607232907620927360729062329076209273607290623290762092736072329076206072906276209273925360725273762052877593607282703270769473948074 0 7 (175480232555112) box34500_13_gram19 box34500_13_gram20
private theorem box34500_13_gram18_checked : box34500_13_gram18.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram17_left = true :=
  Tree.checkToFrom_split_eq box34500_13_gram18_run box34500_13_gram18_left_eq box34500_13_gram18_right_eq box34500_13_gram19_checked box34500_13_gram20_checked

private theorem box34500_13_gram21_run : box34500_13_gram17_right.bind (run row34500Orientation.signs 0 0x0) = box34500_13_gram17_right :=
  run_from_zero row34500Orientation.signs 0 box34500_13_gram17_right

private def box34500_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram17_right 0 0 0 7 (175480232555112) false).map Grid.toRows)
private def box34500_13_gram21_left : Option (Grid 11) := box34500_13_gram21_leftRows.map Grid.ofRows
private theorem box34500_13_gram21_left_eq : splitChild? row34500Orientation.signs box34500_13_gram17_right 0 0 0 7 (175480232555112) false = box34500_13_gram21_left := by decide +kernel

private def box34500_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram17_right 0 0 0 7 (175480232555112) true).map Grid.toRows)
private def box34500_13_gram21_right : Option (Grid 11) := box34500_13_gram21_rightRows.map Grid.ofRows
private theorem box34500_13_gram21_right_eq : splitChild? row34500Orientation.signs box34500_13_gram17_right 0 0 0 7 (175480232555112) true = box34500_13_gram21_right := by decide +kernel

private def box34500_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram21_left.bind (run row34500Orientation.signs 2 0x71307340))).map Grid.toRows)
private def box34500_13_gram22_run0 : Option (Grid 11) := box34500_13_gram22_run0Rows.map Grid.ofRows
private theorem box34500_13_gram22_run0_eq : (box34500_13_gram21_left.bind (run row34500Orientation.signs 2 0x71307340)) = box34500_13_gram22_run0 := by decide +kernel

private theorem box34500_13_gram22_run : box34500_13_gram21_left.bind (run row34500Orientation.signs 2 0x71307340) = box34500_13_gram22_run0 :=
  box34500_13_gram22_run0_eq

private def box34500_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram22_run0 0 0 4 7 (-125969007956764) false).map Grid.toRows)
private def box34500_13_gram22_left : Option (Grid 11) := box34500_13_gram22_leftRows.map Grid.ofRows
private theorem box34500_13_gram22_left_eq : splitChild? row34500Orientation.signs box34500_13_gram22_run0 0 0 4 7 (-125969007956764) false = box34500_13_gram22_left := by decide +kernel

private def box34500_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram22_run0 0 0 4 7 (-125969007956764) true).map Grid.toRows)
private def box34500_13_gram22_right : Option (Grid 11) := box34500_13_gram22_rightRows.map Grid.ofRows
private theorem box34500_13_gram22_right_eq : splitChild? row34500Orientation.signs box34500_13_gram22_run0 0 0 4 7 (-125969007956764) true = box34500_13_gram22_right := by decide +kernel

private def box34500_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram22_left.bind (run row34500Orientation.signs 8 0x709490749054504354715497759373407140))).map Grid.toRows)
private def box34500_13_gram23_run0 : Option (Grid 11) := box34500_13_gram23_run0Rows.map Grid.ofRows
private theorem box34500_13_gram23_run0_eq : (box34500_13_gram22_left.bind (run row34500Orientation.signs 8 0x709490749054504354715497759373407140)) = box34500_13_gram23_run0 := by decide +kernel

private def box34500_13_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram23_run0.bind (run row34500Orientation.signs 1 0x7094))).map Grid.toRows)
private def box34500_13_gram23_run8 : Option (Grid 11) := box34500_13_gram23_run8Rows.map Grid.ofRows
private theorem box34500_13_gram23_run8_eq : (box34500_13_gram23_run0.bind (run row34500Orientation.signs 1 0x7094)) = box34500_13_gram23_run8 := by decide +kernel

private theorem box34500_13_gram23_run : box34500_13_gram22_left.bind (run row34500Orientation.signs 9 0x709490749054504354715497759373407140) = box34500_13_gram23_run8 :=
  run_from_eq row34500Orientation.signs 8 1 0x709490749054504354715497759373407140 box34500_13_gram23_run0_eq (box34500_13_gram23_run8_eq)

def box34500_13_gram23 : Tree 11 := .close 9 0x709490749054504354715497759373407140
private theorem box34500_13_gram23_checked : box34500_13_gram23.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram22_left = true :=
  Tree.checkToFrom_close_eq box34500_13_gram23_run (by decide +kernel)

private def box34500_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram22_right.bind (run row34500Orientation.signs 8 0x9471714074107194917491769674764242707140))).map Grid.toRows)
private def box34500_13_gram24_run0 : Option (Grid 11) := box34500_13_gram24_run0Rows.map Grid.ofRows
private theorem box34500_13_gram24_run0_eq : (box34500_13_gram22_right.bind (run row34500Orientation.signs 8 0x9471714074107194917491769674764242707140)) = box34500_13_gram24_run0 := by decide +kernel

private def box34500_13_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram24_run0.bind (run row34500Orientation.signs 2 0x94717140))).map Grid.toRows)
private def box34500_13_gram24_run8 : Option (Grid 11) := box34500_13_gram24_run8Rows.map Grid.ofRows
private theorem box34500_13_gram24_run8_eq : (box34500_13_gram24_run0.bind (run row34500Orientation.signs 2 0x94717140)) = box34500_13_gram24_run8 := by decide +kernel

private theorem box34500_13_gram24_run : box34500_13_gram22_right.bind (run row34500Orientation.signs 10 0x9471714074107194917491769674764242707140) = box34500_13_gram24_run8 :=
  run_from_eq row34500Orientation.signs 8 2 0x9471714074107194917491769674764242707140 box34500_13_gram24_run0_eq (box34500_13_gram24_run8_eq)

def box34500_13_gram24 : Tree 11 := .close 10 0x9471714074107194917491769674764242707140
private theorem box34500_13_gram24_checked : box34500_13_gram24.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram22_right = true :=
  Tree.checkToFrom_close_eq box34500_13_gram24_run (by decide +kernel)

def box34500_13_gram22 : Tree 11 := .split 2 0x71307340 4 7 (-125969007956764) box34500_13_gram23 box34500_13_gram24
private theorem box34500_13_gram22_checked : box34500_13_gram22.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram21_left = true :=
  Tree.checkToFrom_split_eq box34500_13_gram22_run box34500_13_gram22_left_eq box34500_13_gram22_right_eq box34500_13_gram23_checked box34500_13_gram24_checked

private def box34500_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram21_right.bind (run row34500Orientation.signs 3 0x713073407320))).map Grid.toRows)
private def box34500_13_gram25_run0 : Option (Grid 11) := box34500_13_gram25_run0Rows.map Grid.ofRows
private theorem box34500_13_gram25_run0_eq : (box34500_13_gram21_right.bind (run row34500Orientation.signs 3 0x713073407320)) = box34500_13_gram25_run0 := by decide +kernel

private theorem box34500_13_gram25_run : box34500_13_gram21_right.bind (run row34500Orientation.signs 3 0x713073407320) = box34500_13_gram25_run0 :=
  box34500_13_gram25_run0_eq

private def box34500_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram25_run0 0 0 4 7 (-125969007956764) false).map Grid.toRows)
private def box34500_13_gram25_left : Option (Grid 11) := box34500_13_gram25_leftRows.map Grid.ofRows
private theorem box34500_13_gram25_left_eq : splitChild? row34500Orientation.signs box34500_13_gram25_run0 0 0 4 7 (-125969007956764) false = box34500_13_gram25_left := by decide +kernel

private def box34500_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram25_run0 0 0 4 7 (-125969007956764) true).map Grid.toRows)
private def box34500_13_gram25_right : Option (Grid 11) := box34500_13_gram25_rightRows.map Grid.ofRows
private theorem box34500_13_gram25_right_eq : splitChild? row34500Orientation.signs box34500_13_gram25_run0 0 0 4 7 (-125969007956764) true = box34500_13_gram25_right := by decide +kernel

private def box34500_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram25_left.bind (run row34500Orientation.signs 8 0x604161a881a6a175a7818671a195a96096406092a0619640a16560926571a05176219640213050936092329096409074217360929041914076209087719460729832913292738271713021307620967492747593807360723270764073407140))).map Grid.toRows)
private def box34500_13_gram26_run0 : Option (Grid 11) := box34500_13_gram26_run0Rows.map Grid.ofRows
private theorem box34500_13_gram26_run0_eq : (box34500_13_gram25_left.bind (run row34500Orientation.signs 8 0x604161a881a6a175a7818671a195a96096406092a0619640a16560926571a05176219640213050936092329096409074217360929041914076209087719460729832913292738271713021307620967492747593807360723270764073407140)) = box34500_13_gram26_run0 := by decide +kernel

private def box34500_13_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram26_run0.bind (run row34500Orientation.signs 8 0x604161a881a6a175a7818671a195a96096406092a0619640a16560926571a051762196402130509360923290964090742173609290419140762090877194607298329132927382717130213076209674))).map Grid.toRows)
private def box34500_13_gram26_run8 : Option (Grid 11) := box34500_13_gram26_run8Rows.map Grid.ofRows
private theorem box34500_13_gram26_run8_eq : (box34500_13_gram26_run0.bind (run row34500Orientation.signs 8 0x604161a881a6a175a7818671a195a96096406092a0619640a16560926571a051762196402130509360923290964090742173609290419140762090877194607298329132927382717130213076209674)) = box34500_13_gram26_run8 := by decide +kernel

private def box34500_13_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram26_run8.bind (run row34500Orientation.signs 8 0x604161a881a6a175a7818671a195a96096406092a0619640a16560926571a0517621964021305093609232909640907421736092904191407620908771946072))).map Grid.toRows)
private def box34500_13_gram26_run16 : Option (Grid 11) := box34500_13_gram26_run16Rows.map Grid.ofRows
private theorem box34500_13_gram26_run16_eq : (box34500_13_gram26_run8.bind (run row34500Orientation.signs 8 0x604161a881a6a175a7818671a195a96096406092a0619640a16560926571a0517621964021305093609232909640907421736092904191407620908771946072)) = box34500_13_gram26_run16 := by decide +kernel

private def box34500_13_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram26_run16.bind (run row34500Orientation.signs 8 0x604161a881a6a175a7818671a195a96096406092a0619640a16560926571a05176219640213050936092329096409074))).map Grid.toRows)
private def box34500_13_gram26_run24 : Option (Grid 11) := box34500_13_gram26_run24Rows.map Grid.ofRows
private theorem box34500_13_gram26_run24_eq : (box34500_13_gram26_run16.bind (run row34500Orientation.signs 8 0x604161a881a6a175a7818671a195a96096406092a0619640a16560926571a05176219640213050936092329096409074)) = box34500_13_gram26_run24 := by decide +kernel

private def box34500_13_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram26_run24.bind (run row34500Orientation.signs 8 0x604161a881a6a175a7818671a195a96096406092a0619640a16560926571a051))).map Grid.toRows)
private def box34500_13_gram26_run32 : Option (Grid 11) := box34500_13_gram26_run32Rows.map Grid.ofRows
private theorem box34500_13_gram26_run32_eq : (box34500_13_gram26_run24.bind (run row34500Orientation.signs 8 0x604161a881a6a175a7818671a195a96096406092a0619640a16560926571a051)) = box34500_13_gram26_run32 := by decide +kernel

private def box34500_13_gram26_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram26_run32.bind (run row34500Orientation.signs 8 0x604161a881a6a175a7818671a195a960))).map Grid.toRows)
private def box34500_13_gram26_run40 : Option (Grid 11) := box34500_13_gram26_run40Rows.map Grid.ofRows
private theorem box34500_13_gram26_run40_eq : (box34500_13_gram26_run32.bind (run row34500Orientation.signs 8 0x604161a881a6a175a7818671a195a960)) = box34500_13_gram26_run40 := by decide +kernel

private theorem box34500_13_gram26_run : box34500_13_gram25_left.bind (run row34500Orientation.signs 48 0x604161a881a6a175a7818671a195a96096406092a0619640a16560926571a05176219640213050936092329096409074217360929041914076209087719460729832913292738271713021307620967492747593807360723270764073407140) = box34500_13_gram26_run40 :=
  run_from_eq row34500Orientation.signs 8 40 0x604161a881a6a175a7818671a195a96096406092a0619640a16560926571a05176219640213050936092329096409074217360929041914076209087719460729832913292738271713021307620967492747593807360723270764073407140 box34500_13_gram26_run0_eq (run_from_eq row34500Orientation.signs 8 32 0x604161a881a6a175a7818671a195a96096406092a0619640a16560926571a051762196402130509360923290964090742173609290419140762090877194607298329132927382717130213076209674 box34500_13_gram26_run8_eq (run_from_eq row34500Orientation.signs 8 24 0x604161a881a6a175a7818671a195a96096406092a0619640a16560926571a0517621964021305093609232909640907421736092904191407620908771946072 box34500_13_gram26_run16_eq (run_from_eq row34500Orientation.signs 8 16 0x604161a881a6a175a7818671a195a96096406092a0619640a16560926571a05176219640213050936092329096409074 box34500_13_gram26_run24_eq (run_from_eq row34500Orientation.signs 8 8 0x604161a881a6a175a7818671a195a96096406092a0619640a16560926571a051 box34500_13_gram26_run32_eq (box34500_13_gram26_run40_eq)))))

def box34500_13_gram26 : Tree 11 := .close 48 0x604161a881a6a175a7818671a195a96096406092a0619640a16560926571a05176219640213050936092329096409074217360929041914076209087719460729832913292738271713021307620967492747593807360723270764073407140
private theorem box34500_13_gram26_checked : box34500_13_gram26.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram25_left = true :=
  Tree.checkToFrom_close_eq box34500_13_gram26_run (by decide +kernel)

private def box34500_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram25_right.bind (run row34500Orientation.signs 8 0xa1657621213054105041329054935093927365719340907490317621719491749154768154718621759382712130759492744270327073407140))).map Grid.toRows)
private def box34500_13_gram27_run0 : Option (Grid 11) := box34500_13_gram27_run0Rows.map Grid.ofRows
private theorem box34500_13_gram27_run0_eq : (box34500_13_gram25_right.bind (run row34500Orientation.signs 8 0xa1657621213054105041329054935093927365719340907490317621719491749154768154718621759382712130759492744270327073407140)) = box34500_13_gram27_run0 := by decide +kernel

private def box34500_13_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram27_run0.bind (run row34500Orientation.signs 8 0xa16576212130541050413290549350939273657193409074903176217194917491547681547186217593))).map Grid.toRows)
private def box34500_13_gram27_run8 : Option (Grid 11) := box34500_13_gram27_run8Rows.map Grid.ofRows
private theorem box34500_13_gram27_run8_eq : (box34500_13_gram27_run0.bind (run row34500Orientation.signs 8 0xa16576212130541050413290549350939273657193409074903176217194917491547681547186217593)) = box34500_13_gram27_run8 := by decide +kernel

private def box34500_13_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram27_run8.bind (run row34500Orientation.signs 8 0xa165762121305410504132905493509392736571934090749031))).map Grid.toRows)
private def box34500_13_gram27_run16 : Option (Grid 11) := box34500_13_gram27_run16Rows.map Grid.ofRows
private theorem box34500_13_gram27_run16_eq : (box34500_13_gram27_run8.bind (run row34500Orientation.signs 8 0xa165762121305410504132905493509392736571934090749031)) = box34500_13_gram27_run16 := by decide +kernel

private def box34500_13_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram27_run16.bind (run row34500Orientation.signs 5 0xa1657621213054105041))).map Grid.toRows)
private def box34500_13_gram27_run24 : Option (Grid 11) := box34500_13_gram27_run24Rows.map Grid.ofRows
private theorem box34500_13_gram27_run24_eq : (box34500_13_gram27_run16.bind (run row34500Orientation.signs 5 0xa1657621213054105041)) = box34500_13_gram27_run24 := by decide +kernel

private theorem box34500_13_gram27_run : box34500_13_gram25_right.bind (run row34500Orientation.signs 29 0xa1657621213054105041329054935093927365719340907490317621719491749154768154718621759382712130759492744270327073407140) = box34500_13_gram27_run24 :=
  run_from_eq row34500Orientation.signs 8 21 0xa1657621213054105041329054935093927365719340907490317621719491749154768154718621759382712130759492744270327073407140 box34500_13_gram27_run0_eq (run_from_eq row34500Orientation.signs 8 13 0xa16576212130541050413290549350939273657193409074903176217194917491547681547186217593 box34500_13_gram27_run8_eq (run_from_eq row34500Orientation.signs 8 5 0xa165762121305410504132905493509392736571934090749031 box34500_13_gram27_run16_eq (box34500_13_gram27_run24_eq)))

private def box34500_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram27_run24 0 0 0 7 (187858038704699) false).map Grid.toRows)
private def box34500_13_gram27_left : Option (Grid 11) := box34500_13_gram27_leftRows.map Grid.ofRows
private theorem box34500_13_gram27_left_eq : splitChild? row34500Orientation.signs box34500_13_gram27_run24 0 0 0 7 (187858038704699) false = box34500_13_gram27_left := by decide +kernel

private def box34500_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram27_run24 0 0 0 7 (187858038704699) true).map Grid.toRows)
private def box34500_13_gram27_right : Option (Grid 11) := box34500_13_gram27_rightRows.map Grid.ofRows
private theorem box34500_13_gram27_right_eq : splitChild? row34500Orientation.signs box34500_13_gram27_run24 0 0 0 7 (187858038704699) true = box34500_13_gram27_right := by decide +kernel

private def box34500_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram27_left.bind (run row34500Orientation.signs 8 0x81a6a1757593a7818671754073407140))).map Grid.toRows)
private def box34500_13_gram28_run0 : Option (Grid 11) := box34500_13_gram28_run0Rows.map Grid.ofRows
private theorem box34500_13_gram28_run0_eq : (box34500_13_gram27_left.bind (run row34500Orientation.signs 8 0x81a6a1757593a7818671754073407140)) = box34500_13_gram28_run0 := by decide +kernel

private theorem box34500_13_gram28_run : box34500_13_gram27_left.bind (run row34500Orientation.signs 8 0x81a6a1757593a7818671754073407140) = box34500_13_gram28_run0 :=
  box34500_13_gram28_run0_eq

def box34500_13_gram28 : Tree 11 := .close 8 0x81a6a1757593a7818671754073407140
private theorem box34500_13_gram28_checked : box34500_13_gram28.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram27_left = true :=
  Tree.checkToFrom_close_eq box34500_13_gram28_run (by decide +kernel)

private def box34500_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram27_right.bind (run row34500Orientation.signs 8 0x86a58571756165a885a686a565a885a6867185716571762121307593327073407140))).map Grid.toRows)
private def box34500_13_gram29_run0 : Option (Grid 11) := box34500_13_gram29_run0Rows.map Grid.ofRows
private theorem box34500_13_gram29_run0_eq : (box34500_13_gram27_right.bind (run row34500Orientation.signs 8 0x86a58571756165a885a686a565a885a6867185716571762121307593327073407140)) = box34500_13_gram29_run0 := by decide +kernel

private def box34500_13_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram29_run0.bind (run row34500Orientation.signs 8 0x86a58571756165a885a686a565a885a68671))).map Grid.toRows)
private def box34500_13_gram29_run8 : Option (Grid 11) := box34500_13_gram29_run8Rows.map Grid.ofRows
private theorem box34500_13_gram29_run8_eq : (box34500_13_gram29_run0.bind (run row34500Orientation.signs 8 0x86a58571756165a885a686a565a885a68671)) = box34500_13_gram29_run8 := by decide +kernel

private def box34500_13_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram29_run8.bind (run row34500Orientation.signs 1 0x86a5))).map Grid.toRows)
private def box34500_13_gram29_run16 : Option (Grid 11) := box34500_13_gram29_run16Rows.map Grid.ofRows
private theorem box34500_13_gram29_run16_eq : (box34500_13_gram29_run8.bind (run row34500Orientation.signs 1 0x86a5)) = box34500_13_gram29_run16 := by decide +kernel

private theorem box34500_13_gram29_run : box34500_13_gram27_right.bind (run row34500Orientation.signs 17 0x86a58571756165a885a686a565a885a6867185716571762121307593327073407140) = box34500_13_gram29_run16 :=
  run_from_eq row34500Orientation.signs 8 9 0x86a58571756165a885a686a565a885a6867185716571762121307593327073407140 box34500_13_gram29_run0_eq (run_from_eq row34500Orientation.signs 8 1 0x86a58571756165a885a686a565a885a68671 box34500_13_gram29_run8_eq (box34500_13_gram29_run16_eq))

def box34500_13_gram29 : Tree 11 := .close 17 0x86a58571756165a885a686a565a885a6867185716571762121307593327073407140
private theorem box34500_13_gram29_checked : box34500_13_gram29.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram27_right = true :=
  Tree.checkToFrom_close_eq box34500_13_gram29_run (by decide +kernel)

def box34500_13_gram27 : Tree 11 := .split 29 0xa1657621213054105041329054935093927365719340907490317621719491749154768154718621759382712130759492744270327073407140 0 7 (187858038704699) box34500_13_gram28 box34500_13_gram29
private theorem box34500_13_gram27_checked : box34500_13_gram27.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram25_right = true :=
  Tree.checkToFrom_split_eq box34500_13_gram27_run box34500_13_gram27_left_eq box34500_13_gram27_right_eq box34500_13_gram28_checked box34500_13_gram29_checked

def box34500_13_gram25 : Tree 11 := .split 3 0x713073407320 4 7 (-125969007956764) box34500_13_gram26 box34500_13_gram27
private theorem box34500_13_gram25_checked : box34500_13_gram25.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram21_right = true :=
  Tree.checkToFrom_split_eq box34500_13_gram25_run box34500_13_gram25_left_eq box34500_13_gram25_right_eq box34500_13_gram26_checked box34500_13_gram27_checked

def box34500_13_gram21 : Tree 11 := .split 0 0x0 0 7 (175480232555112) box34500_13_gram22 box34500_13_gram25
private theorem box34500_13_gram21_checked : box34500_13_gram21.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram17_right = true :=
  Tree.checkToFrom_split_eq box34500_13_gram21_run box34500_13_gram21_left_eq box34500_13_gram21_right_eq box34500_13_gram22_checked box34500_13_gram25_checked

def box34500_13_gram17 : Tree 11 := .split 1 0x7320 4 7 (-150724620255938) box34500_13_gram18 box34500_13_gram21
private theorem box34500_13_gram17_checked : box34500_13_gram17.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram11_right = true :=
  Tree.checkToFrom_split_eq box34500_13_gram17_run box34500_13_gram17_left_eq box34500_13_gram17_right_eq box34500_13_gram18_checked box34500_13_gram21_checked

def box34500_13_gram11 : Tree 11 := .split 0 0x0 0 7 (150724620255937) box34500_13_gram12 box34500_13_gram17
private theorem box34500_13_gram11_checked : box34500_13_gram11.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram10_left = true :=
  Tree.checkToFrom_split_eq box34500_13_gram11_run box34500_13_gram11_left_eq box34500_13_gram11_right_eq box34500_13_gram12_checked box34500_13_gram17_checked

private theorem box34500_13_gram30_run : box34500_13_gram10_right.bind (run row34500Orientation.signs 0 0x0) = box34500_13_gram10_right :=
  run_from_zero row34500Orientation.signs 0 box34500_13_gram10_right

private def box34500_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram10_right 0 0 0 7 (150724620255937) false).map Grid.toRows)
private def box34500_13_gram30_left : Option (Grid 11) := box34500_13_gram30_leftRows.map Grid.ofRows
private theorem box34500_13_gram30_left_eq : splitChild? row34500Orientation.signs box34500_13_gram10_right 0 0 0 7 (150724620255937) false = box34500_13_gram30_left := by decide +kernel

private def box34500_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram10_right 0 0 0 7 (150724620255937) true).map Grid.toRows)
private def box34500_13_gram30_right : Option (Grid 11) := box34500_13_gram30_rightRows.map Grid.ofRows
private theorem box34500_13_gram30_right_eq : splitChild? row34500Orientation.signs box34500_13_gram10_right 0 0 0 7 (150724620255937) true = box34500_13_gram30_right := by decide +kernel

private def box34500_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram30_left.bind (run row34500Orientation.signs 3 0x734171407130))).map Grid.toRows)
private def box34500_13_gram31_run0 : Option (Grid 11) := box34500_13_gram31_run0Rows.map Grid.ofRows
private theorem box34500_13_gram31_run0_eq : (box34500_13_gram30_left.bind (run row34500Orientation.signs 3 0x734171407130)) = box34500_13_gram31_run0 := by decide +kernel

private theorem box34500_13_gram31_run : box34500_13_gram30_left.bind (run row34500Orientation.signs 3 0x734171407130) = box34500_13_gram31_run0 :=
  box34500_13_gram31_run0_eq

private def box34500_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram31_run0 0 0 4 7 (-51702171059240) false).map Grid.toRows)
private def box34500_13_gram31_left : Option (Grid 11) := box34500_13_gram31_leftRows.map Grid.ofRows
private theorem box34500_13_gram31_left_eq : splitChild? row34500Orientation.signs box34500_13_gram31_run0 0 0 4 7 (-51702171059240) false = box34500_13_gram31_left := by decide +kernel

private def box34500_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram31_run0 0 0 4 7 (-51702171059240) true).map Grid.toRows)
private def box34500_13_gram31_right : Option (Grid 11) := box34500_13_gram31_rightRows.map Grid.ofRows
private theorem box34500_13_gram31_right_eq : splitChild? row34500Orientation.signs box34500_13_gram31_run0 0 0 4 7 (-51702171059240) true = box34500_13_gram31_right := by decide +kernel

private theorem box34500_13_gram32_run : box34500_13_gram31_left.bind (run row34500Orientation.signs 0 0x0) = box34500_13_gram31_left :=
  run_from_zero row34500Orientation.signs 0 box34500_13_gram31_left

private def box34500_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram31_left 0 0 0 7 (125969007956762) false).map Grid.toRows)
private def box34500_13_gram32_left : Option (Grid 11) := box34500_13_gram32_leftRows.map Grid.ofRows
private theorem box34500_13_gram32_left_eq : splitChild? row34500Orientation.signs box34500_13_gram31_left 0 0 0 7 (125969007956762) false = box34500_13_gram32_left := by decide +kernel

private def box34500_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram31_left 0 0 0 7 (125969007956762) true).map Grid.toRows)
private def box34500_13_gram32_right : Option (Grid 11) := box34500_13_gram32_rightRows.map Grid.ofRows
private theorem box34500_13_gram32_right_eq : splitChild? row34500Orientation.signs box34500_13_gram31_left 0 0 0 7 (125969007956762) true = box34500_13_gram32_right := by decide +kernel

private def box34500_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram32_left.bind (run row34500Orientation.signs 8 0x93213290927032702160734092409140614060976094967490746074907276424270))).map Grid.toRows)
private def box34500_13_gram33_run0 : Option (Grid 11) := box34500_13_gram33_run0Rows.map Grid.ofRows
private theorem box34500_13_gram33_run0_eq : (box34500_13_gram32_left.bind (run row34500Orientation.signs 8 0x93213290927032702160734092409140614060976094967490746074907276424270)) = box34500_13_gram33_run0 := by decide +kernel

private def box34500_13_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram33_run0.bind (run row34500Orientation.signs 8 0x932132909270327021607340924091406140))).map Grid.toRows)
private def box34500_13_gram33_run8 : Option (Grid 11) := box34500_13_gram33_run8Rows.map Grid.ofRows
private theorem box34500_13_gram33_run8_eq : (box34500_13_gram33_run0.bind (run row34500Orientation.signs 8 0x932132909270327021607340924091406140)) = box34500_13_gram33_run8 := by decide +kernel

private def box34500_13_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram33_run8.bind (run row34500Orientation.signs 1 0x9321))).map Grid.toRows)
private def box34500_13_gram33_run16 : Option (Grid 11) := box34500_13_gram33_run16Rows.map Grid.ofRows
private theorem box34500_13_gram33_run16_eq : (box34500_13_gram33_run8.bind (run row34500Orientation.signs 1 0x9321)) = box34500_13_gram33_run16 := by decide +kernel

private theorem box34500_13_gram33_run : box34500_13_gram32_left.bind (run row34500Orientation.signs 17 0x93213290927032702160734092409140614060976094967490746074907276424270) = box34500_13_gram33_run16 :=
  run_from_eq row34500Orientation.signs 8 9 0x93213290927032702160734092409140614060976094967490746074907276424270 box34500_13_gram33_run0_eq (run_from_eq row34500Orientation.signs 8 1 0x932132909270327021607340924091406140 box34500_13_gram33_run8_eq (box34500_13_gram33_run16_eq))

def box34500_13_gram33 : Tree 11 := .close 17 0x93213290927032702160734092409140614060976094967490746074907276424270
private theorem box34500_13_gram33_checked : box34500_13_gram33.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram32_left = true :=
  Tree.checkToFrom_close_eq box34500_13_gram33_run (by decide +kernel)

private def box34500_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram32_right.bind (run row34500Orientation.signs 5 0x40979074907292744270))).map Grid.toRows)
private def box34500_13_gram34_run0 : Option (Grid 11) := box34500_13_gram34_run0Rows.map Grid.ofRows
private theorem box34500_13_gram34_run0_eq : (box34500_13_gram32_right.bind (run row34500Orientation.signs 5 0x40979074907292744270)) = box34500_13_gram34_run0 := by decide +kernel

private theorem box34500_13_gram34_run : box34500_13_gram32_right.bind (run row34500Orientation.signs 5 0x40979074907292744270) = box34500_13_gram34_run0 :=
  box34500_13_gram34_run0_eq

def box34500_13_gram34 : Tree 11 := .close 5 0x40979074907292744270
private theorem box34500_13_gram34_checked : box34500_13_gram34.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram32_right = true :=
  Tree.checkToFrom_close_eq box34500_13_gram34_run (by decide +kernel)

def box34500_13_gram32 : Tree 11 := .split 0 0x0 0 7 (125969007956762) box34500_13_gram33 box34500_13_gram34
private theorem box34500_13_gram32_checked : box34500_13_gram32.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram31_left = true :=
  Tree.checkToFrom_split_eq box34500_13_gram32_run box34500_13_gram32_left_eq box34500_13_gram32_right_eq box34500_13_gram33_checked box34500_13_gram34_checked

private def box34500_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram31_right.bind (run row34500Orientation.signs 8 0x827154919041218082709130804390728470927421748073427073407140))).map Grid.toRows)
private def box34500_13_gram35_run0 : Option (Grid 11) := box34500_13_gram35_run0Rows.map Grid.ofRows
private theorem box34500_13_gram35_run0_eq : (box34500_13_gram31_right.bind (run row34500Orientation.signs 8 0x827154919041218082709130804390728470927421748073427073407140)) = box34500_13_gram35_run0 := by decide +kernel

private def box34500_13_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram35_run0.bind (run row34500Orientation.signs 7 0x8271549190412180827091308043))).map Grid.toRows)
private def box34500_13_gram35_run8 : Option (Grid 11) := box34500_13_gram35_run8Rows.map Grid.ofRows
private theorem box34500_13_gram35_run8_eq : (box34500_13_gram35_run0.bind (run row34500Orientation.signs 7 0x8271549190412180827091308043)) = box34500_13_gram35_run8 := by decide +kernel

private theorem box34500_13_gram35_run : box34500_13_gram31_right.bind (run row34500Orientation.signs 15 0x827154919041218082709130804390728470927421748073427073407140) = box34500_13_gram35_run8 :=
  run_from_eq row34500Orientation.signs 8 7 0x827154919041218082709130804390728470927421748073427073407140 box34500_13_gram35_run0_eq (box34500_13_gram35_run8_eq)

private def box34500_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram35_run8 0 0 4 7 (-26946558760065) false).map Grid.toRows)
private def box34500_13_gram35_left : Option (Grid 11) := box34500_13_gram35_leftRows.map Grid.ofRows
private theorem box34500_13_gram35_left_eq : splitChild? row34500Orientation.signs box34500_13_gram35_run8 0 0 4 7 (-26946558760065) false = box34500_13_gram35_left := by decide +kernel

private def box34500_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram35_run8 0 0 4 7 (-26946558760065) true).map Grid.toRows)
private def box34500_13_gram35_right : Option (Grid 11) := box34500_13_gram35_rightRows.map Grid.ofRows
private theorem box34500_13_gram35_right_eq : splitChild? row34500Orientation.signs box34500_13_gram35_run8 0 0 4 7 (-26946558760065) true = box34500_13_gram35_right := by decide +kernel

private def box34500_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram35_left.bind (run row34500Orientation.signs 8 0x806286a182a18671a26176212180a186a16571946574617481438043549186718471827176217490217091407140719470949074))).map Grid.toRows)
private def box34500_13_gram36_run0 : Option (Grid 11) := box34500_13_gram36_run0Rows.map Grid.ofRows
private theorem box34500_13_gram36_run0_eq : (box34500_13_gram35_left.bind (run row34500Orientation.signs 8 0x806286a182a18671a26176212180a186a16571946574617481438043549186718471827176217490217091407140719470949074)) = box34500_13_gram36_run0 := by decide +kernel

private def box34500_13_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram36_run0.bind (run row34500Orientation.signs 8 0x806286a182a18671a26176212180a186a165719465746174814380435491867184718271))).map Grid.toRows)
private def box34500_13_gram36_run8 : Option (Grid 11) := box34500_13_gram36_run8Rows.map Grid.ofRows
private theorem box34500_13_gram36_run8_eq : (box34500_13_gram36_run0.bind (run row34500Orientation.signs 8 0x806286a182a18671a26176212180a186a165719465746174814380435491867184718271)) = box34500_13_gram36_run8 := by decide +kernel

private def box34500_13_gram36_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram36_run8.bind (run row34500Orientation.signs 8 0x806286a182a18671a26176212180a186a1657194))).map Grid.toRows)
private def box34500_13_gram36_run16 : Option (Grid 11) := box34500_13_gram36_run16Rows.map Grid.ofRows
private theorem box34500_13_gram36_run16_eq : (box34500_13_gram36_run8.bind (run row34500Orientation.signs 8 0x806286a182a18671a26176212180a186a1657194)) = box34500_13_gram36_run16 := by decide +kernel

private def box34500_13_gram36_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram36_run16.bind (run row34500Orientation.signs 2 0x806286a1))).map Grid.toRows)
private def box34500_13_gram36_run24 : Option (Grid 11) := box34500_13_gram36_run24Rows.map Grid.ofRows
private theorem box34500_13_gram36_run24_eq : (box34500_13_gram36_run16.bind (run row34500Orientation.signs 2 0x806286a1)) = box34500_13_gram36_run24 := by decide +kernel

private theorem box34500_13_gram36_run : box34500_13_gram35_left.bind (run row34500Orientation.signs 26 0x806286a182a18671a26176212180a186a16571946574617481438043549186718471827176217490217091407140719470949074) = box34500_13_gram36_run24 :=
  run_from_eq row34500Orientation.signs 8 18 0x806286a182a18671a26176212180a186a16571946574617481438043549186718471827176217490217091407140719470949074 box34500_13_gram36_run0_eq (run_from_eq row34500Orientation.signs 8 10 0x806286a182a18671a26176212180a186a165719465746174814380435491867184718271 box34500_13_gram36_run8_eq (run_from_eq row34500Orientation.signs 8 2 0x806286a182a18671a26176212180a186a1657194 box34500_13_gram36_run16_eq (box34500_13_gram36_run24_eq)))

def box34500_13_gram36 : Tree 11 := .close 26 0x806286a182a18671a26176212180a186a16571946574617481438043549186718471827176217490217091407140719470949074
private theorem box34500_13_gram36_checked : box34500_13_gram36.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram35_left = true :=
  Tree.checkToFrom_close_eq box34500_13_gram36_run (by decide +kernel)

private def box34500_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram35_right.bind (run row34500Orientation.signs 8 0xa195a963a953a382a1828271a26132615341a3216321218096406340914054103210a165967461746074659354935093a1829072a2818271a26132615041762160212180927093406340541061746074509390728271762121809674927480438471827121807140))).map Grid.toRows)
private def box34500_13_gram37_run0 : Option (Grid 11) := box34500_13_gram37_run0Rows.map Grid.ofRows
private theorem box34500_13_gram37_run0_eq : (box34500_13_gram35_right.bind (run row34500Orientation.signs 8 0xa195a963a953a382a1828271a26132615341a3216321218096406340914054103210a165967461746074659354935093a1829072a2818271a26132615041762160212180927093406340541061746074509390728271762121809674927480438471827121807140)) = box34500_13_gram37_run0 := by decide +kernel

private def box34500_13_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram37_run0.bind (run row34500Orientation.signs 8 0xa195a963a953a382a1828271a26132615341a3216321218096406340914054103210a165967461746074659354935093a1829072a2818271a261326150417621602121809270934063405410617460745093907282717621))).map Grid.toRows)
private def box34500_13_gram37_run8 : Option (Grid 11) := box34500_13_gram37_run8Rows.map Grid.ofRows
private theorem box34500_13_gram37_run8_eq : (box34500_13_gram37_run0.bind (run row34500Orientation.signs 8 0xa195a963a953a382a1828271a26132615341a3216321218096406340914054103210a165967461746074659354935093a1829072a2818271a261326150417621602121809270934063405410617460745093907282717621)) = box34500_13_gram37_run8 := by decide +kernel

private def box34500_13_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram37_run8.bind (run row34500Orientation.signs 8 0xa195a963a953a382a1828271a26132615341a3216321218096406340914054103210a165967461746074659354935093a1829072a2818271a2613261504176216021218092709340))).map Grid.toRows)
private def box34500_13_gram37_run16 : Option (Grid 11) := box34500_13_gram37_run16Rows.map Grid.ofRows
private theorem box34500_13_gram37_run16_eq : (box34500_13_gram37_run8.bind (run row34500Orientation.signs 8 0xa195a963a953a382a1828271a26132615341a3216321218096406340914054103210a165967461746074659354935093a1829072a2818271a2613261504176216021218092709340)) = box34500_13_gram37_run16 := by decide +kernel

private def box34500_13_gram37_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram37_run16.bind (run row34500Orientation.signs 8 0xa195a963a953a382a1828271a26132615341a3216321218096406340914054103210a165967461746074659354935093a1829072a2818271))).map Grid.toRows)
private def box34500_13_gram37_run24 : Option (Grid 11) := box34500_13_gram37_run24Rows.map Grid.ofRows
private theorem box34500_13_gram37_run24_eq : (box34500_13_gram37_run16.bind (run row34500Orientation.signs 8 0xa195a963a953a382a1828271a26132615341a3216321218096406340914054103210a165967461746074659354935093a1829072a2818271)) = box34500_13_gram37_run24 := by decide +kernel

private def box34500_13_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram37_run24.bind (run row34500Orientation.signs 8 0xa195a963a953a382a1828271a26132615341a3216321218096406340914054103210a16596746174))).map Grid.toRows)
private def box34500_13_gram37_run32 : Option (Grid 11) := box34500_13_gram37_run32Rows.map Grid.ofRows
private theorem box34500_13_gram37_run32_eq : (box34500_13_gram37_run24.bind (run row34500Orientation.signs 8 0xa195a963a953a382a1828271a26132615341a3216321218096406340914054103210a16596746174)) = box34500_13_gram37_run32 := by decide +kernel

private def box34500_13_gram37_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram37_run32.bind (run row34500Orientation.signs 8 0xa195a963a953a382a1828271a26132615341a32163212180))).map Grid.toRows)
private def box34500_13_gram37_run40 : Option (Grid 11) := box34500_13_gram37_run40Rows.map Grid.ofRows
private theorem box34500_13_gram37_run40_eq : (box34500_13_gram37_run32.bind (run row34500Orientation.signs 8 0xa195a963a953a382a1828271a26132615341a32163212180)) = box34500_13_gram37_run40 := by decide +kernel

private def box34500_13_gram37_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram37_run40.bind (run row34500Orientation.signs 4 0xa195a963a953a382))).map Grid.toRows)
private def box34500_13_gram37_run48 : Option (Grid 11) := box34500_13_gram37_run48Rows.map Grid.ofRows
private theorem box34500_13_gram37_run48_eq : (box34500_13_gram37_run40.bind (run row34500Orientation.signs 4 0xa195a963a953a382)) = box34500_13_gram37_run48 := by decide +kernel

private theorem box34500_13_gram37_run : box34500_13_gram35_right.bind (run row34500Orientation.signs 52 0xa195a963a953a382a1828271a26132615341a3216321218096406340914054103210a165967461746074659354935093a1829072a2818271a26132615041762160212180927093406340541061746074509390728271762121809674927480438471827121807140) = box34500_13_gram37_run48 :=
  run_from_eq row34500Orientation.signs 8 44 0xa195a963a953a382a1828271a26132615341a3216321218096406340914054103210a165967461746074659354935093a1829072a2818271a26132615041762160212180927093406340541061746074509390728271762121809674927480438471827121807140 box34500_13_gram37_run0_eq (run_from_eq row34500Orientation.signs 8 36 0xa195a963a953a382a1828271a26132615341a3216321218096406340914054103210a165967461746074659354935093a1829072a2818271a261326150417621602121809270934063405410617460745093907282717621 box34500_13_gram37_run8_eq (run_from_eq row34500Orientation.signs 8 28 0xa195a963a953a382a1828271a26132615341a3216321218096406340914054103210a165967461746074659354935093a1829072a2818271a2613261504176216021218092709340 box34500_13_gram37_run16_eq (run_from_eq row34500Orientation.signs 8 20 0xa195a963a953a382a1828271a26132615341a3216321218096406340914054103210a165967461746074659354935093a1829072a2818271 box34500_13_gram37_run24_eq (run_from_eq row34500Orientation.signs 8 12 0xa195a963a953a382a1828271a26132615341a3216321218096406340914054103210a16596746174 box34500_13_gram37_run32_eq (run_from_eq row34500Orientation.signs 8 4 0xa195a963a953a382a1828271a26132615341a32163212180 box34500_13_gram37_run40_eq (box34500_13_gram37_run48_eq))))))

def box34500_13_gram37 : Tree 11 := .close 52 0xa195a963a953a382a1828271a26132615341a3216321218096406340914054103210a165967461746074659354935093a1829072a2818271a26132615041762160212180927093406340541061746074509390728271762121809674927480438471827121807140
private theorem box34500_13_gram37_checked : box34500_13_gram37.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram35_right = true :=
  Tree.checkToFrom_close_eq box34500_13_gram37_run (by decide +kernel)

def box34500_13_gram35 : Tree 11 := .split 15 0x827154919041218082709130804390728470927421748073427073407140 4 7 (-26946558760065) box34500_13_gram36 box34500_13_gram37
private theorem box34500_13_gram35_checked : box34500_13_gram35.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram31_right = true :=
  Tree.checkToFrom_split_eq box34500_13_gram35_run box34500_13_gram35_left_eq box34500_13_gram35_right_eq box34500_13_gram36_checked box34500_13_gram37_checked

def box34500_13_gram31 : Tree 11 := .split 3 0x734171407130 4 7 (-51702171059240) box34500_13_gram32 box34500_13_gram35
private theorem box34500_13_gram31_checked : box34500_13_gram31.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram30_left = true :=
  Tree.checkToFrom_split_eq box34500_13_gram31_run box34500_13_gram31_left_eq box34500_13_gram31_right_eq box34500_13_gram32_checked box34500_13_gram35_checked

private def box34500_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram30_right.bind (run row34500Orientation.signs 1 0x7320))).map Grid.toRows)
private def box34500_13_gram38_run0 : Option (Grid 11) := box34500_13_gram38_run0Rows.map Grid.ofRows
private theorem box34500_13_gram38_run0_eq : (box34500_13_gram30_right.bind (run row34500Orientation.signs 1 0x7320)) = box34500_13_gram38_run0 := by decide +kernel

private theorem box34500_13_gram38_run : box34500_13_gram30_right.bind (run row34500Orientation.signs 1 0x7320) = box34500_13_gram38_run0 :=
  box34500_13_gram38_run0_eq

private def box34500_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram38_run0 0 0 4 7 (-51702171059240) false).map Grid.toRows)
private def box34500_13_gram38_left : Option (Grid 11) := box34500_13_gram38_leftRows.map Grid.ofRows
private theorem box34500_13_gram38_left_eq : splitChild? row34500Orientation.signs box34500_13_gram38_run0 0 0 4 7 (-51702171059240) false = box34500_13_gram38_left := by decide +kernel

private def box34500_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram38_run0 0 0 4 7 (-51702171059240) true).map Grid.toRows)
private def box34500_13_gram38_right : Option (Grid 11) := box34500_13_gram38_rightRows.map Grid.ofRows
private theorem box34500_13_gram38_right_eq : splitChild? row34500Orientation.signs box34500_13_gram38_run0 0 0 4 7 (-51702171059240) true = box34500_13_gram38_right := by decide +kernel

private theorem box34500_13_gram39_run : box34500_13_gram38_left.bind (run row34500Orientation.signs 0 0x0) = box34500_13_gram38_left :=
  run_from_zero row34500Orientation.signs 0 box34500_13_gram38_left

private def box34500_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram38_left 0 0 0 7 (175480232555112) false).map Grid.toRows)
private def box34500_13_gram39_left : Option (Grid 11) := box34500_13_gram39_leftRows.map Grid.ofRows
private theorem box34500_13_gram39_left_eq : splitChild? row34500Orientation.signs box34500_13_gram38_left 0 0 0 7 (175480232555112) false = box34500_13_gram39_left := by decide +kernel

private def box34500_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram38_left 0 0 0 7 (175480232555112) true).map Grid.toRows)
private def box34500_13_gram39_right : Option (Grid 11) := box34500_13_gram39_rightRows.map Grid.ofRows
private theorem box34500_13_gram39_right_eq : splitChild? row34500Orientation.signs box34500_13_gram38_left 0 0 0 7 (175480232555112) true = box34500_13_gram39_right := by decide +kernel

private def box34500_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram39_left.bind (run row34500Orientation.signs 4 0x2130327073407130))).map Grid.toRows)
private def box34500_13_gram40_run0 : Option (Grid 11) := box34500_13_gram40_run0Rows.map Grid.ofRows
private theorem box34500_13_gram40_run0_eq : (box34500_13_gram39_left.bind (run row34500Orientation.signs 4 0x2130327073407130)) = box34500_13_gram40_run0 := by decide +kernel

private theorem box34500_13_gram40_run : box34500_13_gram39_left.bind (run row34500Orientation.signs 4 0x2130327073407130) = box34500_13_gram40_run0 :=
  box34500_13_gram40_run0_eq

private def box34500_13_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram40_run0 0 0 4 7 (-76457783358415) false).map Grid.toRows)
private def box34500_13_gram40_left : Option (Grid 11) := box34500_13_gram40_leftRows.map Grid.ofRows
private theorem box34500_13_gram40_left_eq : splitChild? row34500Orientation.signs box34500_13_gram40_run0 0 0 4 7 (-76457783358415) false = box34500_13_gram40_left := by decide +kernel

private def box34500_13_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram40_run0 0 0 4 7 (-76457783358415) true).map Grid.toRows)
private def box34500_13_gram40_right : Option (Grid 11) := box34500_13_gram40_rightRows.map Grid.ofRows
private theorem box34500_13_gram40_right_eq : splitChild? row34500Orientation.signs box34500_13_gram40_run0 0 0 4 7 (-76457783358415) true = box34500_13_gram40_right := by decide +kernel

private def box34500_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram40_left.bind (run row34500Orientation.signs 5 0x40979074907292744270))).map Grid.toRows)
private def box34500_13_gram41_run0 : Option (Grid 11) := box34500_13_gram41_run0Rows.map Grid.ofRows
private theorem box34500_13_gram41_run0_eq : (box34500_13_gram40_left.bind (run row34500Orientation.signs 5 0x40979074907292744270)) = box34500_13_gram41_run0 := by decide +kernel

private theorem box34500_13_gram41_run : box34500_13_gram40_left.bind (run row34500Orientation.signs 5 0x40979074907292744270) = box34500_13_gram41_run0 :=
  box34500_13_gram41_run0_eq

def box34500_13_gram41 : Tree 11 := .close 5 0x40979074907292744270
private theorem box34500_13_gram41_checked : box34500_13_gram41.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram40_left = true :=
  Tree.checkToFrom_close_eq box34500_13_gram41_run (by decide +kernel)

private def box34500_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram40_right.bind (run row34500Orientation.signs 8 0x965165a885a686a596746174854365915491867165718471754176217490218091407194967461749074907282719041762121809176967492746174804376428471827142707140))).map Grid.toRows)
private def box34500_13_gram42_run0 : Option (Grid 11) := box34500_13_gram42_run0Rows.map Grid.ofRows
private theorem box34500_13_gram42_run0_eq : (box34500_13_gram40_right.bind (run row34500Orientation.signs 8 0x965165a885a686a596746174854365915491867165718471754176217490218091407194967461749074907282719041762121809176967492746174804376428471827142707140)) = box34500_13_gram42_run0 := by decide +kernel

private def box34500_13_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram42_run0.bind (run row34500Orientation.signs 8 0x965165a885a686a5967461748543659154918671657184717541762174902180914071949674617490749072827190417621218091769674))).map Grid.toRows)
private def box34500_13_gram42_run8 : Option (Grid 11) := box34500_13_gram42_run8Rows.map Grid.ofRows
private theorem box34500_13_gram42_run8_eq : (box34500_13_gram42_run0.bind (run row34500Orientation.signs 8 0x965165a885a686a5967461748543659154918671657184717541762174902180914071949674617490749072827190417621218091769674)) = box34500_13_gram42_run8 := by decide +kernel

private def box34500_13_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram42_run8.bind (run row34500Orientation.signs 8 0x965165a885a686a59674617485436591549186716571847175417621749021809140719496746174))).map Grid.toRows)
private def box34500_13_gram42_run16 : Option (Grid 11) := box34500_13_gram42_run16Rows.map Grid.ofRows
private theorem box34500_13_gram42_run16_eq : (box34500_13_gram42_run8.bind (run row34500Orientation.signs 8 0x965165a885a686a59674617485436591549186716571847175417621749021809140719496746174)) = box34500_13_gram42_run16 := by decide +kernel

private def box34500_13_gram42_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram42_run16.bind (run row34500Orientation.signs 8 0x965165a885a686a596746174854365915491867165718471))).map Grid.toRows)
private def box34500_13_gram42_run24 : Option (Grid 11) := box34500_13_gram42_run24Rows.map Grid.ofRows
private theorem box34500_13_gram42_run24_eq : (box34500_13_gram42_run16.bind (run row34500Orientation.signs 8 0x965165a885a686a596746174854365915491867165718471)) = box34500_13_gram42_run24 := by decide +kernel

private def box34500_13_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram42_run24.bind (run row34500Orientation.signs 4 0x965165a885a686a5))).map Grid.toRows)
private def box34500_13_gram42_run32 : Option (Grid 11) := box34500_13_gram42_run32Rows.map Grid.ofRows
private theorem box34500_13_gram42_run32_eq : (box34500_13_gram42_run24.bind (run row34500Orientation.signs 4 0x965165a885a686a5)) = box34500_13_gram42_run32 := by decide +kernel

private theorem box34500_13_gram42_run : box34500_13_gram40_right.bind (run row34500Orientation.signs 36 0x965165a885a686a596746174854365915491867165718471754176217490218091407194967461749074907282719041762121809176967492746174804376428471827142707140) = box34500_13_gram42_run32 :=
  run_from_eq row34500Orientation.signs 8 28 0x965165a885a686a596746174854365915491867165718471754176217490218091407194967461749074907282719041762121809176967492746174804376428471827142707140 box34500_13_gram42_run0_eq (run_from_eq row34500Orientation.signs 8 20 0x965165a885a686a5967461748543659154918671657184717541762174902180914071949674617490749072827190417621218091769674 box34500_13_gram42_run8_eq (run_from_eq row34500Orientation.signs 8 12 0x965165a885a686a59674617485436591549186716571847175417621749021809140719496746174 box34500_13_gram42_run16_eq (run_from_eq row34500Orientation.signs 8 4 0x965165a885a686a596746174854365915491867165718471 box34500_13_gram42_run24_eq (box34500_13_gram42_run32_eq))))

def box34500_13_gram42 : Tree 11 := .close 36 0x965165a885a686a596746174854365915491867165718471754176217490218091407194967461749074907282719041762121809176967492746174804376428471827142707140
private theorem box34500_13_gram42_checked : box34500_13_gram42.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram40_right = true :=
  Tree.checkToFrom_close_eq box34500_13_gram42_run (by decide +kernel)

def box34500_13_gram40 : Tree 11 := .split 4 0x2130327073407130 4 7 (-76457783358415) box34500_13_gram41 box34500_13_gram42
private theorem box34500_13_gram40_checked : box34500_13_gram40.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram39_left = true :=
  Tree.checkToFrom_split_eq box34500_13_gram40_run box34500_13_gram40_left_eq box34500_13_gram40_right_eq box34500_13_gram41_checked box34500_13_gram42_checked

private def box34500_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram39_right.bind (run row34500Orientation.signs 7 0x2130764242703270734071307320))).map Grid.toRows)
private def box34500_13_gram43_run0 : Option (Grid 11) := box34500_13_gram43_run0Rows.map Grid.ofRows
private theorem box34500_13_gram43_run0_eq : (box34500_13_gram39_right.bind (run row34500Orientation.signs 7 0x2130764242703270734071307320)) = box34500_13_gram43_run0 := by decide +kernel

private theorem box34500_13_gram43_run : box34500_13_gram39_right.bind (run row34500Orientation.signs 7 0x2130764242703270734071307320) = box34500_13_gram43_run0 :=
  box34500_13_gram43_run0_eq

private def box34500_13_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram43_run0 0 0 4 7 (-76457783358415) false).map Grid.toRows)
private def box34500_13_gram43_left : Option (Grid 11) := box34500_13_gram43_leftRows.map Grid.ofRows
private theorem box34500_13_gram43_left_eq : splitChild? row34500Orientation.signs box34500_13_gram43_run0 0 0 4 7 (-76457783358415) false = box34500_13_gram43_left := by decide +kernel

private def box34500_13_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram43_run0 0 0 4 7 (-76457783358415) true).map Grid.toRows)
private def box34500_13_gram43_right : Option (Grid 11) := box34500_13_gram43_rightRows.map Grid.ofRows
private theorem box34500_13_gram43_right_eq : splitChild? row34500Orientation.signs box34500_13_gram43_run0 0 0 4 7 (-76457783358415) true = box34500_13_gram43_right := by decide +kernel

private def box34500_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram43_left.bind (run row34500Orientation.signs 8 0x5493509353415041541075945493509353415041541052105493509350419340907454919041719491749176967476217140))).map Grid.toRows)
private def box34500_13_gram44_run0 : Option (Grid 11) := box34500_13_gram44_run0Rows.map Grid.ofRows
private theorem box34500_13_gram44_run0_eq : (box34500_13_gram43_left.bind (run row34500Orientation.signs 8 0x5493509353415041541075945493509353415041541052105493509350419340907454919041719491749176967476217140)) = box34500_13_gram44_run0 := by decide +kernel

private def box34500_13_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram44_run0.bind (run row34500Orientation.signs 8 0x54935093534150415410759454935093534150415410521054935093504193409074))).map Grid.toRows)
private def box34500_13_gram44_run8 : Option (Grid 11) := box34500_13_gram44_run8Rows.map Grid.ofRows
private theorem box34500_13_gram44_run8_eq : (box34500_13_gram44_run0.bind (run row34500Orientation.signs 8 0x54935093534150415410759454935093534150415410521054935093504193409074)) = box34500_13_gram44_run8 := by decide +kernel

private def box34500_13_gram44_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram44_run8.bind (run row34500Orientation.signs 8 0x549350935341504154107594549350935341))).map Grid.toRows)
private def box34500_13_gram44_run16 : Option (Grid 11) := box34500_13_gram44_run16Rows.map Grid.ofRows
private theorem box34500_13_gram44_run16_eq : (box34500_13_gram44_run8.bind (run row34500Orientation.signs 8 0x549350935341504154107594549350935341)) = box34500_13_gram44_run16 := by decide +kernel

private def box34500_13_gram44_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram44_run16.bind (run row34500Orientation.signs 1 0x5493))).map Grid.toRows)
private def box34500_13_gram44_run24 : Option (Grid 11) := box34500_13_gram44_run24Rows.map Grid.ofRows
private theorem box34500_13_gram44_run24_eq : (box34500_13_gram44_run16.bind (run row34500Orientation.signs 1 0x5493)) = box34500_13_gram44_run24 := by decide +kernel

private theorem box34500_13_gram44_run : box34500_13_gram43_left.bind (run row34500Orientation.signs 25 0x5493509353415041541075945493509353415041541052105493509350419340907454919041719491749176967476217140) = box34500_13_gram44_run24 :=
  run_from_eq row34500Orientation.signs 8 17 0x5493509353415041541075945493509353415041541052105493509350419340907454919041719491749176967476217140 box34500_13_gram44_run0_eq (run_from_eq row34500Orientation.signs 8 9 0x54935093534150415410759454935093534150415410521054935093504193409074 box34500_13_gram44_run8_eq (run_from_eq row34500Orientation.signs 8 1 0x549350935341504154107594549350935341 box34500_13_gram44_run16_eq (box34500_13_gram44_run24_eq)))

private def box34500_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram44_run24 0 0 0 7 (187858038704699) false).map Grid.toRows)
private def box34500_13_gram44_left : Option (Grid 11) := box34500_13_gram44_leftRows.map Grid.ofRows
private theorem box34500_13_gram44_left_eq : splitChild? row34500Orientation.signs box34500_13_gram44_run24 0 0 0 7 (187858038704699) false = box34500_13_gram44_left := by decide +kernel

private def box34500_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram44_run24 0 0 0 7 (187858038704699) true).map Grid.toRows)
private def box34500_13_gram44_right : Option (Grid 11) := box34500_13_gram44_rightRows.map Grid.ofRows
private theorem box34500_13_gram44_right_eq : splitChild? row34500Orientation.signs box34500_13_gram44_run24 0 0 0 7 (187858038704699) true = box34500_13_gram44_right := by decide +kernel

private def box34500_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram44_left.bind (run row34500Orientation.signs 8 0x61a881a686a5a175a781857185a6a165867165717621214075934270754073407140))).map Grid.toRows)
private def box34500_13_gram45_run0 : Option (Grid 11) := box34500_13_gram45_run0Rows.map Grid.ofRows
private theorem box34500_13_gram45_run0_eq : (box34500_13_gram44_left.bind (run row34500Orientation.signs 8 0x61a881a686a5a175a781857185a6a165867165717621214075934270754073407140)) = box34500_13_gram45_run0 := by decide +kernel

private def box34500_13_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram45_run0.bind (run row34500Orientation.signs 8 0x61a881a686a5a175a781857185a6a1658671))).map Grid.toRows)
private def box34500_13_gram45_run8 : Option (Grid 11) := box34500_13_gram45_run8Rows.map Grid.ofRows
private theorem box34500_13_gram45_run8_eq : (box34500_13_gram45_run0.bind (run row34500Orientation.signs 8 0x61a881a686a5a175a781857185a6a1658671)) = box34500_13_gram45_run8 := by decide +kernel

private def box34500_13_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram45_run8.bind (run row34500Orientation.signs 1 0x61a8))).map Grid.toRows)
private def box34500_13_gram45_run16 : Option (Grid 11) := box34500_13_gram45_run16Rows.map Grid.ofRows
private theorem box34500_13_gram45_run16_eq : (box34500_13_gram45_run8.bind (run row34500Orientation.signs 1 0x61a8)) = box34500_13_gram45_run16 := by decide +kernel

private theorem box34500_13_gram45_run : box34500_13_gram44_left.bind (run row34500Orientation.signs 17 0x61a881a686a5a175a781857185a6a165867165717621214075934270754073407140) = box34500_13_gram45_run16 :=
  run_from_eq row34500Orientation.signs 8 9 0x61a881a686a5a175a781857185a6a165867165717621214075934270754073407140 box34500_13_gram45_run0_eq (run_from_eq row34500Orientation.signs 8 1 0x61a881a686a5a175a781857185a6a1658671 box34500_13_gram45_run8_eq (box34500_13_gram45_run16_eq))

def box34500_13_gram45 : Tree 11 := .close 17 0x61a881a686a5a175a781857185a6a165867165717621214075934270754073407140
private theorem box34500_13_gram45_checked : box34500_13_gram45.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram44_left = true :=
  Tree.checkToFrom_close_eq box34500_13_gram45_run (by decide +kernel)

private def box34500_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram44_right.bind (run row34500Orientation.signs 8 0x65a8a1658532529352738671657182717621213092747593534142703270734071405410))).map Grid.toRows)
private def box34500_13_gram46_run0 : Option (Grid 11) := box34500_13_gram46_run0Rows.map Grid.ofRows
private theorem box34500_13_gram46_run0_eq : (box34500_13_gram44_right.bind (run row34500Orientation.signs 8 0x65a8a1658532529352738671657182717621213092747593534142703270734071405410)) = box34500_13_gram46_run0 := by decide +kernel

private def box34500_13_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram46_run0.bind (run row34500Orientation.signs 8 0x65a8a16585325293527386716571827176212130))).map Grid.toRows)
private def box34500_13_gram46_run8 : Option (Grid 11) := box34500_13_gram46_run8Rows.map Grid.ofRows
private theorem box34500_13_gram46_run8_eq : (box34500_13_gram46_run0.bind (run row34500Orientation.signs 8 0x65a8a16585325293527386716571827176212130)) = box34500_13_gram46_run8 := by decide +kernel

private def box34500_13_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram46_run8.bind (run row34500Orientation.signs 2 0x65a8a165))).map Grid.toRows)
private def box34500_13_gram46_run16 : Option (Grid 11) := box34500_13_gram46_run16Rows.map Grid.ofRows
private theorem box34500_13_gram46_run16_eq : (box34500_13_gram46_run8.bind (run row34500Orientation.signs 2 0x65a8a165)) = box34500_13_gram46_run16 := by decide +kernel

private theorem box34500_13_gram46_run : box34500_13_gram44_right.bind (run row34500Orientation.signs 18 0x65a8a1658532529352738671657182717621213092747593534142703270734071405410) = box34500_13_gram46_run16 :=
  run_from_eq row34500Orientation.signs 8 10 0x65a8a1658532529352738671657182717621213092747593534142703270734071405410 box34500_13_gram46_run0_eq (run_from_eq row34500Orientation.signs 8 2 0x65a8a16585325293527386716571827176212130 box34500_13_gram46_run8_eq (box34500_13_gram46_run16_eq))

private def box34500_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram46_run16 0 0 4 7 (-88835589508002) false).map Grid.toRows)
private def box34500_13_gram46_left : Option (Grid 11) := box34500_13_gram46_leftRows.map Grid.ofRows
private theorem box34500_13_gram46_left_eq : splitChild? row34500Orientation.signs box34500_13_gram46_run16 0 0 4 7 (-88835589508002) false = box34500_13_gram46_left := by decide +kernel

private def box34500_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram46_run16 0 0 4 7 (-88835589508002) true).map Grid.toRows)
private def box34500_13_gram46_right : Option (Grid 11) := box34500_13_gram46_rightRows.map Grid.ofRows
private theorem box34500_13_gram46_right_eq : splitChild? row34500Orientation.signs box34500_13_gram46_run16 0 0 4 7 (-88835589508002) true = box34500_13_gram46_right := by decide +kernel

private def box34500_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram46_left.bind (run row34500Orientation.signs 8 0x5031538785a686a5657475938573867154715341762154909340213065a885a6719465749074759385738671327073407140))).map Grid.toRows)
private def box34500_13_gram47_run0 : Option (Grid 11) := box34500_13_gram47_run0Rows.map Grid.ofRows
private theorem box34500_13_gram47_run0_eq : (box34500_13_gram46_left.bind (run row34500Orientation.signs 8 0x5031538785a686a5657475938573867154715341762154909340213065a885a6719465749074759385738671327073407140)) = box34500_13_gram47_run0 := by decide +kernel

private def box34500_13_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram47_run0.bind (run row34500Orientation.signs 8 0x5031538785a686a5657475938573867154715341762154909340213065a885a67194))).map Grid.toRows)
private def box34500_13_gram47_run8 : Option (Grid 11) := box34500_13_gram47_run8Rows.map Grid.ofRows
private theorem box34500_13_gram47_run8_eq : (box34500_13_gram47_run0.bind (run row34500Orientation.signs 8 0x5031538785a686a5657475938573867154715341762154909340213065a885a67194)) = box34500_13_gram47_run8 := by decide +kernel

private def box34500_13_gram47_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram47_run8.bind (run row34500Orientation.signs 8 0x5031538785a686a565747593857386715471))).map Grid.toRows)
private def box34500_13_gram47_run16 : Option (Grid 11) := box34500_13_gram47_run16Rows.map Grid.ofRows
private theorem box34500_13_gram47_run16_eq : (box34500_13_gram47_run8.bind (run row34500Orientation.signs 8 0x5031538785a686a565747593857386715471)) = box34500_13_gram47_run16 := by decide +kernel

private def box34500_13_gram47_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram47_run16.bind (run row34500Orientation.signs 1 0x5031))).map Grid.toRows)
private def box34500_13_gram47_run24 : Option (Grid 11) := box34500_13_gram47_run24Rows.map Grid.ofRows
private theorem box34500_13_gram47_run24_eq : (box34500_13_gram47_run16.bind (run row34500Orientation.signs 1 0x5031)) = box34500_13_gram47_run24 := by decide +kernel

private theorem box34500_13_gram47_run : box34500_13_gram46_left.bind (run row34500Orientation.signs 25 0x5031538785a686a5657475938573867154715341762154909340213065a885a6719465749074759385738671327073407140) = box34500_13_gram47_run24 :=
  run_from_eq row34500Orientation.signs 8 17 0x5031538785a686a5657475938573867154715341762154909340213065a885a6719465749074759385738671327073407140 box34500_13_gram47_run0_eq (run_from_eq row34500Orientation.signs 8 9 0x5031538785a686a5657475938573867154715341762154909340213065a885a67194 box34500_13_gram47_run8_eq (run_from_eq row34500Orientation.signs 8 1 0x5031538785a686a565747593857386715471 box34500_13_gram47_run16_eq (box34500_13_gram47_run24_eq)))

def box34500_13_gram47 : Tree 11 := .close 25 0x5031538785a686a5657475938573867154715341762154909340213065a885a6719465749074759385738671327073407140
private theorem box34500_13_gram47_checked : box34500_13_gram47.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram46_left = true :=
  Tree.checkToFrom_close_eq box34500_13_gram47_run (by decide +kernel)

private def box34500_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram46_right.bind (run row34500Orientation.signs 8 0x7186817686a56574853281325491867182715261534176219140214065a885a652a686a5657461749074759385438143a281867184715471827176214270327073407140))).map Grid.toRows)
private def box34500_13_gram48_run0 : Option (Grid 11) := box34500_13_gram48_run0Rows.map Grid.ofRows
private theorem box34500_13_gram48_run0_eq : (box34500_13_gram46_right.bind (run row34500Orientation.signs 8 0x7186817686a56574853281325491867182715261534176219140214065a885a652a686a5657461749074759385438143a281867184715471827176214270327073407140)) = box34500_13_gram48_run0 := by decide +kernel

private def box34500_13_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram48_run0.bind (run row34500Orientation.signs 8 0x7186817686a56574853281325491867182715261534176219140214065a885a652a686a5657461749074759385438143a2818671))).map Grid.toRows)
private def box34500_13_gram48_run8 : Option (Grid 11) := box34500_13_gram48_run8Rows.map Grid.ofRows
private theorem box34500_13_gram48_run8_eq : (box34500_13_gram48_run0.bind (run row34500Orientation.signs 8 0x7186817686a56574853281325491867182715261534176219140214065a885a652a686a5657461749074759385438143a2818671)) = box34500_13_gram48_run8 := by decide +kernel

private def box34500_13_gram48_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram48_run8.bind (run row34500Orientation.signs 8 0x7186817686a56574853281325491867182715261534176219140214065a885a652a686a5))).map Grid.toRows)
private def box34500_13_gram48_run16 : Option (Grid 11) := box34500_13_gram48_run16Rows.map Grid.ofRows
private theorem box34500_13_gram48_run16_eq : (box34500_13_gram48_run8.bind (run row34500Orientation.signs 8 0x7186817686a56574853281325491867182715261534176219140214065a885a652a686a5)) = box34500_13_gram48_run16 := by decide +kernel

private def box34500_13_gram48_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram48_run16.bind (run row34500Orientation.signs 8 0x7186817686a56574853281325491867182715261))).map Grid.toRows)
private def box34500_13_gram48_run24 : Option (Grid 11) := box34500_13_gram48_run24Rows.map Grid.ofRows
private theorem box34500_13_gram48_run24_eq : (box34500_13_gram48_run16.bind (run row34500Orientation.signs 8 0x7186817686a56574853281325491867182715261)) = box34500_13_gram48_run24 := by decide +kernel

private def box34500_13_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram48_run24.bind (run row34500Orientation.signs 2 0x71868176))).map Grid.toRows)
private def box34500_13_gram48_run32 : Option (Grid 11) := box34500_13_gram48_run32Rows.map Grid.ofRows
private theorem box34500_13_gram48_run32_eq : (box34500_13_gram48_run24.bind (run row34500Orientation.signs 2 0x71868176)) = box34500_13_gram48_run32 := by decide +kernel

private theorem box34500_13_gram48_run : box34500_13_gram46_right.bind (run row34500Orientation.signs 34 0x7186817686a56574853281325491867182715261534176219140214065a885a652a686a5657461749074759385438143a281867184715471827176214270327073407140) = box34500_13_gram48_run32 :=
  run_from_eq row34500Orientation.signs 8 26 0x7186817686a56574853281325491867182715261534176219140214065a885a652a686a5657461749074759385438143a281867184715471827176214270327073407140 box34500_13_gram48_run0_eq (run_from_eq row34500Orientation.signs 8 18 0x7186817686a56574853281325491867182715261534176219140214065a885a652a686a5657461749074759385438143a2818671 box34500_13_gram48_run8_eq (run_from_eq row34500Orientation.signs 8 10 0x7186817686a56574853281325491867182715261534176219140214065a885a652a686a5 box34500_13_gram48_run16_eq (run_from_eq row34500Orientation.signs 8 2 0x7186817686a56574853281325491867182715261 box34500_13_gram48_run24_eq (box34500_13_gram48_run32_eq))))

def box34500_13_gram48 : Tree 11 := .close 34 0x7186817686a56574853281325491867182715261534176219140214065a885a652a686a5657461749074759385438143a281867184715471827176214270327073407140
private theorem box34500_13_gram48_checked : box34500_13_gram48.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram46_right = true :=
  Tree.checkToFrom_close_eq box34500_13_gram48_run (by decide +kernel)

def box34500_13_gram46 : Tree 11 := .split 18 0x65a8a1658532529352738671657182717621213092747593534142703270734071405410 4 7 (-88835589508002) box34500_13_gram47 box34500_13_gram48
private theorem box34500_13_gram46_checked : box34500_13_gram46.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram44_right = true :=
  Tree.checkToFrom_split_eq box34500_13_gram46_run box34500_13_gram46_left_eq box34500_13_gram46_right_eq box34500_13_gram47_checked box34500_13_gram48_checked

def box34500_13_gram44 : Tree 11 := .split 25 0x5493509353415041541075945493509353415041541052105493509350419340907454919041719491749176967476217140 0 7 (187858038704699) box34500_13_gram45 box34500_13_gram46
private theorem box34500_13_gram44_checked : box34500_13_gram44.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram43_left = true :=
  Tree.checkToFrom_split_eq box34500_13_gram44_run box34500_13_gram44_left_eq box34500_13_gram44_right_eq box34500_13_gram45_checked box34500_13_gram46_checked

private def box34500_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram43_right.bind (run row34500Orientation.signs 8 0x5410759450416174549350935491526176212180934091409130907490729274804380728471827142707140))).map Grid.toRows)
private def box34500_13_gram49_run0 : Option (Grid 11) := box34500_13_gram49_run0Rows.map Grid.ofRows
private theorem box34500_13_gram49_run0_eq : (box34500_13_gram43_right.bind (run row34500Orientation.signs 8 0x5410759450416174549350935491526176212180934091409130907490729274804380728471827142707140)) = box34500_13_gram49_run0 := by decide +kernel

private def box34500_13_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram49_run0.bind (run row34500Orientation.signs 8 0x54107594504161745493509354915261762121809340914091309074))).map Grid.toRows)
private def box34500_13_gram49_run8 : Option (Grid 11) := box34500_13_gram49_run8Rows.map Grid.ofRows
private theorem box34500_13_gram49_run8_eq : (box34500_13_gram49_run0.bind (run row34500Orientation.signs 8 0x54107594504161745493509354915261762121809340914091309074)) = box34500_13_gram49_run8 := by decide +kernel

private def box34500_13_gram49_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram49_run8.bind (run row34500Orientation.signs 6 0x541075945041617454935093))).map Grid.toRows)
private def box34500_13_gram49_run16 : Option (Grid 11) := box34500_13_gram49_run16Rows.map Grid.ofRows
private theorem box34500_13_gram49_run16_eq : (box34500_13_gram49_run8.bind (run row34500Orientation.signs 6 0x541075945041617454935093)) = box34500_13_gram49_run16 := by decide +kernel

private theorem box34500_13_gram49_run : box34500_13_gram43_right.bind (run row34500Orientation.signs 22 0x5410759450416174549350935491526176212180934091409130907490729274804380728471827142707140) = box34500_13_gram49_run16 :=
  run_from_eq row34500Orientation.signs 8 14 0x5410759450416174549350935491526176212180934091409130907490729274804380728471827142707140 box34500_13_gram49_run0_eq (run_from_eq row34500Orientation.signs 8 6 0x54107594504161745493509354915261762121809340914091309074 box34500_13_gram49_run8_eq (box34500_13_gram49_run16_eq))

private def box34500_13_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram49_run16 0 0 0 7 (187858038704699) false).map Grid.toRows)
private def box34500_13_gram49_left : Option (Grid 11) := box34500_13_gram49_leftRows.map Grid.ofRows
private theorem box34500_13_gram49_left_eq : splitChild? row34500Orientation.signs box34500_13_gram49_run16 0 0 0 7 (187858038704699) false = box34500_13_gram49_left := by decide +kernel

private def box34500_13_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram49_run16 0 0 0 7 (187858038704699) true).map Grid.toRows)
private def box34500_13_gram49_right : Option (Grid 11) := box34500_13_gram49_rightRows.map Grid.ofRows
private theorem box34500_13_gram49_right_eq : splitChild? row34500Orientation.signs box34500_13_gram49_run16 0 0 0 7 (187858038704699) true = box34500_13_gram49_right := by decide +kernel

private def box34500_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram49_left.bind (run row34500Orientation.signs 8 0xa794a974a953a453a382a462a352a781a2818271a761a261526153417621541065a8a387a18785a6a165657461745493529350938132549186718271a761762121809340914065a8617490748543814380438072867184718271762142703270754073407140))).map Grid.toRows)
private def box34500_13_gram50_run0 : Option (Grid 11) := box34500_13_gram50_run0Rows.map Grid.ofRows
private theorem box34500_13_gram50_run0_eq : (box34500_13_gram49_left.bind (run row34500Orientation.signs 8 0xa794a974a953a453a382a462a352a781a2818271a761a261526153417621541065a8a387a18785a6a165657461745493529350938132549186718271a761762121809340914065a8617490748543814380438072867184718271762142703270754073407140)) = box34500_13_gram50_run0 := by decide +kernel

private def box34500_13_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram50_run0.bind (run row34500Orientation.signs 8 0xa794a974a953a453a382a462a352a781a2818271a761a261526153417621541065a8a387a18785a6a165657461745493529350938132549186718271a761762121809340914065a86174907485438143804380728671))).map Grid.toRows)
private def box34500_13_gram50_run8 : Option (Grid 11) := box34500_13_gram50_run8Rows.map Grid.ofRows
private theorem box34500_13_gram50_run8_eq : (box34500_13_gram50_run0.bind (run row34500Orientation.signs 8 0xa794a974a953a453a382a462a352a781a2818271a761a261526153417621541065a8a387a18785a6a165657461745493529350938132549186718271a761762121809340914065a86174907485438143804380728671)) = box34500_13_gram50_run8 := by decide +kernel

private def box34500_13_gram50_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram50_run8.bind (run row34500Orientation.signs 8 0xa794a974a953a453a382a462a352a781a2818271a761a261526153417621541065a8a387a18785a6a165657461745493529350938132549186718271a7617621218093409140))).map Grid.toRows)
private def box34500_13_gram50_run16 : Option (Grid 11) := box34500_13_gram50_run16Rows.map Grid.ofRows
private theorem box34500_13_gram50_run16_eq : (box34500_13_gram50_run8.bind (run row34500Orientation.signs 8 0xa794a974a953a453a382a462a352a781a2818271a761a261526153417621541065a8a387a18785a6a165657461745493529350938132549186718271a7617621218093409140)) = box34500_13_gram50_run16 := by decide +kernel

private def box34500_13_gram50_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram50_run16.bind (run row34500Orientation.signs 8 0xa794a974a953a453a382a462a352a781a2818271a761a261526153417621541065a8a387a18785a6a165657461745493529350938132))).map Grid.toRows)
private def box34500_13_gram50_run24 : Option (Grid 11) := box34500_13_gram50_run24Rows.map Grid.ofRows
private theorem box34500_13_gram50_run24_eq : (box34500_13_gram50_run16.bind (run row34500Orientation.signs 8 0xa794a974a953a453a382a462a352a781a2818271a761a261526153417621541065a8a387a18785a6a165657461745493529350938132)) = box34500_13_gram50_run24 := by decide +kernel

private def box34500_13_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram50_run24.bind (run row34500Orientation.signs 8 0xa794a974a953a453a382a462a352a781a2818271a761a261526153417621541065a8a387a187))).map Grid.toRows)
private def box34500_13_gram50_run32 : Option (Grid 11) := box34500_13_gram50_run32Rows.map Grid.ofRows
private theorem box34500_13_gram50_run32_eq : (box34500_13_gram50_run24.bind (run row34500Orientation.signs 8 0xa794a974a953a453a382a462a352a781a2818271a761a261526153417621541065a8a387a187)) = box34500_13_gram50_run32 := by decide +kernel

private def box34500_13_gram50_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram50_run32.bind (run row34500Orientation.signs 8 0xa794a974a953a453a382a462a352a781a2818271a761))).map Grid.toRows)
private def box34500_13_gram50_run40 : Option (Grid 11) := box34500_13_gram50_run40Rows.map Grid.ofRows
private theorem box34500_13_gram50_run40_eq : (box34500_13_gram50_run32.bind (run row34500Orientation.signs 8 0xa794a974a953a453a382a462a352a781a2818271a761)) = box34500_13_gram50_run40 := by decide +kernel

private def box34500_13_gram50_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram50_run40.bind (run row34500Orientation.signs 3 0xa794a974a953))).map Grid.toRows)
private def box34500_13_gram50_run48 : Option (Grid 11) := box34500_13_gram50_run48Rows.map Grid.ofRows
private theorem box34500_13_gram50_run48_eq : (box34500_13_gram50_run40.bind (run row34500Orientation.signs 3 0xa794a974a953)) = box34500_13_gram50_run48 := by decide +kernel

private theorem box34500_13_gram50_run : box34500_13_gram49_left.bind (run row34500Orientation.signs 51 0xa794a974a953a453a382a462a352a781a2818271a761a261526153417621541065a8a387a18785a6a165657461745493529350938132549186718271a761762121809340914065a8617490748543814380438072867184718271762142703270754073407140) = box34500_13_gram50_run48 :=
  run_from_eq row34500Orientation.signs 8 43 0xa794a974a953a453a382a462a352a781a2818271a761a261526153417621541065a8a387a18785a6a165657461745493529350938132549186718271a761762121809340914065a8617490748543814380438072867184718271762142703270754073407140 box34500_13_gram50_run0_eq (run_from_eq row34500Orientation.signs 8 35 0xa794a974a953a453a382a462a352a781a2818271a761a261526153417621541065a8a387a18785a6a165657461745493529350938132549186718271a761762121809340914065a86174907485438143804380728671 box34500_13_gram50_run8_eq (run_from_eq row34500Orientation.signs 8 27 0xa794a974a953a453a382a462a352a781a2818271a761a261526153417621541065a8a387a18785a6a165657461745493529350938132549186718271a7617621218093409140 box34500_13_gram50_run16_eq (run_from_eq row34500Orientation.signs 8 19 0xa794a974a953a453a382a462a352a781a2818271a761a261526153417621541065a8a387a18785a6a165657461745493529350938132 box34500_13_gram50_run24_eq (run_from_eq row34500Orientation.signs 8 11 0xa794a974a953a453a382a462a352a781a2818271a761a261526153417621541065a8a387a187 box34500_13_gram50_run32_eq (run_from_eq row34500Orientation.signs 8 3 0xa794a974a953a453a382a462a352a781a2818271a761 box34500_13_gram50_run40_eq (box34500_13_gram50_run48_eq))))))

def box34500_13_gram50 : Tree 11 := .close 51 0xa794a974a953a453a382a462a352a781a2818271a761a261526153417621541065a8a387a18785a6a165657461745493529350938132549186718271a761762121809340914065a8617490748543814380438072867184718271762142703270754073407140
private theorem box34500_13_gram50_checked : box34500_13_gram50.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram49_left = true :=
  Tree.checkToFrom_close_eq box34500_13_gram50_run (by decide +kernel)

private def box34500_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram49_right.bind (run row34500Orientation.signs 8 0x906550a4659460949674a0545493538282715261a0619651a0517621218065a885a652a6a476a17686a5a165659380438072607285328132a781a281867184718271a761526176212180a740634065a885a6a1656394a08496746593804380726072853281328671847182715261a061762121806340843065a885a6a4866394967465938043807260728532813286718471827176212180634065a8639496746174607452938072607281328671827176212180927461748543804380728471827176214270327073407140))).map Grid.toRows)
private def box34500_13_gram51_run0 : Option (Grid 11) := box34500_13_gram51_run0Rows.map Grid.ofRows
private theorem box34500_13_gram51_run0_eq : (box34500_13_gram49_right.bind (run row34500Orientation.signs 8 0x906550a4659460949674a0545493538282715261a0619651a0517621218065a885a652a6a476a17686a5a165659380438072607285328132a781a281867184718271a761526176212180a740634065a885a6a1656394a08496746593804380726072853281328671847182715261a061762121806340843065a885a6a4866394967465938043807260728532813286718471827176212180634065a8639496746174607452938072607281328671827176212180927461748543804380728471827176214270327073407140)) = box34500_13_gram51_run0 := by decide +kernel

private def box34500_13_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram51_run0.bind (run row34500Orientation.signs 8 0x906550a4659460949674a0545493538282715261a0619651a0517621218065a885a652a6a476a17686a5a165659380438072607285328132a781a281867184718271a761526176212180a740634065a885a6a1656394a08496746593804380726072853281328671847182715261a061762121806340843065a885a6a4866394967465938043807260728532813286718471827176212180634065a86394967461746074529380726072813286718271762121809274617485438043))).map Grid.toRows)
private def box34500_13_gram51_run8 : Option (Grid 11) := box34500_13_gram51_run8Rows.map Grid.ofRows
private theorem box34500_13_gram51_run8_eq : (box34500_13_gram51_run0.bind (run row34500Orientation.signs 8 0x906550a4659460949674a0545493538282715261a0619651a0517621218065a885a652a6a476a17686a5a165659380438072607285328132a781a281867184718271a761526176212180a740634065a885a6a1656394a08496746593804380726072853281328671847182715261a061762121806340843065a885a6a4866394967465938043807260728532813286718471827176212180634065a86394967461746074529380726072813286718271762121809274617485438043)) = box34500_13_gram51_run8 := by decide +kernel

private def box34500_13_gram51_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram51_run8.bind (run row34500Orientation.signs 8 0x906550a4659460949674a0545493538282715261a0619651a0517621218065a885a652a6a476a17686a5a165659380438072607285328132a781a281867184718271a761526176212180a740634065a885a6a1656394a08496746593804380726072853281328671847182715261a061762121806340843065a885a6a4866394967465938043807260728532813286718471827176212180634065a863949674617460745293807260728132))).map Grid.toRows)
private def box34500_13_gram51_run16 : Option (Grid 11) := box34500_13_gram51_run16Rows.map Grid.ofRows
private theorem box34500_13_gram51_run16_eq : (box34500_13_gram51_run8.bind (run row34500Orientation.signs 8 0x906550a4659460949674a0545493538282715261a0619651a0517621218065a885a652a6a476a17686a5a165659380438072607285328132a781a281867184718271a761526176212180a740634065a885a6a1656394a08496746593804380726072853281328671847182715261a061762121806340843065a885a6a4866394967465938043807260728532813286718471827176212180634065a863949674617460745293807260728132)) = box34500_13_gram51_run16 := by decide +kernel

private def box34500_13_gram51_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram51_run16.bind (run row34500Orientation.signs 8 0x906550a4659460949674a0545493538282715261a0619651a0517621218065a885a652a6a476a17686a5a165659380438072607285328132a781a281867184718271a761526176212180a740634065a885a6a1656394a08496746593804380726072853281328671847182715261a061762121806340843065a885a6a4866394967465938043807260728532813286718471827176212180634065a8))).map Grid.toRows)
private def box34500_13_gram51_run24 : Option (Grid 11) := box34500_13_gram51_run24Rows.map Grid.ofRows
private theorem box34500_13_gram51_run24_eq : (box34500_13_gram51_run16.bind (run row34500Orientation.signs 8 0x906550a4659460949674a0545493538282715261a0619651a0517621218065a885a652a6a476a17686a5a165659380438072607285328132a781a281867184718271a761526176212180a740634065a885a6a1656394a08496746593804380726072853281328671847182715261a061762121806340843065a885a6a4866394967465938043807260728532813286718471827176212180634065a8)) = box34500_13_gram51_run24 := by decide +kernel

private def box34500_13_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram51_run24.bind (run row34500Orientation.signs 8 0x906550a4659460949674a0545493538282715261a0619651a0517621218065a885a652a6a476a17686a5a165659380438072607285328132a781a281867184718271a761526176212180a740634065a885a6a1656394a08496746593804380726072853281328671847182715261a061762121806340843065a885a6a4866394967465938043807260728532))).map Grid.toRows)
private def box34500_13_gram51_run32 : Option (Grid 11) := box34500_13_gram51_run32Rows.map Grid.ofRows
private theorem box34500_13_gram51_run32_eq : (box34500_13_gram51_run24.bind (run row34500Orientation.signs 8 0x906550a4659460949674a0545493538282715261a0619651a0517621218065a885a652a6a476a17686a5a165659380438072607285328132a781a281867184718271a761526176212180a740634065a885a6a1656394a08496746593804380726072853281328671847182715261a061762121806340843065a885a6a4866394967465938043807260728532)) = box34500_13_gram51_run32 := by decide +kernel

private def box34500_13_gram51_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram51_run32.bind (run row34500Orientation.signs 8 0x906550a4659460949674a0545493538282715261a0619651a0517621218065a885a652a6a476a17686a5a165659380438072607285328132a781a281867184718271a761526176212180a740634065a885a6a1656394a08496746593804380726072853281328671847182715261a061762121806340843065a885a6))).map Grid.toRows)
private def box34500_13_gram51_run40 : Option (Grid 11) := box34500_13_gram51_run40Rows.map Grid.ofRows
private theorem box34500_13_gram51_run40_eq : (box34500_13_gram51_run32.bind (run row34500Orientation.signs 8 0x906550a4659460949674a0545493538282715261a0619651a0517621218065a885a652a6a476a17686a5a165659380438072607285328132a781a281867184718271a761526176212180a740634065a885a6a1656394a08496746593804380726072853281328671847182715261a061762121806340843065a885a6)) = box34500_13_gram51_run40 := by decide +kernel

private def box34500_13_gram51_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram51_run40.bind (run row34500Orientation.signs 8 0x906550a4659460949674a0545493538282715261a0619651a0517621218065a885a652a6a476a17686a5a165659380438072607285328132a781a281867184718271a761526176212180a740634065a885a6a1656394a0849674659380438072607285328132867184718271))).map Grid.toRows)
private def box34500_13_gram51_run48 : Option (Grid 11) := box34500_13_gram51_run48Rows.map Grid.ofRows
private theorem box34500_13_gram51_run48_eq : (box34500_13_gram51_run40.bind (run row34500Orientation.signs 8 0x906550a4659460949674a0545493538282715261a0619651a0517621218065a885a652a6a476a17686a5a165659380438072607285328132a781a281867184718271a761526176212180a740634065a885a6a1656394a0849674659380438072607285328132867184718271)) = box34500_13_gram51_run48 := by decide +kernel

private def box34500_13_gram51_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram51_run48.bind (run row34500Orientation.signs 8 0x906550a4659460949674a0545493538282715261a0619651a0517621218065a885a652a6a476a17686a5a165659380438072607285328132a781a281867184718271a761526176212180a740634065a885a6a1656394a08496746593))).map Grid.toRows)
private def box34500_13_gram51_run56 : Option (Grid 11) := box34500_13_gram51_run56Rows.map Grid.ofRows
private theorem box34500_13_gram51_run56_eq : (box34500_13_gram51_run48.bind (run row34500Orientation.signs 8 0x906550a4659460949674a0545493538282715261a0619651a0517621218065a885a652a6a476a17686a5a165659380438072607285328132a781a281867184718271a761526176212180a740634065a885a6a1656394a08496746593)) = box34500_13_gram51_run56 := by decide +kernel

private def box34500_13_gram51_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram51_run56.bind (run row34500Orientation.signs 8 0x906550a4659460949674a0545493538282715261a0619651a0517621218065a885a652a6a476a17686a5a165659380438072607285328132a781a281867184718271a761526176212180a740))).map Grid.toRows)
private def box34500_13_gram51_run64 : Option (Grid 11) := box34500_13_gram51_run64Rows.map Grid.ofRows
private theorem box34500_13_gram51_run64_eq : (box34500_13_gram51_run56.bind (run row34500Orientation.signs 8 0x906550a4659460949674a0545493538282715261a0619651a0517621218065a885a652a6a476a17686a5a165659380438072607285328132a781a281867184718271a761526176212180a740)) = box34500_13_gram51_run64 := by decide +kernel

private def box34500_13_gram51_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram51_run64.bind (run row34500Orientation.signs 8 0x906550a4659460949674a0545493538282715261a0619651a0517621218065a885a652a6a476a17686a5a165659380438072607285328132a781a281))).map Grid.toRows)
private def box34500_13_gram51_run72 : Option (Grid 11) := box34500_13_gram51_run72Rows.map Grid.ofRows
private theorem box34500_13_gram51_run72_eq : (box34500_13_gram51_run64.bind (run row34500Orientation.signs 8 0x906550a4659460949674a0545493538282715261a0619651a0517621218065a885a652a6a476a17686a5a165659380438072607285328132a781a281)) = box34500_13_gram51_run72 := by decide +kernel

private def box34500_13_gram51_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram51_run72.bind (run row34500Orientation.signs 8 0x906550a4659460949674a0545493538282715261a0619651a0517621218065a885a652a6a476a17686a5a165))).map Grid.toRows)
private def box34500_13_gram51_run80 : Option (Grid 11) := box34500_13_gram51_run80Rows.map Grid.ofRows
private theorem box34500_13_gram51_run80_eq : (box34500_13_gram51_run72.bind (run row34500Orientation.signs 8 0x906550a4659460949674a0545493538282715261a0619651a0517621218065a885a652a6a476a17686a5a165)) = box34500_13_gram51_run80 := by decide +kernel

private def box34500_13_gram51_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram51_run80.bind (run row34500Orientation.signs 8 0x906550a4659460949674a0545493538282715261a0619651a0517621))).map Grid.toRows)
private def box34500_13_gram51_run88 : Option (Grid 11) := box34500_13_gram51_run88Rows.map Grid.ofRows
private theorem box34500_13_gram51_run88_eq : (box34500_13_gram51_run80.bind (run row34500Orientation.signs 8 0x906550a4659460949674a0545493538282715261a0619651a0517621)) = box34500_13_gram51_run88 := by decide +kernel

private def box34500_13_gram51_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram51_run88.bind (run row34500Orientation.signs 6 0x906550a4659460949674a054))).map Grid.toRows)
private def box34500_13_gram51_run96 : Option (Grid 11) := box34500_13_gram51_run96Rows.map Grid.ofRows
private theorem box34500_13_gram51_run96_eq : (box34500_13_gram51_run88.bind (run row34500Orientation.signs 6 0x906550a4659460949674a054)) = box34500_13_gram51_run96 := by decide +kernel

private theorem box34500_13_gram51_run : box34500_13_gram49_right.bind (run row34500Orientation.signs 102 0x906550a4659460949674a0545493538282715261a0619651a0517621218065a885a652a6a476a17686a5a165659380438072607285328132a781a281867184718271a761526176212180a740634065a885a6a1656394a08496746593804380726072853281328671847182715261a061762121806340843065a885a6a4866394967465938043807260728532813286718471827176212180634065a8639496746174607452938072607281328671827176212180927461748543804380728471827176214270327073407140) = box34500_13_gram51_run96 :=
  run_from_eq row34500Orientation.signs 8 94 0x906550a4659460949674a0545493538282715261a0619651a0517621218065a885a652a6a476a17686a5a165659380438072607285328132a781a281867184718271a761526176212180a740634065a885a6a1656394a08496746593804380726072853281328671847182715261a061762121806340843065a885a6a4866394967465938043807260728532813286718471827176212180634065a8639496746174607452938072607281328671827176212180927461748543804380728471827176214270327073407140 box34500_13_gram51_run0_eq (run_from_eq row34500Orientation.signs 8 86 0x906550a4659460949674a0545493538282715261a0619651a0517621218065a885a652a6a476a17686a5a165659380438072607285328132a781a281867184718271a761526176212180a740634065a885a6a1656394a08496746593804380726072853281328671847182715261a061762121806340843065a885a6a4866394967465938043807260728532813286718471827176212180634065a86394967461746074529380726072813286718271762121809274617485438043 box34500_13_gram51_run8_eq (run_from_eq row34500Orientation.signs 8 78 0x906550a4659460949674a0545493538282715261a0619651a0517621218065a885a652a6a476a17686a5a165659380438072607285328132a781a281867184718271a761526176212180a740634065a885a6a1656394a08496746593804380726072853281328671847182715261a061762121806340843065a885a6a4866394967465938043807260728532813286718471827176212180634065a863949674617460745293807260728132 box34500_13_gram51_run16_eq (run_from_eq row34500Orientation.signs 8 70 0x906550a4659460949674a0545493538282715261a0619651a0517621218065a885a652a6a476a17686a5a165659380438072607285328132a781a281867184718271a761526176212180a740634065a885a6a1656394a08496746593804380726072853281328671847182715261a061762121806340843065a885a6a4866394967465938043807260728532813286718471827176212180634065a8 box34500_13_gram51_run24_eq (run_from_eq row34500Orientation.signs 8 62 0x906550a4659460949674a0545493538282715261a0619651a0517621218065a885a652a6a476a17686a5a165659380438072607285328132a781a281867184718271a761526176212180a740634065a885a6a1656394a08496746593804380726072853281328671847182715261a061762121806340843065a885a6a4866394967465938043807260728532 box34500_13_gram51_run32_eq (run_from_eq row34500Orientation.signs 8 54 0x906550a4659460949674a0545493538282715261a0619651a0517621218065a885a652a6a476a17686a5a165659380438072607285328132a781a281867184718271a761526176212180a740634065a885a6a1656394a08496746593804380726072853281328671847182715261a061762121806340843065a885a6 box34500_13_gram51_run40_eq (run_from_eq row34500Orientation.signs 8 46 0x906550a4659460949674a0545493538282715261a0619651a0517621218065a885a652a6a476a17686a5a165659380438072607285328132a781a281867184718271a761526176212180a740634065a885a6a1656394a0849674659380438072607285328132867184718271 box34500_13_gram51_run48_eq (run_from_eq row34500Orientation.signs 8 38 0x906550a4659460949674a0545493538282715261a0619651a0517621218065a885a652a6a476a17686a5a165659380438072607285328132a781a281867184718271a761526176212180a740634065a885a6a1656394a08496746593 box34500_13_gram51_run56_eq (run_from_eq row34500Orientation.signs 8 30 0x906550a4659460949674a0545493538282715261a0619651a0517621218065a885a652a6a476a17686a5a165659380438072607285328132a781a281867184718271a761526176212180a740 box34500_13_gram51_run64_eq (run_from_eq row34500Orientation.signs 8 22 0x906550a4659460949674a0545493538282715261a0619651a0517621218065a885a652a6a476a17686a5a165659380438072607285328132a781a281 box34500_13_gram51_run72_eq (run_from_eq row34500Orientation.signs 8 14 0x906550a4659460949674a0545493538282715261a0619651a0517621218065a885a652a6a476a17686a5a165 box34500_13_gram51_run80_eq (run_from_eq row34500Orientation.signs 8 6 0x906550a4659460949674a0545493538282715261a0619651a0517621 box34500_13_gram51_run88_eq (box34500_13_gram51_run96_eq))))))))))))

def box34500_13_gram51 : Tree 11 := .close 102 0x906550a4659460949674a0545493538282715261a0619651a0517621218065a885a652a6a476a17686a5a165659380438072607285328132a781a281867184718271a761526176212180a740634065a885a6a1656394a08496746593804380726072853281328671847182715261a061762121806340843065a885a6a4866394967465938043807260728532813286718471827176212180634065a8639496746174607452938072607281328671827176212180927461748543804380728471827176214270327073407140
private theorem box34500_13_gram51_checked : box34500_13_gram51.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram49_right = true :=
  Tree.checkToFrom_close_eq box34500_13_gram51_run (by decide +kernel)

def box34500_13_gram49 : Tree 11 := .split 22 0x5410759450416174549350935491526176212180934091409130907490729274804380728471827142707140 0 7 (187858038704699) box34500_13_gram50 box34500_13_gram51
private theorem box34500_13_gram49_checked : box34500_13_gram49.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram43_right = true :=
  Tree.checkToFrom_split_eq box34500_13_gram49_run box34500_13_gram49_left_eq box34500_13_gram49_right_eq box34500_13_gram50_checked box34500_13_gram51_checked

def box34500_13_gram43 : Tree 11 := .split 7 0x2130764242703270734071307320 4 7 (-76457783358415) box34500_13_gram44 box34500_13_gram49
private theorem box34500_13_gram43_checked : box34500_13_gram43.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram39_right = true :=
  Tree.checkToFrom_split_eq box34500_13_gram43_run box34500_13_gram43_left_eq box34500_13_gram43_right_eq box34500_13_gram44_checked box34500_13_gram49_checked

def box34500_13_gram39 : Tree 11 := .split 0 0x0 0 7 (175480232555112) box34500_13_gram40 box34500_13_gram43
private theorem box34500_13_gram39_checked : box34500_13_gram39.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram38_left = true :=
  Tree.checkToFrom_split_eq box34500_13_gram39_run box34500_13_gram39_left_eq box34500_13_gram39_right_eq box34500_13_gram40_checked box34500_13_gram43_checked

private def box34500_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram38_right.bind (run row34500Orientation.signs 2 0x92744270))).map Grid.toRows)
private def box34500_13_gram52_run0 : Option (Grid 11) := box34500_13_gram52_run0Rows.map Grid.ofRows
private theorem box34500_13_gram52_run0_eq : (box34500_13_gram38_right.bind (run row34500Orientation.signs 2 0x92744270)) = box34500_13_gram52_run0 := by decide +kernel

private theorem box34500_13_gram52_run : box34500_13_gram38_right.bind (run row34500Orientation.signs 2 0x92744270) = box34500_13_gram52_run0 :=
  box34500_13_gram52_run0_eq

private def box34500_13_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram52_run0 0 0 0 7 (175480232555112) false).map Grid.toRows)
private def box34500_13_gram52_left : Option (Grid 11) := box34500_13_gram52_leftRows.map Grid.ofRows
private theorem box34500_13_gram52_left_eq : splitChild? row34500Orientation.signs box34500_13_gram52_run0 0 0 0 7 (175480232555112) false = box34500_13_gram52_left := by decide +kernel

private def box34500_13_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram52_run0 0 0 0 7 (175480232555112) true).map Grid.toRows)
private def box34500_13_gram52_right : Option (Grid 11) := box34500_13_gram52_rightRows.map Grid.ofRows
private theorem box34500_13_gram52_right_eq : splitChild? row34500Orientation.signs box34500_13_gram52_run0 0 0 0 7 (175480232555112) true = box34500_13_gram52_right := by decide +kernel

private def box34500_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram52_left.bind (run row34500Orientation.signs 8 0xa1829072925352a88521a2615261a165529365a1a28192746174a1828271a2617621218093404276617480728271762121805210509380439072807282719041804132709130927421749072847173414270734071407130))).map Grid.toRows)
private def box34500_13_gram53_run0 : Option (Grid 11) := box34500_13_gram53_run0Rows.map Grid.ofRows
private theorem box34500_13_gram53_run0_eq : (box34500_13_gram52_left.bind (run row34500Orientation.signs 8 0xa1829072925352a88521a2615261a165529365a1a28192746174a1828271a2617621218093404276617480728271762121805210509380439072807282719041804132709130927421749072847173414270734071407130)) = box34500_13_gram53_run0 := by decide +kernel

private def box34500_13_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram53_run0.bind (run row34500Orientation.signs 8 0xa1829072925352a88521a2615261a165529365a1a28192746174a1828271a26176212180934042766174807282717621218052105093804390728072827190418041327091309274))).map Grid.toRows)
private def box34500_13_gram53_run8 : Option (Grid 11) := box34500_13_gram53_run8Rows.map Grid.ofRows
private theorem box34500_13_gram53_run8_eq : (box34500_13_gram53_run0.bind (run row34500Orientation.signs 8 0xa1829072925352a88521a2615261a165529365a1a28192746174a1828271a26176212180934042766174807282717621218052105093804390728072827190418041327091309274)) = box34500_13_gram53_run8 := by decide +kernel

private def box34500_13_gram53_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram53_run8.bind (run row34500Orientation.signs 8 0xa1829072925352a88521a2615261a165529365a1a28192746174a1828271a261762121809340427661748072827176212180521050938043))).map Grid.toRows)
private def box34500_13_gram53_run16 : Option (Grid 11) := box34500_13_gram53_run16Rows.map Grid.ofRows
private theorem box34500_13_gram53_run16_eq : (box34500_13_gram53_run8.bind (run row34500Orientation.signs 8 0xa1829072925352a88521a2615261a165529365a1a28192746174a1828271a261762121809340427661748072827176212180521050938043)) = box34500_13_gram53_run16 := by decide +kernel

private def box34500_13_gram53_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram53_run16.bind (run row34500Orientation.signs 8 0xa1829072925352a88521a2615261a165529365a1a28192746174a1828271a2617621218093404276))).map Grid.toRows)
private def box34500_13_gram53_run24 : Option (Grid 11) := box34500_13_gram53_run24Rows.map Grid.ofRows
private theorem box34500_13_gram53_run24_eq : (box34500_13_gram53_run16.bind (run row34500Orientation.signs 8 0xa1829072925352a88521a2615261a165529365a1a28192746174a1828271a2617621218093404276)) = box34500_13_gram53_run24 := by decide +kernel

private def box34500_13_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram53_run24.bind (run row34500Orientation.signs 8 0xa1829072925352a88521a2615261a165529365a1a2819274))).map Grid.toRows)
private def box34500_13_gram53_run32 : Option (Grid 11) := box34500_13_gram53_run32Rows.map Grid.ofRows
private theorem box34500_13_gram53_run32_eq : (box34500_13_gram53_run24.bind (run row34500Orientation.signs 8 0xa1829072925352a88521a2615261a165529365a1a2819274)) = box34500_13_gram53_run32 := by decide +kernel

private def box34500_13_gram53_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram53_run32.bind (run row34500Orientation.signs 4 0xa1829072925352a8))).map Grid.toRows)
private def box34500_13_gram53_run40 : Option (Grid 11) := box34500_13_gram53_run40Rows.map Grid.ofRows
private theorem box34500_13_gram53_run40_eq : (box34500_13_gram53_run32.bind (run row34500Orientation.signs 4 0xa1829072925352a8)) = box34500_13_gram53_run40 := by decide +kernel

private theorem box34500_13_gram53_run : box34500_13_gram52_left.bind (run row34500Orientation.signs 44 0xa1829072925352a88521a2615261a165529365a1a28192746174a1828271a2617621218093404276617480728271762121805210509380439072807282719041804132709130927421749072847173414270734071407130) = box34500_13_gram53_run40 :=
  run_from_eq row34500Orientation.signs 8 36 0xa1829072925352a88521a2615261a165529365a1a28192746174a1828271a2617621218093404276617480728271762121805210509380439072807282719041804132709130927421749072847173414270734071407130 box34500_13_gram53_run0_eq (run_from_eq row34500Orientation.signs 8 28 0xa1829072925352a88521a2615261a165529365a1a28192746174a1828271a26176212180934042766174807282717621218052105093804390728072827190418041327091309274 box34500_13_gram53_run8_eq (run_from_eq row34500Orientation.signs 8 20 0xa1829072925352a88521a2615261a165529365a1a28192746174a1828271a261762121809340427661748072827176212180521050938043 box34500_13_gram53_run16_eq (run_from_eq row34500Orientation.signs 8 12 0xa1829072925352a88521a2615261a165529365a1a28192746174a1828271a2617621218093404276 box34500_13_gram53_run24_eq (run_from_eq row34500Orientation.signs 8 4 0xa1829072925352a88521a2615261a165529365a1a2819274 box34500_13_gram53_run32_eq (box34500_13_gram53_run40_eq)))))

private def box34500_13_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram53_run40 0 0 4 7 (-26946558760065) false).map Grid.toRows)
private def box34500_13_gram53_left : Option (Grid 11) := box34500_13_gram53_leftRows.map Grid.ofRows
private theorem box34500_13_gram53_left_eq : splitChild? row34500Orientation.signs box34500_13_gram53_run40 0 0 4 7 (-26946558760065) false = box34500_13_gram53_left := by decide +kernel

private def box34500_13_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram53_run40 0 0 4 7 (-26946558760065) true).map Grid.toRows)
private def box34500_13_gram53_right : Option (Grid 11) := box34500_13_gram53_rightRows.map Grid.ofRows
private theorem box34500_13_gram53_right_eq : splitChild? row34500Orientation.signs box34500_13_gram53_run40 0 0 4 7 (-26946558760065) true = box34500_13_gram53_right := by decide +kernel

private def box34500_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram53_left.bind (run row34500Orientation.signs 8 0xa182a15281328271a2612180a19591746174529380438471a9513270734091407140))).map Grid.toRows)
private def box34500_13_gram54_run0 : Option (Grid 11) := box34500_13_gram54_run0Rows.map Grid.ofRows
private theorem box34500_13_gram54_run0_eq : (box34500_13_gram53_left.bind (run row34500Orientation.signs 8 0xa182a15281328271a2612180a19591746174529380438471a9513270734091407140)) = box34500_13_gram54_run0 := by decide +kernel

private def box34500_13_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram54_run0.bind (run row34500Orientation.signs 8 0xa182a15281328271a2612180a19591746174))).map Grid.toRows)
private def box34500_13_gram54_run8 : Option (Grid 11) := box34500_13_gram54_run8Rows.map Grid.ofRows
private theorem box34500_13_gram54_run8_eq : (box34500_13_gram54_run0.bind (run row34500Orientation.signs 8 0xa182a15281328271a2612180a19591746174)) = box34500_13_gram54_run8 := by decide +kernel

private def box34500_13_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram54_run8.bind (run row34500Orientation.signs 1 0xa182))).map Grid.toRows)
private def box34500_13_gram54_run16 : Option (Grid 11) := box34500_13_gram54_run16Rows.map Grid.ofRows
private theorem box34500_13_gram54_run16_eq : (box34500_13_gram54_run8.bind (run row34500Orientation.signs 1 0xa182)) = box34500_13_gram54_run16 := by decide +kernel

private theorem box34500_13_gram54_run : box34500_13_gram53_left.bind (run row34500Orientation.signs 17 0xa182a15281328271a2612180a19591746174529380438471a9513270734091407140) = box34500_13_gram54_run16 :=
  run_from_eq row34500Orientation.signs 8 9 0xa182a15281328271a2612180a19591746174529380438471a9513270734091407140 box34500_13_gram54_run0_eq (run_from_eq row34500Orientation.signs 8 1 0xa182a15281328271a2612180a19591746174 box34500_13_gram54_run8_eq (box34500_13_gram54_run16_eq))

def box34500_13_gram54 : Tree 11 := .close 17 0xa182a15281328271a2612180a19591746174529380438471a9513270734091407140
private theorem box34500_13_gram54_checked : box34500_13_gram54.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram53_left = true :=
  Tree.checkToFrom_close_eq box34500_13_gram54_run (by decide +kernel)

private def box34500_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram53_right.bind (run row34500Orientation.signs 8 0xa2818271a261218081a6a195617481438043a1828072867184718271a951762191407140))).map Grid.toRows)
private def box34500_13_gram55_run0 : Option (Grid 11) := box34500_13_gram55_run0Rows.map Grid.ofRows
private theorem box34500_13_gram55_run0_eq : (box34500_13_gram53_right.bind (run row34500Orientation.signs 8 0xa2818271a261218081a6a195617481438043a1828072867184718271a951762191407140)) = box34500_13_gram55_run0 := by decide +kernel

private def box34500_13_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram55_run0.bind (run row34500Orientation.signs 8 0xa2818271a261218081a6a195617481438043a182))).map Grid.toRows)
private def box34500_13_gram55_run8 : Option (Grid 11) := box34500_13_gram55_run8Rows.map Grid.ofRows
private theorem box34500_13_gram55_run8_eq : (box34500_13_gram55_run0.bind (run row34500Orientation.signs 8 0xa2818271a261218081a6a195617481438043a182)) = box34500_13_gram55_run8 := by decide +kernel

private def box34500_13_gram55_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram55_run8.bind (run row34500Orientation.signs 2 0xa2818271))).map Grid.toRows)
private def box34500_13_gram55_run16 : Option (Grid 11) := box34500_13_gram55_run16Rows.map Grid.ofRows
private theorem box34500_13_gram55_run16_eq : (box34500_13_gram55_run8.bind (run row34500Orientation.signs 2 0xa2818271)) = box34500_13_gram55_run16 := by decide +kernel

private theorem box34500_13_gram55_run : box34500_13_gram53_right.bind (run row34500Orientation.signs 18 0xa2818271a261218081a6a195617481438043a1828072867184718271a951762191407140) = box34500_13_gram55_run16 :=
  run_from_eq row34500Orientation.signs 8 10 0xa2818271a261218081a6a195617481438043a1828072867184718271a951762191407140 box34500_13_gram55_run0_eq (run_from_eq row34500Orientation.signs 8 2 0xa2818271a261218081a6a195617481438043a182 box34500_13_gram55_run8_eq (box34500_13_gram55_run16_eq))

def box34500_13_gram55 : Tree 11 := .close 18 0xa2818271a261218081a6a195617481438043a1828072867184718271a951762191407140
private theorem box34500_13_gram55_checked : box34500_13_gram55.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram53_right = true :=
  Tree.checkToFrom_close_eq box34500_13_gram55_run (by decide +kernel)

def box34500_13_gram53 : Tree 11 := .split 44 0xa1829072925352a88521a2615261a165529365a1a28192746174a1828271a2617621218093404276617480728271762121805210509380439072807282719041804132709130927421749072847173414270734071407130 4 7 (-26946558760065) box34500_13_gram54 box34500_13_gram55
private theorem box34500_13_gram53_checked : box34500_13_gram53.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram52_left = true :=
  Tree.checkToFrom_split_eq box34500_13_gram53_run box34500_13_gram53_left_eq box34500_13_gram53_right_eq box34500_13_gram54_checked box34500_13_gram55_checked

private def box34500_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram52_right.bind (run row34500Orientation.signs 8 0x218080438271804121408471427071407130))).map Grid.toRows)
private def box34500_13_gram56_run0 : Option (Grid 11) := box34500_13_gram56_run0Rows.map Grid.ofRows
private theorem box34500_13_gram56_run0_eq : (box34500_13_gram52_right.bind (run row34500Orientation.signs 8 0x218080438271804121408471427071407130)) = box34500_13_gram56_run0 := by decide +kernel

private def box34500_13_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram56_run0.bind (run row34500Orientation.signs 1 0x2180))).map Grid.toRows)
private def box34500_13_gram56_run8 : Option (Grid 11) := box34500_13_gram56_run8Rows.map Grid.ofRows
private theorem box34500_13_gram56_run8_eq : (box34500_13_gram56_run0.bind (run row34500Orientation.signs 1 0x2180)) = box34500_13_gram56_run8 := by decide +kernel

private theorem box34500_13_gram56_run : box34500_13_gram52_right.bind (run row34500Orientation.signs 9 0x218080438271804121408471427071407130) = box34500_13_gram56_run8 :=
  run_from_eq row34500Orientation.signs 8 1 0x218080438271804121408471427071407130 box34500_13_gram56_run0_eq (box34500_13_gram56_run8_eq)

private def box34500_13_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram56_run8 0 0 4 7 (-26946558760065) false).map Grid.toRows)
private def box34500_13_gram56_left : Option (Grid 11) := box34500_13_gram56_leftRows.map Grid.ofRows
private theorem box34500_13_gram56_left_eq : splitChild? row34500Orientation.signs box34500_13_gram56_run8 0 0 4 7 (-26946558760065) false = box34500_13_gram56_left := by decide +kernel

private def box34500_13_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_13_gram56_run8 0 0 4 7 (-26946558760065) true).map Grid.toRows)
private def box34500_13_gram56_right : Option (Grid 11) := box34500_13_gram56_rightRows.map Grid.ofRows
private theorem box34500_13_gram56_right_eq : splitChild? row34500Orientation.signs box34500_13_gram56_run8 0 0 4 7 (-26946558760065) true = box34500_13_gram56_right := by decide +kernel

private def box34500_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram56_left.bind (run row34500Orientation.signs 8 0x61a56593a1828271a261634063949674617460747621218061748043847176217140))).map Grid.toRows)
private def box34500_13_gram57_run0 : Option (Grid 11) := box34500_13_gram57_run0Rows.map Grid.ofRows
private theorem box34500_13_gram57_run0_eq : (box34500_13_gram56_left.bind (run row34500Orientation.signs 8 0x61a56593a1828271a261634063949674617460747621218061748043847176217140)) = box34500_13_gram57_run0 := by decide +kernel

private def box34500_13_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram57_run0.bind (run row34500Orientation.signs 8 0x61a56593a1828271a2616340639496746174))).map Grid.toRows)
private def box34500_13_gram57_run8 : Option (Grid 11) := box34500_13_gram57_run8Rows.map Grid.ofRows
private theorem box34500_13_gram57_run8_eq : (box34500_13_gram57_run0.bind (run row34500Orientation.signs 8 0x61a56593a1828271a2616340639496746174)) = box34500_13_gram57_run8 := by decide +kernel

private def box34500_13_gram57_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram57_run8.bind (run row34500Orientation.signs 1 0x61a5))).map Grid.toRows)
private def box34500_13_gram57_run16 : Option (Grid 11) := box34500_13_gram57_run16Rows.map Grid.ofRows
private theorem box34500_13_gram57_run16_eq : (box34500_13_gram57_run8.bind (run row34500Orientation.signs 1 0x61a5)) = box34500_13_gram57_run16 := by decide +kernel

private theorem box34500_13_gram57_run : box34500_13_gram56_left.bind (run row34500Orientation.signs 17 0x61a56593a1828271a261634063949674617460747621218061748043847176217140) = box34500_13_gram57_run16 :=
  run_from_eq row34500Orientation.signs 8 9 0x61a56593a1828271a261634063949674617460747621218061748043847176217140 box34500_13_gram57_run0_eq (run_from_eq row34500Orientation.signs 8 1 0x61a56593a1828271a2616340639496746174 box34500_13_gram57_run8_eq (box34500_13_gram57_run16_eq))

def box34500_13_gram57 : Tree 11 := .close 17 0x61a56593a1828271a261634063949674617460747621218061748043847176217140
private theorem box34500_13_gram57_checked : box34500_13_gram57.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram56_left = true :=
  Tree.checkToFrom_close_eq box34500_13_gram57_run (by decide +kernel)

private def box34500_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram56_right.bind (run row34500Orientation.signs 8 0x108381a2a2818271a2612180a1656574617480438072847176217140))).map Grid.toRows)
private def box34500_13_gram58_run0 : Option (Grid 11) := box34500_13_gram58_run0Rows.map Grid.ofRows
private theorem box34500_13_gram58_run0_eq : (box34500_13_gram56_right.bind (run row34500Orientation.signs 8 0x108381a2a2818271a2612180a1656574617480438072847176217140)) = box34500_13_gram58_run0 := by decide +kernel

private def box34500_13_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_13_gram58_run0.bind (run row34500Orientation.signs 6 0x108381a2a2818271a2612180))).map Grid.toRows)
private def box34500_13_gram58_run8 : Option (Grid 11) := box34500_13_gram58_run8Rows.map Grid.ofRows
private theorem box34500_13_gram58_run8_eq : (box34500_13_gram58_run0.bind (run row34500Orientation.signs 6 0x108381a2a2818271a2612180)) = box34500_13_gram58_run8 := by decide +kernel

private theorem box34500_13_gram58_run : box34500_13_gram56_right.bind (run row34500Orientation.signs 14 0x108381a2a2818271a2612180a1656574617480438072847176217140) = box34500_13_gram58_run8 :=
  run_from_eq row34500Orientation.signs 8 6 0x108381a2a2818271a2612180a1656574617480438072847176217140 box34500_13_gram58_run0_eq (box34500_13_gram58_run8_eq)

def box34500_13_gram58 : Tree 11 := .close 14 0x108381a2a2818271a2612180a1656574617480438072847176217140
private theorem box34500_13_gram58_checked : box34500_13_gram58.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram56_right = true :=
  Tree.checkToFrom_close_eq box34500_13_gram58_run (by decide +kernel)

def box34500_13_gram56 : Tree 11 := .split 9 0x218080438271804121408471427071407130 4 7 (-26946558760065) box34500_13_gram57 box34500_13_gram58
private theorem box34500_13_gram56_checked : box34500_13_gram56.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram52_right = true :=
  Tree.checkToFrom_split_eq box34500_13_gram56_run box34500_13_gram56_left_eq box34500_13_gram56_right_eq box34500_13_gram57_checked box34500_13_gram58_checked

def box34500_13_gram52 : Tree 11 := .split 2 0x92744270 0 7 (175480232555112) box34500_13_gram53 box34500_13_gram56
private theorem box34500_13_gram52_checked : box34500_13_gram52.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram38_right = true :=
  Tree.checkToFrom_split_eq box34500_13_gram52_run box34500_13_gram52_left_eq box34500_13_gram52_right_eq box34500_13_gram53_checked box34500_13_gram56_checked

def box34500_13_gram38 : Tree 11 := .split 1 0x7320 4 7 (-51702171059240) box34500_13_gram39 box34500_13_gram52
private theorem box34500_13_gram38_checked : box34500_13_gram38.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram30_right = true :=
  Tree.checkToFrom_split_eq box34500_13_gram38_run box34500_13_gram38_left_eq box34500_13_gram38_right_eq box34500_13_gram39_checked box34500_13_gram52_checked

def box34500_13_gram30 : Tree 11 := .split 0 0x0 0 7 (150724620255937) box34500_13_gram31 box34500_13_gram38
private theorem box34500_13_gram30_checked : box34500_13_gram30.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box34500_13_gram30_run box34500_13_gram30_left_eq box34500_13_gram30_right_eq box34500_13_gram31_checked box34500_13_gram38_checked

def box34500_13_gram10 : Tree 11 := .split 0 0x0 4 7 (-101213395657589) box34500_13_gram11 box34500_13_gram30
private theorem box34500_13_gram10_checked : box34500_13_gram10.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box34500_13_gram10_run box34500_13_gram10_left_eq box34500_13_gram10_right_eq box34500_13_gram11_checked box34500_13_gram30_checked

def box34500_13_gram0 : Tree 11 := .split 4 0xa165549391539043 0 7 (101213395657588) box34500_13_gram1 box34500_13_gram10
private theorem box34500_13_gram0_checked : box34500_13_gram0.checkToFrom row34500Orientation.signs (fun _ => false) box34500_13_start = true :=
  Tree.checkToFrom_split_eq box34500_13_gram0_run box34500_13_gram0_left_eq box34500_13_gram0_right_eq box34500_13_gram1_checked box34500_13_gram10_checked

def box34500_13 : CoherenceTree 11 := .box box34500_13_gram0

theorem box34500_13_checked : box34500_13.withAngles row34500Pattern row34500Orientation.signs row34500Cuts
    (fun _ _ => false) (199805979788291, 200235844854287) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row34500Pattern) (s := row34500Orientation.signs) (cuts := row34500Cuts)
    (finish := (fun _ _ => false)) (b := (199805979788291, 200235844854287)) (t := box34500_13_gram0)
    box34500_13_start_eq box34500_13_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
