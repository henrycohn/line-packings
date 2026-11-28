module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25292Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25292Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 25292 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box25292_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row25292Pattern row25292Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box25292_9_start : Option (Grid 12) := box25292_9_startRows.map Grid.ofRows
private theorem box25292_9_start_eq : (some (angleStart row25292Pattern row25292Cuts (207112806300908, 207482242207841))) = box25292_9_start := by decide +kernel

private def box25292_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_9_start.bind (run row25292Orientation.signs 16 0x2130321032712130321060747483807391539053904376813271876175312160))).map Grid.toRows)
private def box25292_9_gram0_run0 : Option (Grid 12) := box25292_9_gram0_run0Rows.map Grid.ofRows
private theorem box25292_9_gram0_run0_eq : (box25292_9_start.bind (run row25292Orientation.signs 16 0x2130321032712130321060747483807391539053904376813271876175312160)) = box25292_9_gram0_run0 := by decide +kernel

private theorem box25292_9_gram0_run : box25292_9_start.bind (run row25292Orientation.signs 16 0x2130321032712130321060747483807391539053904376813271876175312160) = box25292_9_gram0_run0 :=
  box25292_9_gram0_run0_eq

private def box25292_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_9_gram0_run0 0 0 0 9 (-53713336091496) false).map Grid.toRows)
private def box25292_9_gram0_left : Option (Grid 12) := box25292_9_gram0_leftRows.map Grid.ofRows
private theorem box25292_9_gram0_left_eq : splitChild? row25292Orientation.signs box25292_9_gram0_run0 0 0 0 9 (-53713336091496) false = box25292_9_gram0_left := by decide +kernel

private def box25292_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_9_gram0_run0 0 0 0 9 (-53713336091496) true).map Grid.toRows)
private def box25292_9_gram0_right : Option (Grid 12) := box25292_9_gram0_rightRows.map Grid.ofRows
private theorem box25292_9_gram0_right_eq : splitChild? row25292Orientation.signs box25292_9_gram0_run0 0 0 0 9 (-53713336091496) true = box25292_9_gram0_right := by decide +kernel

private def box25292_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_9_gram0_left.bind (run row25292Orientation.signs 19 0x6074826176212130321060822130321032712130321098643271923196409240914021303210))).map Grid.toRows)
private def box25292_9_gram1_run0 : Option (Grid 12) := box25292_9_gram1_run0Rows.map Grid.ofRows
private theorem box25292_9_gram1_run0_eq : (box25292_9_gram0_left.bind (run row25292Orientation.signs 19 0x6074826176212130321060822130321032712130321098643271923196409240914021303210)) = box25292_9_gram1_run0 := by decide +kernel

private theorem box25292_9_gram1_run : box25292_9_gram0_left.bind (run row25292Orientation.signs 19 0x6074826176212130321060822130321032712130321098643271923196409240914021303210) = box25292_9_gram1_run0 :=
  box25292_9_gram1_run0_eq

private def box25292_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_9_gram1_run0 0 0 0 9 (-96251661370773) false).map Grid.toRows)
private def box25292_9_gram1_left : Option (Grid 12) := box25292_9_gram1_leftRows.map Grid.ofRows
private theorem box25292_9_gram1_left_eq : splitChild? row25292Orientation.signs box25292_9_gram1_run0 0 0 0 9 (-96251661370773) false = box25292_9_gram1_left := by decide +kernel

private def box25292_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_9_gram1_run0 0 0 0 9 (-96251661370773) true).map Grid.toRows)
private def box25292_9_gram1_right : Option (Grid 12) := box25292_9_gram1_rightRows.map Grid.ofRows
private theorem box25292_9_gram1_right_eq : splitChild? row25292Orientation.signs box25292_9_gram1_run0 0 0 0 9 (-96251661370773) true = box25292_9_gram1_right := by decide +kernel

private def box25292_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_9_gram1_left.bind (run row25292Orientation.signs 8 0x97309720709290629761928096409830))).map Grid.toRows)
private def box25292_9_gram2_run0 : Option (Grid 12) := box25292_9_gram2_run0Rows.map Grid.ofRows
private theorem box25292_9_gram2_run0_eq : (box25292_9_gram1_left.bind (run row25292Orientation.signs 8 0x97309720709290629761928096409830)) = box25292_9_gram2_run0 := by decide +kernel

private theorem box25292_9_gram2_run : box25292_9_gram1_left.bind (run row25292Orientation.signs 8 0x97309720709290629761928096409830) = box25292_9_gram2_run0 :=
  box25292_9_gram2_run0_eq

def box25292_9_gram2 : Tree 12 := .close 8 0x97309720709290629761928096409830
private theorem box25292_9_gram2_checked : box25292_9_gram2.checkToFrom row25292Orientation.signs (fun _ => false) box25292_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box25292_9_gram2_run (by decide +kernel)

private def box25292_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_9_gram1_right.bind (run row25292Orientation.signs 2 0x42809340))).map Grid.toRows)
private def box25292_9_gram3_run0 : Option (Grid 12) := box25292_9_gram3_run0Rows.map Grid.ofRows
private theorem box25292_9_gram3_run0_eq : (box25292_9_gram1_right.bind (run row25292Orientation.signs 2 0x42809340)) = box25292_9_gram3_run0 := by decide +kernel

private theorem box25292_9_gram3_run : box25292_9_gram1_right.bind (run row25292Orientation.signs 2 0x42809340) = box25292_9_gram3_run0 :=
  box25292_9_gram3_run0_eq

private def box25292_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_9_gram3_run0 0 0 2 4 (-89308034905175) false).map Grid.toRows)
private def box25292_9_gram3_left : Option (Grid 12) := box25292_9_gram3_leftRows.map Grid.ofRows
private theorem box25292_9_gram3_left_eq : splitChild? row25292Orientation.signs box25292_9_gram3_run0 0 0 2 4 (-89308034905175) false = box25292_9_gram3_left := by decide +kernel

private def box25292_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_9_gram3_run0 0 0 2 4 (-89308034905175) true).map Grid.toRows)
private def box25292_9_gram3_right : Option (Grid 12) := box25292_9_gram3_rightRows.map Grid.ofRows
private theorem box25292_9_gram3_right_eq : splitChild? row25292Orientation.signs box25292_9_gram3_run0 0 0 2 4 (-89308034905175) true = box25292_9_gram3_right := by decide +kernel

private def box25292_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_9_gram3_left.bind (run row25292Orientation.signs 4 0x3271826121303240))).map Grid.toRows)
private def box25292_9_gram4_run0 : Option (Grid 12) := box25292_9_gram4_run0Rows.map Grid.ofRows
private theorem box25292_9_gram4_run0_eq : (box25292_9_gram3_left.bind (run row25292Orientation.signs 4 0x3271826121303240)) = box25292_9_gram4_run0 := by decide +kernel

private theorem box25292_9_gram4_run : box25292_9_gram3_left.bind (run row25292Orientation.signs 4 0x3271826121303240) = box25292_9_gram4_run0 :=
  box25292_9_gram4_run0_eq

private def box25292_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_9_gram4_run0 0 0 0 9 (-74982498731135) false).map Grid.toRows)
private def box25292_9_gram4_left : Option (Grid 12) := box25292_9_gram4_leftRows.map Grid.ofRows
private theorem box25292_9_gram4_left_eq : splitChild? row25292Orientation.signs box25292_9_gram4_run0 0 0 0 9 (-74982498731135) false = box25292_9_gram4_left := by decide +kernel

private def box25292_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_9_gram4_run0 0 0 0 9 (-74982498731135) true).map Grid.toRows)
private def box25292_9_gram4_right : Option (Grid 12) := box25292_9_gram4_rightRows.map Grid.ofRows
private theorem box25292_9_gram4_right_eq : splitChild? row25292Orientation.signs box25292_9_gram4_run0 0 0 0 9 (-74982498731135) true = box25292_9_gram4_right := by decide +kernel

private def box25292_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_9_gram4_left.bind (run row25292Orientation.signs 7 0x9320923132909280934091409830))).map Grid.toRows)
private def box25292_9_gram5_run0 : Option (Grid 12) := box25292_9_gram5_run0Rows.map Grid.ofRows
private theorem box25292_9_gram5_run0_eq : (box25292_9_gram4_left.bind (run row25292Orientation.signs 7 0x9320923132909280934091409830)) = box25292_9_gram5_run0 := by decide +kernel

private theorem box25292_9_gram5_run : box25292_9_gram4_left.bind (run row25292Orientation.signs 7 0x9320923132909280934091409830) = box25292_9_gram5_run0 :=
  box25292_9_gram5_run0_eq

def box25292_9_gram5 : Tree 12 := .close 7 0x9320923132909280934091409830
private theorem box25292_9_gram5_checked : box25292_9_gram5.checkToFrom row25292Orientation.signs (fun _ => false) box25292_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box25292_9_gram5_run (by decide +kernel)

private def box25292_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_9_gram4_right.bind (run row25292Orientation.signs 8 0x74b99720978370323290984093409230))).map Grid.toRows)
private def box25292_9_gram6_run0 : Option (Grid 12) := box25292_9_gram6_run0Rows.map Grid.ofRows
private theorem box25292_9_gram6_run0_eq : (box25292_9_gram4_right.bind (run row25292Orientation.signs 8 0x74b99720978370323290984093409230)) = box25292_9_gram6_run0 := by decide +kernel

private theorem box25292_9_gram6_run : box25292_9_gram4_right.bind (run row25292Orientation.signs 8 0x74b99720978370323290984093409230) = box25292_9_gram6_run0 :=
  box25292_9_gram6_run0_eq

def box25292_9_gram6 : Tree 12 := .close 8 0x74b99720978370323290984093409230
private theorem box25292_9_gram6_checked : box25292_9_gram6.checkToFrom row25292Orientation.signs (fun _ => false) box25292_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box25292_9_gram6_run (by decide +kernel)

def box25292_9_gram4 : Tree 12 := .split 4 0x3271826121303240 0 9 (-74982498731135) box25292_9_gram5 box25292_9_gram6
private theorem box25292_9_gram4_checked : box25292_9_gram4.checkToFrom row25292Orientation.signs (fun _ => false) box25292_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box25292_9_gram4_run box25292_9_gram4_left_eq box25292_9_gram4_right_eq box25292_9_gram5_checked box25292_9_gram6_checked

private def box25292_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_9_gram3_right.bind (run row25292Orientation.signs 2 0x82408420))).map Grid.toRows)
private def box25292_9_gram7_run0 : Option (Grid 12) := box25292_9_gram7_run0Rows.map Grid.ofRows
private theorem box25292_9_gram7_run0_eq : (box25292_9_gram3_right.bind (run row25292Orientation.signs 2 0x82408420)) = box25292_9_gram7_run0 := by decide +kernel

private theorem box25292_9_gram7_run : box25292_9_gram3_right.bind (run row25292Orientation.signs 2 0x82408420) = box25292_9_gram7_run0 :=
  box25292_9_gram7_run0_eq

def box25292_9_gram7 : Tree 12 := .close 2 0x82408420
private theorem box25292_9_gram7_checked : box25292_9_gram7.checkToFrom row25292Orientation.signs (fun _ => false) box25292_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box25292_9_gram7_run (by decide +kernel)

def box25292_9_gram3 : Tree 12 := .split 2 0x42809340 2 4 (-89308034905175) box25292_9_gram4 box25292_9_gram7
private theorem box25292_9_gram3_checked : box25292_9_gram3.checkToFrom row25292Orientation.signs (fun _ => false) box25292_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box25292_9_gram3_run box25292_9_gram3_left_eq box25292_9_gram3_right_eq box25292_9_gram4_checked box25292_9_gram7_checked

def box25292_9_gram1 : Tree 12 := .split 19 0x6074826176212130321060822130321032712130321098643271923196409240914021303210 0 9 (-96251661370773) box25292_9_gram2 box25292_9_gram3
private theorem box25292_9_gram1_checked : box25292_9_gram1.checkToFrom row25292Orientation.signs (fun _ => false) box25292_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box25292_9_gram1_run box25292_9_gram1_left_eq box25292_9_gram1_right_eq box25292_9_gram2_checked box25292_9_gram3_checked

private def box25292_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_9_gram0_right.bind (run row25292Orientation.signs 8 0x42808261213032103271913021303210))).map Grid.toRows)
private def box25292_9_gram8_run0 : Option (Grid 12) := box25292_9_gram8_run0Rows.map Grid.ofRows
private theorem box25292_9_gram8_run0_eq : (box25292_9_gram0_right.bind (run row25292Orientation.signs 8 0x42808261213032103271913021303210)) = box25292_9_gram8_run0 := by decide +kernel

private theorem box25292_9_gram8_run : box25292_9_gram0_right.bind (run row25292Orientation.signs 8 0x42808261213032103271913021303210) = box25292_9_gram8_run0 :=
  box25292_9_gram8_run0_eq

private def box25292_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_9_gram8_run0 0 0 0 9 (-11591691294202) false).map Grid.toRows)
private def box25292_9_gram8_left : Option (Grid 12) := box25292_9_gram8_leftRows.map Grid.ofRows
private theorem box25292_9_gram8_left_eq : splitChild? row25292Orientation.signs box25292_9_gram8_run0 0 0 0 9 (-11591691294202) false = box25292_9_gram8_left := by decide +kernel

private def box25292_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_9_gram8_run0 0 0 0 9 (-11591691294202) true).map Grid.toRows)
private def box25292_9_gram8_right : Option (Grid 12) := box25292_9_gram8_rightRows.map Grid.ofRows
private theorem box25292_9_gram8_right_eq : splitChild? row25292Orientation.signs box25292_9_gram8_run0 0 0 0 9 (-11591691294202) true = box25292_9_gram8_right := by decide +kernel

private theorem box25292_9_gram9_run : box25292_9_gram8_left.bind (run row25292Orientation.signs 0 0x0) = box25292_9_gram8_left :=
  run_from_zero row25292Orientation.signs 0 box25292_9_gram8_left

private def box25292_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_9_gram8_left 0 0 2 4 (-88663759210077) false).map Grid.toRows)
private def box25292_9_gram9_left : Option (Grid 12) := box25292_9_gram9_leftRows.map Grid.ofRows
private theorem box25292_9_gram9_left_eq : splitChild? row25292Orientation.signs box25292_9_gram8_left 0 0 2 4 (-88663759210077) false = box25292_9_gram9_left := by decide +kernel

private def box25292_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_9_gram8_left 0 0 2 4 (-88663759210077) true).map Grid.toRows)
private def box25292_9_gram9_right : Option (Grid 12) := box25292_9_gram9_rightRows.map Grid.ofRows
private theorem box25292_9_gram9_right_eq : splitChild? row25292Orientation.signs box25292_9_gram8_left 0 0 2 4 (-88663759210077) true = box25292_9_gram9_right := by decide +kernel

private def box25292_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_9_gram9_left.bind (run row25292Orientation.signs 5 0x607476212130b2743240))).map Grid.toRows)
private def box25292_9_gram10_run0 : Option (Grid 12) := box25292_9_gram10_run0Rows.map Grid.ofRows
private theorem box25292_9_gram10_run0_eq : (box25292_9_gram9_left.bind (run row25292Orientation.signs 5 0x607476212130b2743240)) = box25292_9_gram10_run0 := by decide +kernel

private theorem box25292_9_gram10_run : box25292_9_gram9_left.bind (run row25292Orientation.signs 5 0x607476212130b2743240) = box25292_9_gram10_run0 :=
  box25292_9_gram10_run0_eq

private def box25292_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_9_gram10_run0 0 0 0 9 (-32652513692849) false).map Grid.toRows)
private def box25292_9_gram10_left : Option (Grid 12) := box25292_9_gram10_leftRows.map Grid.ofRows
private theorem box25292_9_gram10_left_eq : splitChild? row25292Orientation.signs box25292_9_gram10_run0 0 0 0 9 (-32652513692849) false = box25292_9_gram10_left := by decide +kernel

private def box25292_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_9_gram10_run0 0 0 0 9 (-32652513692849) true).map Grid.toRows)
private def box25292_9_gram10_right : Option (Grid 12) := box25292_9_gram10_rightRows.map Grid.ofRows
private theorem box25292_9_gram10_right_eq : splitChild? row25292Orientation.signs box25292_9_gram10_run0 0 0 0 9 (-32652513692849) true = box25292_9_gram10_right := by decide +kernel

private def box25292_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_9_gram10_left.bind (run row25292Orientation.signs 16 0x74b9974174b97143974174b9974174b9974174b9974174838761619496409140))).map Grid.toRows)
private def box25292_9_gram11_run0 : Option (Grid 12) := box25292_9_gram11_run0Rows.map Grid.ofRows
private theorem box25292_9_gram11_run0_eq : (box25292_9_gram10_left.bind (run row25292Orientation.signs 16 0x74b9974174b97143974174b9974174b9974174b9974174838761619496409140)) = box25292_9_gram11_run0 := by decide +kernel

private theorem box25292_9_gram11_run : box25292_9_gram10_left.bind (run row25292Orientation.signs 16 0x74b9974174b97143974174b9974174b9974174b9974174838761619496409140) = box25292_9_gram11_run0 :=
  box25292_9_gram11_run0_eq

def box25292_9_gram11 : Tree 12 := .close 16 0x74b9974174b97143974174b9974174b9974174b9974174838761619496409140
private theorem box25292_9_gram11_checked : box25292_9_gram11.checkToFrom row25292Orientation.signs (fun _ => false) box25292_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box25292_9_gram11_run (by decide +kernel)

private def box25292_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_9_gram10_right.bind (run row25292Orientation.signs 32 0x60747483704387617621619474838761964042766194607474837043876176219640619460747483876176219640619460747483704387617621964061946074748387617621549096405210619460745093704353415041549096405093549193409140))).map Grid.toRows)
private def box25292_9_gram12_run0 : Option (Grid 12) := box25292_9_gram12_run0Rows.map Grid.ofRows
private theorem box25292_9_gram12_run0_eq : (box25292_9_gram10_right.bind (run row25292Orientation.signs 32 0x60747483704387617621619474838761964042766194607474837043876176219640619460747483876176219640619460747483704387617621964061946074748387617621549096405210619460745093704353415041549096405093549193409140)) = box25292_9_gram12_run0 := by decide +kernel

private def box25292_9_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_9_gram12_run0.bind (run row25292Orientation.signs 18 0x607474837043876176216194748387619640427661946074748370438761762196406194))).map Grid.toRows)
private def box25292_9_gram12_run32 : Option (Grid 12) := box25292_9_gram12_run32Rows.map Grid.ofRows
private theorem box25292_9_gram12_run32_eq : (box25292_9_gram12_run0.bind (run row25292Orientation.signs 18 0x607474837043876176216194748387619640427661946074748370438761762196406194)) = box25292_9_gram12_run32 := by decide +kernel

private theorem box25292_9_gram12_run : box25292_9_gram10_right.bind (run row25292Orientation.signs 50 0x60747483704387617621619474838761964042766194607474837043876176219640619460747483876176219640619460747483704387617621964061946074748387617621549096405210619460745093704353415041549096405093549193409140) = box25292_9_gram12_run32 :=
  run_from_eq row25292Orientation.signs 32 18 0x60747483704387617621619474838761964042766194607474837043876176219640619460747483876176219640619460747483704387617621964061946074748387617621549096405210619460745093704353415041549096405093549193409140 box25292_9_gram12_run0_eq (box25292_9_gram12_run32_eq)

private def box25292_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_9_gram12_run32 0 0 2 4 (-108939384463147) false).map Grid.toRows)
private def box25292_9_gram12_left : Option (Grid 12) := box25292_9_gram12_leftRows.map Grid.ofRows
private theorem box25292_9_gram12_left_eq : splitChild? row25292Orientation.signs box25292_9_gram12_run32 0 0 2 4 (-108939384463147) false = box25292_9_gram12_left := by decide +kernel

private def box25292_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_9_gram12_run32 0 0 2 4 (-108939384463147) true).map Grid.toRows)
private def box25292_9_gram12_right : Option (Grid 12) := box25292_9_gram12_rightRows.map Grid.ofRows
private theorem box25292_9_gram12_right_eq : splitChild? row25292Orientation.signs box25292_9_gram12_run32 0 0 2 4 (-108939384463147) true = box25292_9_gram12_right := by decide +kernel

private def box25292_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_9_gram12_left.bind (run row25292Orientation.signs 23 0x50b45094b574b074704354717541b49075b974b997b4b074b054b542b4909740b2745274b472b072746270427541))).map Grid.toRows)
private def box25292_9_gram13_run0 : Option (Grid 12) := box25292_9_gram13_run0Rows.map Grid.ofRows
private theorem box25292_9_gram13_run0_eq : (box25292_9_gram12_left.bind (run row25292Orientation.signs 23 0x50b45094b574b074704354717541b49075b974b997b4b074b054b542b4909740b2745274b472b072746270427541)) = box25292_9_gram13_run0 := by decide +kernel

private theorem box25292_9_gram13_run : box25292_9_gram12_left.bind (run row25292Orientation.signs 23 0x50b45094b574b074704354717541b49075b974b997b4b074b054b542b4909740b2745274b472b072746270427541) = box25292_9_gram13_run0 :=
  box25292_9_gram13_run0_eq

def box25292_9_gram13 : Tree 12 := .close 23 0x50b45094b574b074704354717541b49075b974b997b4b074b054b542b4909740b2745274b472b072746270427541
private theorem box25292_9_gram13_checked : box25292_9_gram13.checkToFrom row25292Orientation.signs (fun _ => false) box25292_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box25292_9_gram13_run (by decide +kernel)

private def box25292_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_9_gram12_right.bind (run row25292Orientation.signs 16 0xb176b195b6946194b674b5427621b49096405230b472b0726042703232402140))).map Grid.toRows)
private def box25292_9_gram14_run0 : Option (Grid 12) := box25292_9_gram14_run0Rows.map Grid.ofRows
private theorem box25292_9_gram14_run0_eq : (box25292_9_gram12_right.bind (run row25292Orientation.signs 16 0xb176b195b6946194b674b5427621b49096405230b472b0726042703232402140)) = box25292_9_gram14_run0 := by decide +kernel

private theorem box25292_9_gram14_run : box25292_9_gram12_right.bind (run row25292Orientation.signs 16 0xb176b195b6946194b674b5427621b49096405230b472b0726042703232402140) = box25292_9_gram14_run0 :=
  box25292_9_gram14_run0_eq

def box25292_9_gram14 : Tree 12 := .close 16 0xb176b195b6946194b674b5427621b49096405230b472b0726042703232402140
private theorem box25292_9_gram14_checked : box25292_9_gram14.checkToFrom row25292Orientation.signs (fun _ => false) box25292_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box25292_9_gram14_run (by decide +kernel)

def box25292_9_gram12 : Tree 12 := .split 50 0x60747483704387617621619474838761964042766194607474837043876176219640619460747483876176219640619460747483704387617621964061946074748387617621549096405210619460745093704353415041549096405093549193409140 2 4 (-108939384463147) box25292_9_gram13 box25292_9_gram14
private theorem box25292_9_gram12_checked : box25292_9_gram12.checkToFrom row25292Orientation.signs (fun _ => false) box25292_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box25292_9_gram12_run box25292_9_gram12_left_eq box25292_9_gram12_right_eq box25292_9_gram13_checked box25292_9_gram14_checked

def box25292_9_gram10 : Tree 12 := .split 5 0x607476212130b2743240 0 9 (-32652513692849) box25292_9_gram11 box25292_9_gram12
private theorem box25292_9_gram10_checked : box25292_9_gram10.checkToFrom row25292Orientation.signs (fun _ => false) box25292_9_gram9_left = true :=
  Tree.checkToFrom_split_eq box25292_9_gram10_run box25292_9_gram10_left_eq box25292_9_gram10_right_eq box25292_9_gram11_checked box25292_9_gram12_checked

private def box25292_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_9_gram9_right.bind (run row25292Orientation.signs 2 0x82408420))).map Grid.toRows)
private def box25292_9_gram15_run0 : Option (Grid 12) := box25292_9_gram15_run0Rows.map Grid.ofRows
private theorem box25292_9_gram15_run0_eq : (box25292_9_gram9_right.bind (run row25292Orientation.signs 2 0x82408420)) = box25292_9_gram15_run0 := by decide +kernel

private theorem box25292_9_gram15_run : box25292_9_gram9_right.bind (run row25292Orientation.signs 2 0x82408420) = box25292_9_gram15_run0 :=
  box25292_9_gram15_run0_eq

def box25292_9_gram15 : Tree 12 := .close 2 0x82408420
private theorem box25292_9_gram15_checked : box25292_9_gram15.checkToFrom row25292Orientation.signs (fun _ => false) box25292_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box25292_9_gram15_run (by decide +kernel)

def box25292_9_gram9 : Tree 12 := .split 0 0x0 2 4 (-88663759210077) box25292_9_gram10 box25292_9_gram15
private theorem box25292_9_gram9_checked : box25292_9_gram9.checkToFrom row25292Orientation.signs (fun _ => false) box25292_9_gram8_left = true :=
  Tree.checkToFrom_split_eq box25292_9_gram9_run box25292_9_gram9_left_eq box25292_9_gram9_right_eq box25292_9_gram10_checked box25292_9_gram15_checked

private def box25292_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_9_gram8_right.bind (run row25292Orientation.signs 4 0x5041549354919140))).map Grid.toRows)
private def box25292_9_gram16_run0 : Option (Grid 12) := box25292_9_gram16_run0Rows.map Grid.ofRows
private theorem box25292_9_gram16_run0_eq : (box25292_9_gram8_right.bind (run row25292Orientation.signs 4 0x5041549354919140)) = box25292_9_gram16_run0 := by decide +kernel

private theorem box25292_9_gram16_run : box25292_9_gram8_right.bind (run row25292Orientation.signs 4 0x5041549354919140) = box25292_9_gram16_run0 :=
  box25292_9_gram16_run0_eq

private def box25292_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_9_gram16_run0 0 0 2 4 (-88663759210077) false).map Grid.toRows)
private def box25292_9_gram16_left : Option (Grid 12) := box25292_9_gram16_leftRows.map Grid.ofRows
private theorem box25292_9_gram16_left_eq : splitChild? row25292Orientation.signs box25292_9_gram16_run0 0 0 2 4 (-88663759210077) false = box25292_9_gram16_left := by decide +kernel

private def box25292_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_9_gram16_run0 0 0 2 4 (-88663759210077) true).map Grid.toRows)
private def box25292_9_gram16_right : Option (Grid 12) := box25292_9_gram16_rightRows.map Grid.ofRows
private theorem box25292_9_gram16_right_eq : splitChild? row25292Orientation.signs box25292_9_gram16_run0 0 0 2 4 (-88663759210077) true = box25292_9_gram16_right := by decide +kernel

private def box25292_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_9_gram16_left.bind (run row25292Orientation.signs 1 0xb274))).map Grid.toRows)
private def box25292_9_gram17_run0 : Option (Grid 12) := box25292_9_gram17_run0Rows.map Grid.ofRows
private theorem box25292_9_gram17_run0_eq : (box25292_9_gram16_left.bind (run row25292Orientation.signs 1 0xb274)) = box25292_9_gram17_run0 := by decide +kernel

private theorem box25292_9_gram17_run : box25292_9_gram16_left.bind (run row25292Orientation.signs 1 0xb274) = box25292_9_gram17_run0 :=
  box25292_9_gram17_run0_eq

private def box25292_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_9_gram17_run0 0 0 0 9 (9469131104445) false).map Grid.toRows)
private def box25292_9_gram17_left : Option (Grid 12) := box25292_9_gram17_leftRows.map Grid.ofRows
private theorem box25292_9_gram17_left_eq : splitChild? row25292Orientation.signs box25292_9_gram17_run0 0 0 0 9 (9469131104445) false = box25292_9_gram17_left := by decide +kernel

private def box25292_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_9_gram17_run0 0 0 0 9 (9469131104445) true).map Grid.toRows)
private def box25292_9_gram17_right : Option (Grid 12) := box25292_9_gram17_rightRows.map Grid.ofRows
private theorem box25292_9_gram17_right_eq : splitChild? row25292Orientation.signs box25292_9_gram17_run0 0 0 0 9 (9469131104445) true = box25292_9_gram17_right := by decide +kernel

private def box25292_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_9_gram17_left.bind (run row25292Orientation.signs 9 0xa081504154909730a185b093509393409140))).map Grid.toRows)
private def box25292_9_gram18_run0 : Option (Grid 12) := box25292_9_gram18_run0Rows.map Grid.ofRows
private theorem box25292_9_gram18_run0_eq : (box25292_9_gram17_left.bind (run row25292Orientation.signs 9 0xa081504154909730a185b093509393409140)) = box25292_9_gram18_run0 := by decide +kernel

private theorem box25292_9_gram18_run : box25292_9_gram17_left.bind (run row25292Orientation.signs 9 0xa081504154909730a185b093509393409140) = box25292_9_gram18_run0 :=
  box25292_9_gram18_run0_eq

private def box25292_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_9_gram18_run0 0 0 2 4 (-109059557402060) false).map Grid.toRows)
private def box25292_9_gram18_left : Option (Grid 12) := box25292_9_gram18_leftRows.map Grid.ofRows
private theorem box25292_9_gram18_left_eq : splitChild? row25292Orientation.signs box25292_9_gram18_run0 0 0 2 4 (-109059557402060) false = box25292_9_gram18_left := by decide +kernel

private def box25292_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_9_gram18_run0 0 0 2 4 (-109059557402060) true).map Grid.toRows)
private def box25292_9_gram18_right : Option (Grid 12) := box25292_9_gram18_rightRows.map Grid.ofRows
private theorem box25292_9_gram18_right_eq : splitChild? row25292Orientation.signs box25292_9_gram18_run0 0 0 2 4 (-109059557402060) true = box25292_9_gram18_right := by decide +kernel

private def box25292_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_9_gram18_left.bind (run row25292Orientation.signs 16 0xb195b174b590b490b540b176b194b674b0747621b490b497b072746270429741))).map Grid.toRows)
private def box25292_9_gram19_run0 : Option (Grid 12) := box25292_9_gram19_run0Rows.map Grid.ofRows
private theorem box25292_9_gram19_run0_eq : (box25292_9_gram18_left.bind (run row25292Orientation.signs 16 0xb195b174b590b490b540b176b194b674b0747621b490b497b072746270429741)) = box25292_9_gram19_run0 := by decide +kernel

private theorem box25292_9_gram19_run : box25292_9_gram18_left.bind (run row25292Orientation.signs 16 0xb195b174b590b490b540b176b194b674b0747621b490b497b072746270429741) = box25292_9_gram19_run0 :=
  box25292_9_gram19_run0_eq

def box25292_9_gram19 : Tree 12 := .close 16 0xb195b174b590b490b540b176b194b674b0747621b490b497b072746270429741
private theorem box25292_9_gram19_checked : box25292_9_gram19.checkToFrom row25292Orientation.signs (fun _ => false) box25292_9_gram18_left = true :=
  Tree.checkToFrom_close_eq box25292_9_gram19_run (by decide +kernel)

private def box25292_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_9_gram18_right.bind (run row25292Orientation.signs 30 0xb1a8b176a195b674b174617474838132713287217621b890b490a9809840213084203210b49761747483b07280428132703282318721762132402140))).map Grid.toRows)
private def box25292_9_gram20_run0 : Option (Grid 12) := box25292_9_gram20_run0Rows.map Grid.ofRows
private theorem box25292_9_gram20_run0_eq : (box25292_9_gram18_right.bind (run row25292Orientation.signs 30 0xb1a8b176a195b674b174617474838132713287217621b890b490a9809840213084203210b49761747483b07280428132703282318721762132402140)) = box25292_9_gram20_run0 := by decide +kernel

private theorem box25292_9_gram20_run : box25292_9_gram18_right.bind (run row25292Orientation.signs 30 0xb1a8b176a195b674b174617474838132713287217621b890b490a9809840213084203210b49761747483b07280428132703282318721762132402140) = box25292_9_gram20_run0 :=
  box25292_9_gram20_run0_eq

def box25292_9_gram20 : Tree 12 := .close 30 0xb1a8b176a195b674b174617474838132713287217621b890b490a9809840213084203210b49761747483b07280428132703282318721762132402140
private theorem box25292_9_gram20_checked : box25292_9_gram20.checkToFrom row25292Orientation.signs (fun _ => false) box25292_9_gram18_right = true :=
  Tree.checkToFrom_close_eq box25292_9_gram20_run (by decide +kernel)

def box25292_9_gram18 : Tree 12 := .split 9 0xa081504154909730a185b093509393409140 2 4 (-109059557402060) box25292_9_gram19 box25292_9_gram20
private theorem box25292_9_gram18_checked : box25292_9_gram18.checkToFrom row25292Orientation.signs (fun _ => false) box25292_9_gram17_left = true :=
  Tree.checkToFrom_split_eq box25292_9_gram18_run box25292_9_gram18_left_eq box25292_9_gram18_right_eq box25292_9_gram19_checked box25292_9_gram20_checked

private def box25292_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_9_gram17_right.bind (run row25292Orientation.signs 26 0xa951a980a18098a5a19585a1a081a9518510a1955041a980a081a951a051a1855493509385438510531050935491984093409140))).map Grid.toRows)
private def box25292_9_gram21_run0 : Option (Grid 12) := box25292_9_gram21_run0Rows.map Grid.ofRows
private theorem box25292_9_gram21_run0_eq : (box25292_9_gram17_right.bind (run row25292Orientation.signs 26 0xa951a980a18098a5a19585a1a081a9518510a1955041a980a081a951a051a1855493509385438510531050935491984093409140)) = box25292_9_gram21_run0 := by decide +kernel

private theorem box25292_9_gram21_run : box25292_9_gram17_right.bind (run row25292Orientation.signs 26 0xa951a980a18098a5a19585a1a081a9518510a1955041a980a081a951a051a1855493509385438510531050935491984093409140) = box25292_9_gram21_run0 :=
  box25292_9_gram21_run0_eq

def box25292_9_gram21 : Tree 12 := .close 26 0xa951a980a18098a5a19585a1a081a9518510a1955041a980a081a951a051a1855493509385438510531050935491984093409140
private theorem box25292_9_gram21_checked : box25292_9_gram21.checkToFrom row25292Orientation.signs (fun _ => false) box25292_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box25292_9_gram21_run (by decide +kernel)

def box25292_9_gram17 : Tree 12 := .split 1 0xb274 0 9 (9469131104445) box25292_9_gram18 box25292_9_gram21
private theorem box25292_9_gram17_checked : box25292_9_gram17.checkToFrom row25292Orientation.signs (fun _ => false) box25292_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box25292_9_gram17_run box25292_9_gram17_left_eq box25292_9_gram17_right_eq box25292_9_gram18_checked box25292_9_gram21_checked

private def box25292_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_9_gram16_right.bind (run row25292Orientation.signs 2 0x82408420))).map Grid.toRows)
private def box25292_9_gram22_run0 : Option (Grid 12) := box25292_9_gram22_run0Rows.map Grid.ofRows
private theorem box25292_9_gram22_run0_eq : (box25292_9_gram16_right.bind (run row25292Orientation.signs 2 0x82408420)) = box25292_9_gram22_run0 := by decide +kernel

private theorem box25292_9_gram22_run : box25292_9_gram16_right.bind (run row25292Orientation.signs 2 0x82408420) = box25292_9_gram22_run0 :=
  box25292_9_gram22_run0_eq

def box25292_9_gram22 : Tree 12 := .close 2 0x82408420
private theorem box25292_9_gram22_checked : box25292_9_gram22.checkToFrom row25292Orientation.signs (fun _ => false) box25292_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box25292_9_gram22_run (by decide +kernel)

def box25292_9_gram16 : Tree 12 := .split 4 0x5041549354919140 2 4 (-88663759210077) box25292_9_gram17 box25292_9_gram22
private theorem box25292_9_gram16_checked : box25292_9_gram16.checkToFrom row25292Orientation.signs (fun _ => false) box25292_9_gram8_right = true :=
  Tree.checkToFrom_split_eq box25292_9_gram16_run box25292_9_gram16_left_eq box25292_9_gram16_right_eq box25292_9_gram17_checked box25292_9_gram22_checked

def box25292_9_gram8 : Tree 12 := .split 8 0x42808261213032103271913021303210 0 9 (-11591691294202) box25292_9_gram9 box25292_9_gram16
private theorem box25292_9_gram8_checked : box25292_9_gram8.checkToFrom row25292Orientation.signs (fun _ => false) box25292_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box25292_9_gram8_run box25292_9_gram8_left_eq box25292_9_gram8_right_eq box25292_9_gram9_checked box25292_9_gram16_checked

def box25292_9_gram0 : Tree 12 := .split 16 0x2130321032712130321060747483807391539053904376813271876175312160 0 9 (-53713336091496) box25292_9_gram1 box25292_9_gram8
private theorem box25292_9_gram0_checked : box25292_9_gram0.checkToFrom row25292Orientation.signs (fun _ => false) box25292_9_start = true :=
  Tree.checkToFrom_split_eq box25292_9_gram0_run box25292_9_gram0_left_eq box25292_9_gram0_right_eq box25292_9_gram1_checked box25292_9_gram8_checked

def box25292_9 : CoherenceTree 12 := .box box25292_9_gram0

theorem box25292_9_checked : box25292_9.withAngles row25292Pattern row25292Orientation.signs row25292Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row25292Pattern) (s := row25292Orientation.signs) (cuts := row25292Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box25292_9_gram0)
    box25292_9_start_eq box25292_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
