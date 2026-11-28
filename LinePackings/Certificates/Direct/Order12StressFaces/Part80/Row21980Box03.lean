module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21980 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21980_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21980Pattern row21980Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box21980_3_start : Option (Grid 12) := box21980_3_startRows.map Grid.ofRows
private theorem box21980_3_start_eq : (some (angleStart row21980Pattern row21980Cuts (206004498580110, 206373934487043))) = box21980_3_start := by decide +kernel

private def box21980_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_3_start.bind (run row21980Orientation.signs 4 0x7385618574909460))).map Grid.toRows)
private def box21980_3_gram0_run0 : Option (Grid 12) := box21980_3_gram0_run0Rows.map Grid.ofRows
private theorem box21980_3_gram0_run0_eq : (box21980_3_start.bind (run row21980Orientation.signs 4 0x7385618574909460)) = box21980_3_gram0_run0 := by decide +kernel

private theorem box21980_3_gram0_run : box21980_3_start.bind (run row21980Orientation.signs 4 0x7385618574909460) = box21980_3_gram0_run0 :=
  box21980_3_gram0_run0_eq

private def box21980_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_3_gram0_run0 0 0 1 6 (-98545995954431) false).map Grid.toRows)
private def box21980_3_gram0_left : Option (Grid 12) := box21980_3_gram0_leftRows.map Grid.ofRows
private theorem box21980_3_gram0_left_eq : splitChild? row21980Orientation.signs box21980_3_gram0_run0 0 0 1 6 (-98545995954431) false = box21980_3_gram0_left := by decide +kernel

private def box21980_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_3_gram0_run0 0 0 1 6 (-98545995954431) true).map Grid.toRows)
private def box21980_3_gram0_right : Option (Grid 12) := box21980_3_gram0_rightRows.map Grid.ofRows
private theorem box21980_3_gram0_right_eq : splitChild? row21980Orientation.signs box21980_3_gram0_run0 0 0 1 6 (-98545995954431) true = box21980_3_gram0_right := by decide +kernel

private def box21980_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_3_gram0_left.bind (run row21980Orientation.signs 8 0x21532130321021532130321021303210))).map Grid.toRows)
private def box21980_3_gram1_run0 : Option (Grid 12) := box21980_3_gram1_run0Rows.map Grid.ofRows
private theorem box21980_3_gram1_run0_eq : (box21980_3_gram0_left.bind (run row21980Orientation.signs 8 0x21532130321021532130321021303210)) = box21980_3_gram1_run0 := by decide +kernel

private theorem box21980_3_gram1_run : box21980_3_gram0_left.bind (run row21980Orientation.signs 8 0x21532130321021532130321021303210) = box21980_3_gram1_run0 :=
  box21980_3_gram1_run0_eq

private def box21980_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_3_gram1_run0 0 0 1 6 (-137786939888658) false).map Grid.toRows)
private def box21980_3_gram1_left : Option (Grid 12) := box21980_3_gram1_leftRows.map Grid.ofRows
private theorem box21980_3_gram1_left_eq : splitChild? row21980Orientation.signs box21980_3_gram1_run0 0 0 1 6 (-137786939888658) false = box21980_3_gram1_left := by decide +kernel

private def box21980_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_3_gram1_run0 0 0 1 6 (-137786939888658) true).map Grid.toRows)
private def box21980_3_gram1_right : Option (Grid 12) := box21980_3_gram1_rightRows.map Grid.ofRows
private theorem box21980_3_gram1_right_eq : splitChild? row21980Orientation.signs box21980_3_gram1_run0 0 0 1 6 (-137786939888658) true = box21980_3_gram1_right := by decide +kernel

private def box21980_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_3_gram1_left.bind (run row21980Orientation.signs 17 0xa16461535362a652653163b9b352b6413210b1a5b265a165a164216465816351b641))).map Grid.toRows)
private def box21980_3_gram2_run0 : Option (Grid 12) := box21980_3_gram2_run0Rows.map Grid.ofRows
private theorem box21980_3_gram2_run0_eq : (box21980_3_gram1_left.bind (run row21980Orientation.signs 17 0xa16461535362a652653163b9b352b6413210b1a5b265a165a164216465816351b641)) = box21980_3_gram2_run0 := by decide +kernel

private theorem box21980_3_gram2_run : box21980_3_gram1_left.bind (run row21980Orientation.signs 17 0xa16461535362a652653163b9b352b6413210b1a5b265a165a164216465816351b641) = box21980_3_gram2_run0 :=
  box21980_3_gram2_run0_eq

def box21980_3_gram2 : Tree 12 := .close 17 0xa16461535362a652653163b9b352b6413210b1a5b265a165a164216465816351b641
private theorem box21980_3_gram2_checked : box21980_3_gram2.checkToFrom row21980Orientation.signs (fun _ => false) box21980_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box21980_3_gram2_run (by decide +kernel)

private def box21980_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_3_gram1_right.bind (run row21980Orientation.signs 1 0xb641))).map Grid.toRows)
private def box21980_3_gram3_run0 : Option (Grid 12) := box21980_3_gram3_run0Rows.map Grid.ofRows
private theorem box21980_3_gram3_run0_eq : (box21980_3_gram1_right.bind (run row21980Orientation.signs 1 0xb641)) = box21980_3_gram3_run0 := by decide +kernel

private theorem box21980_3_gram3_run : box21980_3_gram1_right.bind (run row21980Orientation.signs 1 0xb641) = box21980_3_gram3_run0 :=
  box21980_3_gram3_run0_eq

private def box21980_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_3_gram3_run0 0 0 1 2 (81195570112094) false).map Grid.toRows)
private def box21980_3_gram3_left : Option (Grid 12) := box21980_3_gram3_leftRows.map Grid.ofRows
private theorem box21980_3_gram3_left_eq : splitChild? row21980Orientation.signs box21980_3_gram3_run0 0 0 1 2 (81195570112094) false = box21980_3_gram3_left := by decide +kernel

private def box21980_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_3_gram3_run0 0 0 1 2 (81195570112094) true).map Grid.toRows)
private def box21980_3_gram3_right : Option (Grid 12) := box21980_3_gram3_rightRows.map Grid.ofRows
private theorem box21980_3_gram3_right_eq : splitChild? row21980Orientation.signs box21980_3_gram3_run0 0 0 1 2 (81195570112094) true = box21980_3_gram3_right := by decide +kernel

private def box21980_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_3_gram3_left.bind (run row21980Orientation.signs 12 0x7263736263b96372b352b251b6413210b1a521a5a152a142))).map Grid.toRows)
private def box21980_3_gram4_run0 : Option (Grid 12) := box21980_3_gram4_run0Rows.map Grid.ofRows
private theorem box21980_3_gram4_run0_eq : (box21980_3_gram3_left.bind (run row21980Orientation.signs 12 0x7263736263b96372b352b251b6413210b1a521a5a152a142)) = box21980_3_gram4_run0 := by decide +kernel

private theorem box21980_3_gram4_run : box21980_3_gram3_left.bind (run row21980Orientation.signs 12 0x7263736263b96372b352b251b6413210b1a521a5a152a142) = box21980_3_gram4_run0 :=
  box21980_3_gram4_run0_eq

def box21980_3_gram4 : Tree 12 := .close 12 0x7263736263b96372b352b251b6413210b1a521a5a152a142
private theorem box21980_3_gram4_checked : box21980_3_gram4.checkToFrom row21980Orientation.signs (fun _ => false) box21980_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box21980_3_gram4_run (by decide +kernel)

private def box21980_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_3_gram3_right.bind (run row21980Orientation.signs 32 0xa2838273a3827362a342436063b9827363727362b352b640b240321063b9b094b3524051b2415421502194b021303210b096b052b24154314321502121303210))).map Grid.toRows)
private def box21980_3_gram5_run0 : Option (Grid 12) := box21980_3_gram5_run0Rows.map Grid.ofRows
private theorem box21980_3_gram5_run0_eq : (box21980_3_gram3_right.bind (run row21980Orientation.signs 32 0xa2838273a3827362a342436063b9827363727362b352b640b240321063b9b094b3524051b2415421502194b021303210b096b052b24154314321502121303210)) = box21980_3_gram5_run0 := by decide +kernel

private theorem box21980_3_gram5_run : box21980_3_gram3_right.bind (run row21980Orientation.signs 32 0xa2838273a3827362a342436063b9827363727362b352b640b240321063b9b094b3524051b2415421502194b021303210b096b052b24154314321502121303210) = box21980_3_gram5_run0 :=
  box21980_3_gram5_run0_eq

def box21980_3_gram5 : Tree 12 := .close 32 0xa2838273a3827362a342436063b9827363727362b352b640b240321063b9b094b3524051b2415421502194b021303210b096b052b24154314321502121303210
private theorem box21980_3_gram5_checked : box21980_3_gram5.checkToFrom row21980Orientation.signs (fun _ => false) box21980_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box21980_3_gram5_run (by decide +kernel)

def box21980_3_gram3 : Tree 12 := .split 1 0xb641 1 2 (81195570112094) box21980_3_gram4 box21980_3_gram5
private theorem box21980_3_gram3_checked : box21980_3_gram3.checkToFrom row21980Orientation.signs (fun _ => false) box21980_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box21980_3_gram3_run box21980_3_gram3_left_eq box21980_3_gram3_right_eq box21980_3_gram4_checked box21980_3_gram5_checked

def box21980_3_gram1 : Tree 12 := .split 8 0x21532130321021532130321021303210 1 6 (-137786939888658) box21980_3_gram2 box21980_3_gram3
private theorem box21980_3_gram1_checked : box21980_3_gram1.checkToFrom row21980Orientation.signs (fun _ => false) box21980_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box21980_3_gram1_run box21980_3_gram1_left_eq box21980_3_gram1_right_eq box21980_3_gram2_checked box21980_3_gram3_checked

private def box21980_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_3_gram0_right.bind (run row21980Orientation.signs 14 0x21303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box21980_3_gram6_run0 : Option (Grid 12) := box21980_3_gram6_run0Rows.map Grid.ofRows
private theorem box21980_3_gram6_run0_eq : (box21980_3_gram0_right.bind (run row21980Orientation.signs 14 0x21303210215321303210215321303210215321303210215321303210)) = box21980_3_gram6_run0 := by decide +kernel

private theorem box21980_3_gram6_run : box21980_3_gram0_right.bind (run row21980Orientation.signs 14 0x21303210215321303210215321303210215321303210215321303210) = box21980_3_gram6_run0 :=
  box21980_3_gram6_run0_eq

private def box21980_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_3_gram6_run0 0 0 1 6 (-59305052020205) false).map Grid.toRows)
private def box21980_3_gram6_left : Option (Grid 12) := box21980_3_gram6_leftRows.map Grid.ofRows
private theorem box21980_3_gram6_left_eq : splitChild? row21980Orientation.signs box21980_3_gram6_run0 0 0 1 6 (-59305052020205) false = box21980_3_gram6_left := by decide +kernel

private def box21980_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_3_gram6_run0 0 0 1 6 (-59305052020205) true).map Grid.toRows)
private def box21980_3_gram6_right : Option (Grid 12) := box21980_3_gram6_rightRows.map Grid.ofRows
private theorem box21980_3_gram6_right_eq : splitChild? row21980Orientation.signs box21980_3_gram6_run0 0 0 1 6 (-59305052020205) true = box21980_3_gram6_right := by decide +kernel

private def box21980_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_3_gram6_left.bind (run row21980Orientation.signs 3 0x716443616310))).map Grid.toRows)
private def box21980_3_gram7_run0 : Option (Grid 12) := box21980_3_gram7_run0Rows.map Grid.ofRows
private theorem box21980_3_gram7_run0_eq : (box21980_3_gram6_left.bind (run row21980Orientation.signs 3 0x716443616310)) = box21980_3_gram7_run0 := by decide +kernel

private theorem box21980_3_gram7_run : box21980_3_gram6_left.bind (run row21980Orientation.signs 3 0x716443616310) = box21980_3_gram7_run0 :=
  box21980_3_gram7_run0_eq

private def box21980_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_3_gram7_run0 0 0 1 2 (81195570112094) false).map Grid.toRows)
private def box21980_3_gram7_left : Option (Grid 12) := box21980_3_gram7_leftRows.map Grid.ofRows
private theorem box21980_3_gram7_left_eq : splitChild? row21980Orientation.signs box21980_3_gram7_run0 0 0 1 2 (81195570112094) false = box21980_3_gram7_left := by decide +kernel

private def box21980_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_3_gram7_run0 0 0 1 2 (81195570112094) true).map Grid.toRows)
private def box21980_3_gram7_right : Option (Grid 12) := box21980_3_gram7_rightRows.map Grid.ofRows
private theorem box21980_3_gram7_right_eq : splitChild? row21980Orientation.signs box21980_3_gram7_run0 0 0 1 2 (81195570112094) true = box21980_3_gram7_right := by decide +kernel

private def box21980_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_3_gram7_left.bind (run row21980Orientation.signs 3 0x716271327120))).map Grid.toRows)
private def box21980_3_gram8_run0 : Option (Grid 12) := box21980_3_gram8_run0Rows.map Grid.ofRows
private theorem box21980_3_gram8_run0_eq : (box21980_3_gram7_left.bind (run row21980Orientation.signs 3 0x716271327120)) = box21980_3_gram8_run0 := by decide +kernel

private theorem box21980_3_gram8_run : box21980_3_gram7_left.bind (run row21980Orientation.signs 3 0x716271327120) = box21980_3_gram8_run0 :=
  box21980_3_gram8_run0_eq

def box21980_3_gram8 : Tree 12 := .close 3 0x716271327120
private theorem box21980_3_gram8_checked : box21980_3_gram8.checkToFrom row21980Orientation.signs (fun _ => false) box21980_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box21980_3_gram8_run (by decide +kernel)

private def box21980_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_3_gram7_right.bind (run row21980Orientation.signs 32 0x431043b940b9b3969043b352b061432194b0b6909460b6402130321063b9b096b1a5b6939043b352a152b052a14240516341b24154214321502194b09460b64021303210b052b241543140314321502121303210))).map Grid.toRows)
private def box21980_3_gram9_run0 : Option (Grid 12) := box21980_3_gram9_run0Rows.map Grid.ofRows
private theorem box21980_3_gram9_run0_eq : (box21980_3_gram7_right.bind (run row21980Orientation.signs 32 0x431043b940b9b3969043b352b061432194b0b6909460b6402130321063b9b096b1a5b6939043b352a152b052a14240516341b24154214321502194b09460b64021303210b052b241543140314321502121303210)) = box21980_3_gram9_run0 := by decide +kernel

private def box21980_3_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_3_gram9_run0.bind (run row21980Orientation.signs 10 0x431043b940b9b3969043b352b061432194b0b690))).map Grid.toRows)
private def box21980_3_gram9_run32 : Option (Grid 12) := box21980_3_gram9_run32Rows.map Grid.ofRows
private theorem box21980_3_gram9_run32_eq : (box21980_3_gram9_run0.bind (run row21980Orientation.signs 10 0x431043b940b9b3969043b352b061432194b0b690)) = box21980_3_gram9_run32 := by decide +kernel

private theorem box21980_3_gram9_run : box21980_3_gram7_right.bind (run row21980Orientation.signs 42 0x431043b940b9b3969043b352b061432194b0b6909460b6402130321063b9b096b1a5b6939043b352a152b052a14240516341b24154214321502194b09460b64021303210b052b241543140314321502121303210) = box21980_3_gram9_run32 :=
  run_from_eq row21980Orientation.signs 32 10 0x431043b940b9b3969043b352b061432194b0b6909460b6402130321063b9b096b1a5b6939043b352a152b052a14240516341b24154214321502194b09460b64021303210b052b241543140314321502121303210 box21980_3_gram9_run0_eq (box21980_3_gram9_run32_eq)

def box21980_3_gram9 : Tree 12 := .close 42 0x431043b940b9b3969043b352b061432194b0b6909460b6402130321063b9b096b1a5b6939043b352a152b052a14240516341b24154214321502194b09460b64021303210b052b241543140314321502121303210
private theorem box21980_3_gram9_checked : box21980_3_gram9.checkToFrom row21980Orientation.signs (fun _ => false) box21980_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box21980_3_gram9_run (by decide +kernel)

def box21980_3_gram7 : Tree 12 := .split 3 0x716443616310 1 2 (81195570112094) box21980_3_gram8 box21980_3_gram9
private theorem box21980_3_gram7_checked : box21980_3_gram7.checkToFrom row21980Orientation.signs (fun _ => false) box21980_3_gram6_left = true :=
  Tree.checkToFrom_split_eq box21980_3_gram7_run box21980_3_gram7_left_eq box21980_3_gram7_right_eq box21980_3_gram8_checked box21980_3_gram9_checked

private def box21980_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_3_gram6_right.bind (run row21980Orientation.signs 4 0x6287826186316310))).map Grid.toRows)
private def box21980_3_gram10_run0 : Option (Grid 12) := box21980_3_gram10_run0Rows.map Grid.ofRows
private theorem box21980_3_gram10_run0_eq : (box21980_3_gram6_right.bind (run row21980Orientation.signs 4 0x6287826186316310)) = box21980_3_gram10_run0 := by decide +kernel

private theorem box21980_3_gram10_run : box21980_3_gram6_right.bind (run row21980Orientation.signs 4 0x6287826186316310) = box21980_3_gram10_run0 :=
  box21980_3_gram10_run0_eq

def box21980_3_gram10 : Tree 12 := .close 4 0x6287826186316310
private theorem box21980_3_gram10_checked : box21980_3_gram10.checkToFrom row21980Orientation.signs (fun _ => false) box21980_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box21980_3_gram10_run (by decide +kernel)

def box21980_3_gram6 : Tree 12 := .split 14 0x21303210215321303210215321303210215321303210215321303210 1 6 (-59305052020205) box21980_3_gram7 box21980_3_gram10
private theorem box21980_3_gram6_checked : box21980_3_gram6.checkToFrom row21980Orientation.signs (fun _ => false) box21980_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box21980_3_gram6_run box21980_3_gram6_left_eq box21980_3_gram6_right_eq box21980_3_gram7_checked box21980_3_gram10_checked

def box21980_3_gram0 : Tree 12 := .split 4 0x7385618574909460 1 6 (-98545995954431) box21980_3_gram1 box21980_3_gram6
private theorem box21980_3_gram0_checked : box21980_3_gram0.checkToFrom row21980Orientation.signs (fun _ => false) box21980_3_start = true :=
  Tree.checkToFrom_split_eq box21980_3_gram0_run box21980_3_gram0_left_eq box21980_3_gram0_right_eq box21980_3_gram1_checked box21980_3_gram6_checked

def box21980_3 : CoherenceTree 12 := .box box21980_3_gram0

theorem box21980_3_checked : box21980_3.withAngles row21980Pattern row21980Orientation.signs row21980Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21980Pattern) (s := row21980Orientation.signs) (cuts := row21980Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box21980_3_gram0)
    box21980_3_start_eq box21980_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
