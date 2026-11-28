module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box05.Bounds

/-! # Gram checks for row 5498 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5498_5_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram0_right.bind (run row5498Orientation.signs 8 0x603232102130321072633261213032103261213032103261213032104285326121303210))).map Grid.toRows)
private def box5498_5_gram56_run0 : Option (Grid 12) := box5498_5_gram56_run0Rows.map Grid.ofRows
private theorem box5498_5_gram56_run0_eq : (box5498_5_gram0_right.bind (run row5498Orientation.signs 8 0x603232102130321072633261213032103261213032103261213032104285326121303210)) = box5498_5_gram56_run0 := by decide +kernel

private def box5498_5_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram56_run0.bind (run row5498Orientation.signs 8 0x6032321021303210726332612130321032612130))).map Grid.toRows)
private def box5498_5_gram56_run8 : Option (Grid 12) := box5498_5_gram56_run8Rows.map Grid.ofRows
private theorem box5498_5_gram56_run8_eq : (box5498_5_gram56_run0.bind (run row5498Orientation.signs 8 0x6032321021303210726332612130321032612130)) = box5498_5_gram56_run8 := by decide +kernel

private def box5498_5_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram56_run8.bind (run row5498Orientation.signs 2 0x60323210))).map Grid.toRows)
private def box5498_5_gram56_run16 : Option (Grid 12) := box5498_5_gram56_run16Rows.map Grid.ofRows
private theorem box5498_5_gram56_run16_eq : (box5498_5_gram56_run8.bind (run row5498Orientation.signs 2 0x60323210)) = box5498_5_gram56_run16 := by decide +kernel

private theorem box5498_5_gram56_run : box5498_5_gram0_right.bind (run row5498Orientation.signs 18 0x603232102130321072633261213032103261213032103261213032104285326121303210) = box5498_5_gram56_run16 :=
  run_from_eq row5498Orientation.signs 8 10 0x603232102130321072633261213032103261213032103261213032104285326121303210 box5498_5_gram56_run0_eq (run_from_eq row5498Orientation.signs 8 2 0x6032321021303210726332612130321032612130 box5498_5_gram56_run8_eq (box5498_5_gram56_run16_eq))

private def box5498_5_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram56_run16 0 0 3 8 (112494026408898) false).map Grid.toRows)
private def box5498_5_gram56_left : Option (Grid 12) := box5498_5_gram56_leftRows.map Grid.ofRows
private theorem box5498_5_gram56_left_eq : splitChild? row5498Orientation.signs box5498_5_gram56_run16 0 0 3 8 (112494026408898) false = box5498_5_gram56_left := by decide +kernel

private def box5498_5_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram56_run16 0 0 3 8 (112494026408898) true).map Grid.toRows)
private def box5498_5_gram56_right : Option (Grid 12) := box5498_5_gram56_rightRows.map Grid.ofRows
private theorem box5498_5_gram56_right_eq : splitChild? row5498Orientation.signs box5498_5_gram56_run16 0 0 3 8 (112494026408898) true = box5498_5_gram56_right := by decide +kernel

private theorem box5498_5_gram57_run : box5498_5_gram56_left.bind (run row5498Orientation.signs 0 0x0) = box5498_5_gram56_left :=
  run_from_zero row5498Orientation.signs 0 box5498_5_gram56_left

private def box5498_5_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram56_left 0 0 2 8 (-65738790323292) false).map Grid.toRows)
private def box5498_5_gram57_left : Option (Grid 12) := box5498_5_gram57_leftRows.map Grid.ofRows
private theorem box5498_5_gram57_left_eq : splitChild? row5498Orientation.signs box5498_5_gram56_left 0 0 2 8 (-65738790323292) false = box5498_5_gram57_left := by decide +kernel

private def box5498_5_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram56_left 0 0 2 8 (-65738790323292) true).map Grid.toRows)
private def box5498_5_gram57_right : Option (Grid 12) := box5498_5_gram57_rightRows.map Grid.ofRows
private theorem box5498_5_gram57_right_eq : splitChild? row5498Orientation.signs box5498_5_gram56_left 0 0 2 8 (-65738790323292) true = box5498_5_gram57_right := by decide +kernel

private def box5498_5_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram57_left.bind (run row5498Orientation.signs 4 0x4210403180628132))).map Grid.toRows)
private def box5498_5_gram58_run0 : Option (Grid 12) := box5498_5_gram58_run0Rows.map Grid.ofRows
private theorem box5498_5_gram58_run0_eq : (box5498_5_gram57_left.bind (run row5498Orientation.signs 4 0x4210403180628132)) = box5498_5_gram58_run0 := by decide +kernel

private theorem box5498_5_gram58_run : box5498_5_gram57_left.bind (run row5498Orientation.signs 4 0x4210403180628132) = box5498_5_gram58_run0 :=
  box5498_5_gram58_run0_eq

private def box5498_5_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram58_run0 0 0 3 8 (65738790323292) false).map Grid.toRows)
private def box5498_5_gram58_left : Option (Grid 12) := box5498_5_gram58_leftRows.map Grid.ofRows
private theorem box5498_5_gram58_left_eq : splitChild? row5498Orientation.signs box5498_5_gram58_run0 0 0 3 8 (65738790323292) false = box5498_5_gram58_left := by decide +kernel

private def box5498_5_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram58_run0 0 0 3 8 (65738790323292) true).map Grid.toRows)
private def box5498_5_gram58_right : Option (Grid 12) := box5498_5_gram58_rightRows.map Grid.ofRows
private theorem box5498_5_gram58_right_eq : splitChild? row5498Orientation.signs box5498_5_gram58_run0 0 0 3 8 (65738790323292) true = box5498_5_gram58_right := by decide +kernel

private def box5498_5_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram58_left.bind (run row5498Orientation.signs 8 0x7132324172312130428343213280728575a47483718380734381))).map Grid.toRows)
private def box5498_5_gram59_run0 : Option (Grid 12) := box5498_5_gram59_run0Rows.map Grid.ofRows
private theorem box5498_5_gram59_run0_eq : (box5498_5_gram58_left.bind (run row5498Orientation.signs 8 0x7132324172312130428343213280728575a47483718380734381)) = box5498_5_gram59_run0 := by decide +kernel

private def box5498_5_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram59_run0.bind (run row5498Orientation.signs 5 0x71323241723121304283))).map Grid.toRows)
private def box5498_5_gram59_run8 : Option (Grid 12) := box5498_5_gram59_run8Rows.map Grid.ofRows
private theorem box5498_5_gram59_run8_eq : (box5498_5_gram59_run0.bind (run row5498Orientation.signs 5 0x71323241723121304283)) = box5498_5_gram59_run8 := by decide +kernel

private theorem box5498_5_gram59_run : box5498_5_gram58_left.bind (run row5498Orientation.signs 13 0x7132324172312130428343213280728575a47483718380734381) = box5498_5_gram59_run8 :=
  run_from_eq row5498Orientation.signs 8 5 0x7132324172312130428343213280728575a47483718380734381 box5498_5_gram59_run0_eq (box5498_5_gram59_run8_eq)

def box5498_5_gram59 : Tree 12 := .close 13 0x7132324172312130428343213280728575a47483718380734381
private theorem box5498_5_gram59_checked : box5498_5_gram59.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram58_left = true :=
  Tree.checkToFrom_close_eq box5498_5_gram59_run (by decide +kernel)

private def box5498_5_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram58_right.bind (run row5498Orientation.signs 1 0x8132))).map Grid.toRows)
private def box5498_5_gram60_run0 : Option (Grid 12) := box5498_5_gram60_run0Rows.map Grid.ofRows
private theorem box5498_5_gram60_run0_eq : (box5498_5_gram58_right.bind (run row5498Orientation.signs 1 0x8132)) = box5498_5_gram60_run0 := by decide +kernel

private theorem box5498_5_gram60_run : box5498_5_gram58_right.bind (run row5498Orientation.signs 1 0x8132) = box5498_5_gram60_run0 :=
  box5498_5_gram60_run0_eq

private def box5498_5_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram60_run0 0 0 2 3 (80429427495512) false).map Grid.toRows)
private def box5498_5_gram60_left : Option (Grid 12) := box5498_5_gram60_leftRows.map Grid.ofRows
private theorem box5498_5_gram60_left_eq : splitChild? row5498Orientation.signs box5498_5_gram60_run0 0 0 2 3 (80429427495512) false = box5498_5_gram60_left := by decide +kernel

private def box5498_5_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram60_run0 0 0 2 3 (80429427495512) true).map Grid.toRows)
private def box5498_5_gram60_right : Option (Grid 12) := box5498_5_gram60_rightRows.map Grid.ofRows
private theorem box5498_5_gram60_right_eq : splitChild? row5498Orientation.signs box5498_5_gram60_run0 0 0 2 3 (80429427495512) true = box5498_5_gram60_right := by decide +kernel

private def box5498_5_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram60_left.bind (run row5498Orientation.signs 8 0x20877285728370838073806286328231723183212130))).map Grid.toRows)
private def box5498_5_gram61_run0 : Option (Grid 12) := box5498_5_gram61_run0Rows.map Grid.ofRows
private theorem box5498_5_gram61_run0_eq : (box5498_5_gram60_left.bind (run row5498Orientation.signs 8 0x20877285728370838073806286328231723183212130)) = box5498_5_gram61_run0 := by decide +kernel

private def box5498_5_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram61_run0.bind (run row5498Orientation.signs 3 0x208772857283))).map Grid.toRows)
private def box5498_5_gram61_run8 : Option (Grid 12) := box5498_5_gram61_run8Rows.map Grid.ofRows
private theorem box5498_5_gram61_run8_eq : (box5498_5_gram61_run0.bind (run row5498Orientation.signs 3 0x208772857283)) = box5498_5_gram61_run8 := by decide +kernel

private theorem box5498_5_gram61_run : box5498_5_gram60_left.bind (run row5498Orientation.signs 11 0x20877285728370838073806286328231723183212130) = box5498_5_gram61_run8 :=
  run_from_eq row5498Orientation.signs 8 3 0x20877285728370838073806286328231723183212130 box5498_5_gram61_run0_eq (box5498_5_gram61_run8_eq)

def box5498_5_gram61 : Tree 12 := .close 11 0x20877285728370838073806286328231723183212130
private theorem box5498_5_gram61_checked : box5498_5_gram61.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram60_left = true :=
  Tree.checkToFrom_close_eq box5498_5_gram61_run (by decide +kernel)

private def box5498_5_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram60_right.bind (run row5498Orientation.signs 6 0x806286328231803183212130))).map Grid.toRows)
private def box5498_5_gram62_run0 : Option (Grid 12) := box5498_5_gram62_run0Rows.map Grid.ofRows
private theorem box5498_5_gram62_run0_eq : (box5498_5_gram60_right.bind (run row5498Orientation.signs 6 0x806286328231803183212130)) = box5498_5_gram62_run0 := by decide +kernel

private theorem box5498_5_gram62_run : box5498_5_gram60_right.bind (run row5498Orientation.signs 6 0x806286328231803183212130) = box5498_5_gram62_run0 :=
  box5498_5_gram62_run0_eq

def box5498_5_gram62 : Tree 12 := .close 6 0x806286328231803183212130
private theorem box5498_5_gram62_checked : box5498_5_gram62.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram60_right = true :=
  Tree.checkToFrom_close_eq box5498_5_gram62_run (by decide +kernel)

def box5498_5_gram60 : Tree 12 := .split 1 0x8132 2 3 (80429427495512) box5498_5_gram61 box5498_5_gram62
private theorem box5498_5_gram60_checked : box5498_5_gram60.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram58_right = true :=
  Tree.checkToFrom_split_eq box5498_5_gram60_run box5498_5_gram60_left_eq box5498_5_gram60_right_eq box5498_5_gram61_checked box5498_5_gram62_checked

def box5498_5_gram58 : Tree 12 := .split 4 0x4210403180628132 3 8 (65738790323292) box5498_5_gram59 box5498_5_gram60
private theorem box5498_5_gram58_checked : box5498_5_gram58.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram57_left = true :=
  Tree.checkToFrom_split_eq box5498_5_gram58_run box5498_5_gram58_left_eq box5498_5_gram58_right_eq box5498_5_gram59_checked box5498_5_gram60_checked

private def box5498_5_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram57_right.bind (run row5498Orientation.signs 7 0x8052807350628321658281328621))).map Grid.toRows)
private def box5498_5_gram63_run0 : Option (Grid 12) := box5498_5_gram63_run0Rows.map Grid.ofRows
private theorem box5498_5_gram63_run0_eq : (box5498_5_gram57_right.bind (run row5498Orientation.signs 7 0x8052807350628321658281328621)) = box5498_5_gram63_run0 := by decide +kernel

private theorem box5498_5_gram63_run : box5498_5_gram57_right.bind (run row5498Orientation.signs 7 0x8052807350628321658281328621) = box5498_5_gram63_run0 :=
  box5498_5_gram63_run0_eq

def box5498_5_gram63 : Tree 12 := .close 7 0x8052807350628321658281328621
private theorem box5498_5_gram63_checked : box5498_5_gram63.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram57_right = true :=
  Tree.checkToFrom_close_eq box5498_5_gram63_run (by decide +kernel)

def box5498_5_gram57 : Tree 12 := .split 0 0x0 2 8 (-65738790323292) box5498_5_gram58 box5498_5_gram63
private theorem box5498_5_gram57_checked : box5498_5_gram57.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram56_left = true :=
  Tree.checkToFrom_split_eq box5498_5_gram57_run box5498_5_gram57_left_eq box5498_5_gram57_right_eq box5498_5_gram58_checked box5498_5_gram63_checked

private def box5498_5_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram56_right.bind (run row5498Orientation.signs 1 0x8673))).map Grid.toRows)
private def box5498_5_gram64_run0 : Option (Grid 12) := box5498_5_gram64_run0Rows.map Grid.ofRows
private theorem box5498_5_gram64_run0_eq : (box5498_5_gram56_right.bind (run row5498Orientation.signs 1 0x8673)) = box5498_5_gram64_run0 := by decide +kernel

private theorem box5498_5_gram64_run : box5498_5_gram56_right.bind (run row5498Orientation.signs 1 0x8673) = box5498_5_gram64_run0 :=
  box5498_5_gram64_run0_eq

private def box5498_5_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram64_run0 0 0 2 8 (-65738790323292) false).map Grid.toRows)
private def box5498_5_gram64_left : Option (Grid 12) := box5498_5_gram64_leftRows.map Grid.ofRows
private theorem box5498_5_gram64_left_eq : splitChild? row5498Orientation.signs box5498_5_gram64_run0 0 0 2 8 (-65738790323292) false = box5498_5_gram64_left := by decide +kernel

private def box5498_5_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram64_run0 0 0 2 8 (-65738790323292) true).map Grid.toRows)
private def box5498_5_gram64_right : Option (Grid 12) := box5498_5_gram64_rightRows.map Grid.ofRows
private theorem box5498_5_gram64_right_eq : splitChild? row5498Orientation.signs box5498_5_gram64_run0 0 0 2 8 (-65738790323292) true = box5498_5_gram64_right := by decide +kernel

private def box5498_5_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram64_left.bind (run row5498Orientation.signs 2 0x72858162))).map Grid.toRows)
private def box5498_5_gram65_run0 : Option (Grid 12) := box5498_5_gram65_run0Rows.map Grid.ofRows
private theorem box5498_5_gram65_run0_eq : (box5498_5_gram64_left.bind (run row5498Orientation.signs 2 0x72858162)) = box5498_5_gram65_run0 := by decide +kernel

private theorem box5498_5_gram65_run : box5498_5_gram64_left.bind (run row5498Orientation.signs 2 0x72858162) = box5498_5_gram65_run0 :=
  box5498_5_gram65_run0_eq

private def box5498_5_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram65_run0 0 0 3 8 (159249262494504) false).map Grid.toRows)
private def box5498_5_gram65_left : Option (Grid 12) := box5498_5_gram65_leftRows.map Grid.ofRows
private theorem box5498_5_gram65_left_eq : splitChild? row5498Orientation.signs box5498_5_gram65_run0 0 0 3 8 (159249262494504) false = box5498_5_gram65_left := by decide +kernel

private def box5498_5_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram65_run0 0 0 3 8 (159249262494504) true).map Grid.toRows)
private def box5498_5_gram65_right : Option (Grid 12) := box5498_5_gram65_rightRows.map Grid.ofRows
private theorem box5498_5_gram65_right_eq : splitChild? row5498Orientation.signs box5498_5_gram65_run0 0 0 3 8 (159249262494504) true = box5498_5_gram65_right := by decide +kernel

private theorem box5498_5_gram66_run : box5498_5_gram65_left.bind (run row5498Orientation.signs 0 0x0) = box5498_5_gram65_left :=
  run_from_zero row5498Orientation.signs 0 box5498_5_gram65_left

private def box5498_5_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram65_left 0 0 2 3 (80429427495512) false).map Grid.toRows)
private def box5498_5_gram66_left : Option (Grid 12) := box5498_5_gram66_leftRows.map Grid.ofRows
private theorem box5498_5_gram66_left_eq : splitChild? row5498Orientation.signs box5498_5_gram65_left 0 0 2 3 (80429427495512) false = box5498_5_gram66_left := by decide +kernel

private def box5498_5_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram65_left 0 0 2 3 (80429427495512) true).map Grid.toRows)
private def box5498_5_gram66_right : Option (Grid 12) := box5498_5_gram66_rightRows.map Grid.ofRows
private theorem box5498_5_gram66_right_eq : splitChild? row5498Orientation.signs box5498_5_gram65_left 0 0 2 3 (80429427495512) true = box5498_5_gram66_right := by decide +kernel

private def box5498_5_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram66_left.bind (run row5498Orientation.signs 5 0x83212130328781327231))).map Grid.toRows)
private def box5498_5_gram67_run0 : Option (Grid 12) := box5498_5_gram67_run0Rows.map Grid.ofRows
private theorem box5498_5_gram67_run0_eq : (box5498_5_gram66_left.bind (run row5498Orientation.signs 5 0x83212130328781327231)) = box5498_5_gram67_run0 := by decide +kernel

private theorem box5498_5_gram67_run : box5498_5_gram66_left.bind (run row5498Orientation.signs 5 0x83212130328781327231) = box5498_5_gram67_run0 :=
  box5498_5_gram67_run0_eq

def box5498_5_gram67 : Tree 12 := .close 5 0x83212130328781327231
private theorem box5498_5_gram67_checked : box5498_5_gram67.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram66_left = true :=
  Tree.checkToFrom_close_eq box5498_5_gram67_run (by decide +kernel)

private def box5498_5_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram66_right.bind (run row5498Orientation.signs 8 0x823183212130321083628162863286212130))).map Grid.toRows)
private def box5498_5_gram68_run0 : Option (Grid 12) := box5498_5_gram68_run0Rows.map Grid.ofRows
private theorem box5498_5_gram68_run0_eq : (box5498_5_gram66_right.bind (run row5498Orientation.signs 8 0x823183212130321083628162863286212130)) = box5498_5_gram68_run0 := by decide +kernel

private def box5498_5_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram68_run0.bind (run row5498Orientation.signs 1 0x8231))).map Grid.toRows)
private def box5498_5_gram68_run8 : Option (Grid 12) := box5498_5_gram68_run8Rows.map Grid.ofRows
private theorem box5498_5_gram68_run8_eq : (box5498_5_gram68_run0.bind (run row5498Orientation.signs 1 0x8231)) = box5498_5_gram68_run8 := by decide +kernel

private theorem box5498_5_gram68_run : box5498_5_gram66_right.bind (run row5498Orientation.signs 9 0x823183212130321083628162863286212130) = box5498_5_gram68_run8 :=
  run_from_eq row5498Orientation.signs 8 1 0x823183212130321083628162863286212130 box5498_5_gram68_run0_eq (box5498_5_gram68_run8_eq)

def box5498_5_gram68 : Tree 12 := .close 9 0x823183212130321083628162863286212130
private theorem box5498_5_gram68_checked : box5498_5_gram68.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram66_right = true :=
  Tree.checkToFrom_close_eq box5498_5_gram68_run (by decide +kernel)

def box5498_5_gram66 : Tree 12 := .split 0 0x0 2 3 (80429427495512) box5498_5_gram67 box5498_5_gram68
private theorem box5498_5_gram66_checked : box5498_5_gram66.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram65_left = true :=
  Tree.checkToFrom_split_eq box5498_5_gram66_run box5498_5_gram66_left_eq box5498_5_gram66_right_eq box5498_5_gram67_checked box5498_5_gram68_checked

private def box5498_5_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram65_right.bind (run row5498Orientation.signs 8 0x70547542504242717241403143217480421042b84387b473b26374814381408180314031b38743877183816280628631))).map Grid.toRows)
private def box5498_5_gram69_run0 : Option (Grid 12) := box5498_5_gram69_run0Rows.map Grid.ofRows
private theorem box5498_5_gram69_run0_eq : (box5498_5_gram65_right.bind (run row5498Orientation.signs 8 0x70547542504242717241403143217480421042b84387b473b26374814381408180314031b38743877183816280628631)) = box5498_5_gram69_run0 := by decide +kernel

private def box5498_5_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram69_run0.bind (run row5498Orientation.signs 8 0x70547542504242717241403143217480421042b84387b473b263748143814081))).map Grid.toRows)
private def box5498_5_gram69_run8 : Option (Grid 12) := box5498_5_gram69_run8Rows.map Grid.ofRows
private theorem box5498_5_gram69_run8_eq : (box5498_5_gram69_run0.bind (run row5498Orientation.signs 8 0x70547542504242717241403143217480421042b84387b473b263748143814081)) = box5498_5_gram69_run8 := by decide +kernel

private def box5498_5_gram69_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram69_run8.bind (run row5498Orientation.signs 8 0x70547542504242717241403143217480))).map Grid.toRows)
private def box5498_5_gram69_run16 : Option (Grid 12) := box5498_5_gram69_run16Rows.map Grid.ofRows
private theorem box5498_5_gram69_run16_eq : (box5498_5_gram69_run8.bind (run row5498Orientation.signs 8 0x70547542504242717241403143217480)) = box5498_5_gram69_run16 := by decide +kernel

private theorem box5498_5_gram69_run : box5498_5_gram65_right.bind (run row5498Orientation.signs 24 0x70547542504242717241403143217480421042b84387b473b26374814381408180314031b38743877183816280628631) = box5498_5_gram69_run16 :=
  run_from_eq row5498Orientation.signs 8 16 0x70547542504242717241403143217480421042b84387b473b26374814381408180314031b38743877183816280628631 box5498_5_gram69_run0_eq (run_from_eq row5498Orientation.signs 8 8 0x70547542504242717241403143217480421042b84387b473b263748143814081 box5498_5_gram69_run8_eq (box5498_5_gram69_run16_eq))

def box5498_5_gram69 : Tree 12 := .close 24 0x70547542504242717241403143217480421042b84387b473b26374814381408180314031b38743877183816280628631
private theorem box5498_5_gram69_checked : box5498_5_gram69.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram65_right = true :=
  Tree.checkToFrom_close_eq box5498_5_gram69_run (by decide +kernel)

def box5498_5_gram65 : Tree 12 := .split 2 0x72858162 3 8 (159249262494504) box5498_5_gram66 box5498_5_gram69
private theorem box5498_5_gram65_checked : box5498_5_gram65.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram64_left = true :=
  Tree.checkToFrom_split_eq box5498_5_gram65_run box5498_5_gram65_left_eq box5498_5_gram65_right_eq box5498_5_gram66_checked box5498_5_gram69_checked

private def box5498_5_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram64_right.bind (run row5498Orientation.signs 8 0x312032862183836286328621832181628632))).map Grid.toRows)
private def box5498_5_gram70_run0 : Option (Grid 12) := box5498_5_gram70_run0Rows.map Grid.ofRows
private theorem box5498_5_gram70_run0_eq : (box5498_5_gram64_right.bind (run row5498Orientation.signs 8 0x312032862183836286328621832181628632)) = box5498_5_gram70_run0 := by decide +kernel

private def box5498_5_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram70_run0.bind (run row5498Orientation.signs 1 0x3120))).map Grid.toRows)
private def box5498_5_gram70_run8 : Option (Grid 12) := box5498_5_gram70_run8Rows.map Grid.ofRows
private theorem box5498_5_gram70_run8_eq : (box5498_5_gram70_run0.bind (run row5498Orientation.signs 1 0x3120)) = box5498_5_gram70_run8 := by decide +kernel

private theorem box5498_5_gram70_run : box5498_5_gram64_right.bind (run row5498Orientation.signs 9 0x312032862183836286328621832181628632) = box5498_5_gram70_run8 :=
  run_from_eq row5498Orientation.signs 8 1 0x312032862183836286328621832181628632 box5498_5_gram70_run0_eq (box5498_5_gram70_run8_eq)

def box5498_5_gram70 : Tree 12 := .close 9 0x312032862183836286328621832181628632
private theorem box5498_5_gram70_checked : box5498_5_gram70.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram64_right = true :=
  Tree.checkToFrom_close_eq box5498_5_gram70_run (by decide +kernel)

def box5498_5_gram64 : Tree 12 := .split 1 0x8673 2 8 (-65738790323292) box5498_5_gram65 box5498_5_gram70
private theorem box5498_5_gram64_checked : box5498_5_gram64.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram56_right = true :=
  Tree.checkToFrom_split_eq box5498_5_gram64_run box5498_5_gram64_left_eq box5498_5_gram64_right_eq box5498_5_gram65_checked box5498_5_gram70_checked

def box5498_5_gram56 : Tree 12 := .split 18 0x603232102130321072633261213032103261213032103261213032104285326121303210 3 8 (112494026408898) box5498_5_gram57 box5498_5_gram64
theorem box5498_5_gram56_checked : box5498_5_gram56.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box5498_5_gram56_run box5498_5_gram56_left_eq box5498_5_gram56_right_eq box5498_5_gram57_checked box5498_5_gram64_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
