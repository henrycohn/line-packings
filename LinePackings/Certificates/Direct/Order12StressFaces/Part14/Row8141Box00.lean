module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8141 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box8141_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8141Pattern row8141Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box8141_0_start : Option (Grid 12) := box8141_0_startRows.map Grid.ofRows
private theorem box8141_0_start_eq : (some (angleStart row8141Pattern row8141Cuts (203787883138514, 204157319045446))) = box8141_0_start := by decide +kernel

private def box8141_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_0_start.bind (run row8141Orientation.signs 25 0x72b6b2a592a5a685a28585ba75b965b8b598214085bab5987598b398839771434371402185ba87b9a9b8b498729496745142))).map Grid.toRows)
private def box8141_0_gram0_run0 : Option (Grid 12) := box8141_0_gram0_run0Rows.map Grid.ofRows
private theorem box8141_0_gram0_run0_eq : (box8141_0_start.bind (run row8141Orientation.signs 25 0x72b6b2a592a5a685a28585ba75b965b8b598214085bab5987598b398839771434371402185ba87b9a9b8b498729496745142)) = box8141_0_gram0_run0 := by decide +kernel

private theorem box8141_0_gram0_run : box8141_0_start.bind (run row8141Orientation.signs 25 0x72b6b2a592a5a685a28585ba75b965b8b598214085bab5987598b398839771434371402185ba87b9a9b8b498729496745142) = box8141_0_gram0_run0 :=
  box8141_0_gram0_run0_eq

private def box8141_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_0_gram0_run0 0 0 1 9 (113169884797378) false).map Grid.toRows)
private def box8141_0_gram0_left : Option (Grid 12) := box8141_0_gram0_leftRows.map Grid.ofRows
private theorem box8141_0_gram0_left_eq : splitChild? row8141Orientation.signs box8141_0_gram0_run0 0 0 1 9 (113169884797378) false = box8141_0_gram0_left := by decide +kernel

private def box8141_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_0_gram0_run0 0 0 1 9 (113169884797378) true).map Grid.toRows)
private def box8141_0_gram0_right : Option (Grid 12) := box8141_0_gram0_rightRows.map Grid.ofRows
private theorem box8141_0_gram0_right_eq : splitChild? row8141Orientation.signs box8141_0_gram0_run0 0 0 1 9 (113169884797378) true = box8141_0_gram0_right := by decide +kernel

private def box8141_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_0_gram0_left.bind (run row8141Orientation.signs 9 0x96b776b996b776b996b7964176b996b776b9))).map Grid.toRows)
private def box8141_0_gram1_run0 : Option (Grid 12) := box8141_0_gram1_run0Rows.map Grid.ofRows
private theorem box8141_0_gram1_run0_eq : (box8141_0_gram0_left.bind (run row8141Orientation.signs 9 0x96b776b996b776b996b7964176b996b776b9)) = box8141_0_gram1_run0 := by decide +kernel

private theorem box8141_0_gram1_run : box8141_0_gram0_left.bind (run row8141Orientation.signs 9 0x96b776b996b776b996b7964176b996b776b9) = box8141_0_gram1_run0 :=
  box8141_0_gram1_run0_eq

private def box8141_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_0_gram1_run0 0 0 1 7 (76557402444852) false).map Grid.toRows)
private def box8141_0_gram1_left : Option (Grid 12) := box8141_0_gram1_leftRows.map Grid.ofRows
private theorem box8141_0_gram1_left_eq : splitChild? row8141Orientation.signs box8141_0_gram1_run0 0 0 1 7 (76557402444852) false = box8141_0_gram1_left := by decide +kernel

private def box8141_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_0_gram1_run0 0 0 1 7 (76557402444852) true).map Grid.toRows)
private def box8141_0_gram1_right : Option (Grid 12) := box8141_0_gram1_rightRows.map Grid.ofRows
private theorem box8141_0_gram1_right_eq : splitChild? row8141Orientation.signs box8141_0_gram1_run0 0 0 1 7 (76557402444852) true = box8141_0_gram1_right := by decide +kernel

private def box8141_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_0_gram1_left.bind (run row8141Orientation.signs 12 0x321072402130321021747241213032102174b17340717031))).map Grid.toRows)
private def box8141_0_gram2_run0 : Option (Grid 12) := box8141_0_gram2_run0Rows.map Grid.ofRows
private theorem box8141_0_gram2_run0_eq : (box8141_0_gram1_left.bind (run row8141Orientation.signs 12 0x321072402130321021747241213032102174b17340717031)) = box8141_0_gram2_run0 := by decide +kernel

private theorem box8141_0_gram2_run : box8141_0_gram1_left.bind (run row8141Orientation.signs 12 0x321072402130321021747241213032102174b17340717031) = box8141_0_gram2_run0 :=
  box8141_0_gram2_run0_eq

private def box8141_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_0_gram2_run0 0 0 1 9 (72831362928628) false).map Grid.toRows)
private def box8141_0_gram2_left : Option (Grid 12) := box8141_0_gram2_leftRows.map Grid.ofRows
private theorem box8141_0_gram2_left_eq : splitChild? row8141Orientation.signs box8141_0_gram2_run0 0 0 1 9 (72831362928628) false = box8141_0_gram2_left := by decide +kernel

private def box8141_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_0_gram2_run0 0 0 1 9 (72831362928628) true).map Grid.toRows)
private def box8141_0_gram2_right : Option (Grid 12) := box8141_0_gram2_rightRows.map Grid.ofRows
private theorem box8141_0_gram2_right_eq : splitChild? row8141Orientation.signs box8141_0_gram2_run0 0 0 1 9 (72831362928628) true = box8141_0_gram2_right := by decide +kernel

private def box8141_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_0_gram2_left.bind (run row8141Orientation.signs 5 0x70427032729132919231))).map Grid.toRows)
private def box8141_0_gram3_run0 : Option (Grid 12) := box8141_0_gram3_run0Rows.map Grid.ofRows
private theorem box8141_0_gram3_run0_eq : (box8141_0_gram2_left.bind (run row8141Orientation.signs 5 0x70427032729132919231)) = box8141_0_gram3_run0 := by decide +kernel

private theorem box8141_0_gram3_run : box8141_0_gram2_left.bind (run row8141Orientation.signs 5 0x70427032729132919231) = box8141_0_gram3_run0 :=
  box8141_0_gram3_run0_eq

def box8141_0_gram3 : Tree 12 := .close 5 0x70427032729132919231
private theorem box8141_0_gram3_checked : box8141_0_gram3.checkToFrom row8141Orientation.signs (fun _ => false) box8141_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box8141_0_gram3_run (by decide +kernel)

private def box8141_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_0_gram2_right.bind (run row8141Orientation.signs 5 0x519851b8b198b1945194))).map Grid.toRows)
private def box8141_0_gram4_run0 : Option (Grid 12) := box8141_0_gram4_run0Rows.map Grid.ofRows
private theorem box8141_0_gram4_run0_eq : (box8141_0_gram2_right.bind (run row8141Orientation.signs 5 0x519851b8b198b1945194)) = box8141_0_gram4_run0 := by decide +kernel

private theorem box8141_0_gram4_run : box8141_0_gram2_right.bind (run row8141Orientation.signs 5 0x519851b8b198b1945194) = box8141_0_gram4_run0 :=
  box8141_0_gram4_run0_eq

private def box8141_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_0_gram4_run0 0 0 1 7 (45083640259381) false).map Grid.toRows)
private def box8141_0_gram4_left : Option (Grid 12) := box8141_0_gram4_leftRows.map Grid.ofRows
private theorem box8141_0_gram4_left_eq : splitChild? row8141Orientation.signs box8141_0_gram4_run0 0 0 1 7 (45083640259381) false = box8141_0_gram4_left := by decide +kernel

private def box8141_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_0_gram4_run0 0 0 1 7 (45083640259381) true).map Grid.toRows)
private def box8141_0_gram4_right : Option (Grid 12) := box8141_0_gram4_rightRows.map Grid.ofRows
private theorem box8141_0_gram4_right_eq : splitChild? row8141Orientation.signs box8141_0_gram4_run0 0 0 1 7 (45083640259381) true = box8141_0_gram4_right := by decide +kernel

private def box8141_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_0_gram4_left.bind (run row8141Orientation.signs 3 0x97b676919671))).map Grid.toRows)
private def box8141_0_gram5_run0 : Option (Grid 12) := box8141_0_gram5_run0Rows.map Grid.ofRows
private theorem box8141_0_gram5_run0_eq : (box8141_0_gram4_left.bind (run row8141Orientation.signs 3 0x97b676919671)) = box8141_0_gram5_run0 := by decide +kernel

private theorem box8141_0_gram5_run : box8141_0_gram4_left.bind (run row8141Orientation.signs 3 0x97b676919671) = box8141_0_gram5_run0 :=
  box8141_0_gram5_run0_eq

def box8141_0_gram5 : Tree 12 := .close 3 0x97b676919671
private theorem box8141_0_gram5_checked : box8141_0_gram5.checkToFrom row8141Orientation.signs (fun _ => false) box8141_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box8141_0_gram5_run (by decide +kernel)

private def box8141_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_0_gram4_right.bind (run row8141Orientation.signs 14 0x703170212170724071b991b7b19772952195b1739243439143717031))).map Grid.toRows)
private def box8141_0_gram6_run0 : Option (Grid 12) := box8141_0_gram6_run0Rows.map Grid.ofRows
private theorem box8141_0_gram6_run0_eq : (box8141_0_gram4_right.bind (run row8141Orientation.signs 14 0x703170212170724071b991b7b19772952195b1739243439143717031)) = box8141_0_gram6_run0 := by decide +kernel

private theorem box8141_0_gram6_run : box8141_0_gram4_right.bind (run row8141Orientation.signs 14 0x703170212170724071b991b7b19772952195b1739243439143717031) = box8141_0_gram6_run0 :=
  box8141_0_gram6_run0_eq

def box8141_0_gram6 : Tree 12 := .close 14 0x703170212170724071b991b7b19772952195b1739243439143717031
private theorem box8141_0_gram6_checked : box8141_0_gram6.checkToFrom row8141Orientation.signs (fun _ => false) box8141_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box8141_0_gram6_run (by decide +kernel)

def box8141_0_gram4 : Tree 12 := .split 5 0x519851b8b198b1945194 1 7 (45083640259381) box8141_0_gram5 box8141_0_gram6
private theorem box8141_0_gram4_checked : box8141_0_gram4.checkToFrom row8141Orientation.signs (fun _ => false) box8141_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box8141_0_gram4_run box8141_0_gram4_left_eq box8141_0_gram4_right_eq box8141_0_gram5_checked box8141_0_gram6_checked

def box8141_0_gram2 : Tree 12 := .split 12 0x321072402130321021747241213032102174b17340717031 1 9 (72831362928628) box8141_0_gram3 box8141_0_gram4
private theorem box8141_0_gram2_checked : box8141_0_gram2.checkToFrom row8141Orientation.signs (fun _ => false) box8141_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box8141_0_gram2_run box8141_0_gram2_left_eq box8141_0_gram2_right_eq box8141_0_gram3_checked box8141_0_gram4_checked

private def box8141_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_0_gram1_right.bind (run row8141Orientation.signs 32 0x721072b6b2a5a2952195a2859164724396b1824192317031217072307130321051b8b19821b6b194b17370312170723071302130321081b991b821b6b19481749164b173714343717031))).map Grid.toRows)
private def box8141_0_gram7_run0 : Option (Grid 12) := box8141_0_gram7_run0Rows.map Grid.ofRows
private theorem box8141_0_gram7_run0_eq : (box8141_0_gram1_right.bind (run row8141Orientation.signs 32 0x721072b6b2a5a2952195a2859164724396b1824192317031217072307130321051b8b19821b6b194b17370312170723071302130321081b991b821b6b19481749164b173714343717031)) = box8141_0_gram7_run0 := by decide +kernel

private def box8141_0_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_0_gram7_run0.bind (run row8141Orientation.signs 5 0x721072b6b2a5a2952195))).map Grid.toRows)
private def box8141_0_gram7_run32 : Option (Grid 12) := box8141_0_gram7_run32Rows.map Grid.ofRows
private theorem box8141_0_gram7_run32_eq : (box8141_0_gram7_run0.bind (run row8141Orientation.signs 5 0x721072b6b2a5a2952195)) = box8141_0_gram7_run32 := by decide +kernel

private theorem box8141_0_gram7_run : box8141_0_gram1_right.bind (run row8141Orientation.signs 37 0x721072b6b2a5a2952195a2859164724396b1824192317031217072307130321051b8b19821b6b194b17370312170723071302130321081b991b821b6b19481749164b173714343717031) = box8141_0_gram7_run32 :=
  run_from_eq row8141Orientation.signs 32 5 0x721072b6b2a5a2952195a2859164724396b1824192317031217072307130321051b8b19821b6b194b17370312170723071302130321081b991b821b6b19481749164b173714343717031 box8141_0_gram7_run0_eq (box8141_0_gram7_run32_eq)

def box8141_0_gram7 : Tree 12 := .close 37 0x721072b6b2a5a2952195a2859164724396b1824192317031217072307130321051b8b19821b6b194b17370312170723071302130321081b991b821b6b19481749164b173714343717031
private theorem box8141_0_gram7_checked : box8141_0_gram7.checkToFrom row8141Orientation.signs (fun _ => false) box8141_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box8141_0_gram7_run (by decide +kernel)

def box8141_0_gram1 : Tree 12 := .split 9 0x96b776b996b776b996b7964176b996b776b9 1 7 (76557402444852) box8141_0_gram2 box8141_0_gram7
private theorem box8141_0_gram1_checked : box8141_0_gram1.checkToFrom row8141Orientation.signs (fun _ => false) box8141_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box8141_0_gram1_run box8141_0_gram1_left_eq box8141_0_gram1_right_eq box8141_0_gram2_checked box8141_0_gram7_checked

private def box8141_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_0_gram0_right.bind (run row8141Orientation.signs 21 0x76b996b7a486a68476b996b7a486a68476b996b7a486a68476b996b7a486a68476b996b7a48676b97193))).map Grid.toRows)
private def box8141_0_gram8_run0 : Option (Grid 12) := box8141_0_gram8_run0Rows.map Grid.ofRows
private theorem box8141_0_gram8_run0_eq : (box8141_0_gram0_right.bind (run row8141Orientation.signs 21 0x76b996b7a486a68476b996b7a486a68476b996b7a486a68476b996b7a486a68476b996b7a48676b97193)) = box8141_0_gram8_run0 := by decide +kernel

private theorem box8141_0_gram8_run : box8141_0_gram0_right.bind (run row8141Orientation.signs 21 0x76b996b7a486a68476b996b7a486a68476b996b7a486a68476b996b7a486a68476b996b7a48676b97193) = box8141_0_gram8_run0 :=
  box8141_0_gram8_run0_eq

private def box8141_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_0_gram8_run0 0 0 1 7 (75691282728365) false).map Grid.toRows)
private def box8141_0_gram8_left : Option (Grid 12) := box8141_0_gram8_leftRows.map Grid.ofRows
private theorem box8141_0_gram8_left_eq : splitChild? row8141Orientation.signs box8141_0_gram8_run0 0 0 1 7 (75691282728365) false = box8141_0_gram8_left := by decide +kernel

private def box8141_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_0_gram8_run0 0 0 1 7 (75691282728365) true).map Grid.toRows)
private def box8141_0_gram8_right : Option (Grid 12) := box8141_0_gram8_rightRows.map Grid.ofRows
private theorem box8141_0_gram8_right_eq : splitChild? row8141Orientation.signs box8141_0_gram8_run0 0 0 1 7 (75691282728365) true = box8141_0_gram8_right := by decide +kernel

private def box8141_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_0_gram8_left.bind (run row8141Orientation.signs 24 0x3210213032102130321021303210213032102130321076b996b7a486a684217472412130321076b996b7a486a6842174))).map Grid.toRows)
private def box8141_0_gram9_run0 : Option (Grid 12) := box8141_0_gram9_run0Rows.map Grid.ofRows
private theorem box8141_0_gram9_run0_eq : (box8141_0_gram8_left.bind (run row8141Orientation.signs 24 0x3210213032102130321021303210213032102130321076b996b7a486a684217472412130321076b996b7a486a6842174)) = box8141_0_gram9_run0 := by decide +kernel

private theorem box8141_0_gram9_run : box8141_0_gram8_left.bind (run row8141Orientation.signs 24 0x3210213032102130321021303210213032102130321076b996b7a486a684217472412130321076b996b7a486a6842174) = box8141_0_gram9_run0 :=
  box8141_0_gram9_run0_eq

private def box8141_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_0_gram9_run0 0 0 1 9 (158663601921412) false).map Grid.toRows)
private def box8141_0_gram9_left : Option (Grid 12) := box8141_0_gram9_leftRows.map Grid.ofRows
private theorem box8141_0_gram9_left_eq : splitChild? row8141Orientation.signs box8141_0_gram9_run0 0 0 1 9 (158663601921412) false = box8141_0_gram9_left := by decide +kernel

private def box8141_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_0_gram9_run0 0 0 1 9 (158663601921412) true).map Grid.toRows)
private def box8141_0_gram9_right : Option (Grid 12) := box8141_0_gram9_rightRows.map Grid.ofRows
private theorem box8141_0_gram9_right_eq : splitChild? row8141Orientation.signs box8141_0_gram9_run0 0 0 1 9 (158663601921412) true = box8141_0_gram9_right := by decide +kernel

private theorem box8141_0_gram10_run : box8141_0_gram9_left.bind (run row8141Orientation.signs 0 0x0) = box8141_0_gram9_left :=
  run_from_zero row8141Orientation.signs 0 box8141_0_gram9_left

private def box8141_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_0_gram9_left 0 0 1 7 (44650580401137) false).map Grid.toRows)
private def box8141_0_gram10_left : Option (Grid 12) := box8141_0_gram10_leftRows.map Grid.ofRows
private theorem box8141_0_gram10_left_eq : splitChild? row8141Orientation.signs box8141_0_gram9_left 0 0 1 7 (44650580401137) false = box8141_0_gram10_left := by decide +kernel

private def box8141_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_0_gram9_left 0 0 1 7 (44650580401137) true).map Grid.toRows)
private def box8141_0_gram10_right : Option (Grid 12) := box8141_0_gram10_rightRows.map Grid.ofRows
private theorem box8141_0_gram10_right_eq : splitChild? row8141Orientation.signs box8141_0_gram9_left 0 0 1 7 (44650580401137) true = box8141_0_gram10_right := by decide +kernel

private def box8141_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_0_gram10_left.bind (run row8141Orientation.signs 31 0xb2a882a7a29772b6b27682b5b2a592a582a5a2958764a27392434372a342743242717241432121303210a29772b6b276b2a5a28582937241213032102174))).map Grid.toRows)
private def box8141_0_gram11_run0 : Option (Grid 12) := box8141_0_gram11_run0Rows.map Grid.ofRows
private theorem box8141_0_gram11_run0_eq : (box8141_0_gram10_left.bind (run row8141Orientation.signs 31 0xb2a882a7a29772b6b27682b5b2a592a582a5a2958764a27392434372a342743242717241432121303210a29772b6b276b2a5a28582937241213032102174)) = box8141_0_gram11_run0 := by decide +kernel

private theorem box8141_0_gram11_run : box8141_0_gram10_left.bind (run row8141Orientation.signs 31 0xb2a882a7a29772b6b27682b5b2a592a582a5a2958764a27392434372a342743242717241432121303210a29772b6b276b2a5a28582937241213032102174) = box8141_0_gram11_run0 :=
  box8141_0_gram11_run0_eq

def box8141_0_gram11 : Tree 12 := .close 31 0xb2a882a7a29772b6b27682b5b2a592a582a5a2958764a27392434372a342743242717241432121303210a29772b6b276b2a5a28582937241213032102174
private theorem box8141_0_gram11_checked : box8141_0_gram11.checkToFrom row8141Orientation.signs (fun _ => false) box8141_0_gram10_left = true :=
  Tree.checkToFrom_close_eq box8141_0_gram11_run (by decide +kernel)

private def box8141_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_0_gram10_right.bind (run row8141Orientation.signs 32 0xa0545493a4b254b2a0b250b25492b072b4625362ba52b052a052b432b2616321532143215021b37063704270217072403240a2b851b882b621b6b276b2a582a5a2957295b194b173924372434072b0624371607140717031))).map Grid.toRows)
private def box8141_0_gram12_run0 : Option (Grid 12) := box8141_0_gram12_run0Rows.map Grid.ofRows
private theorem box8141_0_gram12_run0_eq : (box8141_0_gram10_right.bind (run row8141Orientation.signs 32 0xa0545493a4b254b2a0b250b25492b072b4625362ba52b052a052b432b2616321532143215021b37063704270217072403240a2b851b882b621b6b276b2a582a5a2957295b194b173924372434072b0624371607140717031)) = box8141_0_gram12_run0 := by decide +kernel

private def box8141_0_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_0_gram12_run0.bind (run row8141Orientation.signs 12 0xa0545493a4b254b2a0b250b25492b072b4625362ba52b052))).map Grid.toRows)
private def box8141_0_gram12_run32 : Option (Grid 12) := box8141_0_gram12_run32Rows.map Grid.ofRows
private theorem box8141_0_gram12_run32_eq : (box8141_0_gram12_run0.bind (run row8141Orientation.signs 12 0xa0545493a4b254b2a0b250b25492b072b4625362ba52b052)) = box8141_0_gram12_run32 := by decide +kernel

private theorem box8141_0_gram12_run : box8141_0_gram10_right.bind (run row8141Orientation.signs 44 0xa0545493a4b254b2a0b250b25492b072b4625362ba52b052a052b432b2616321532143215021b37063704270217072403240a2b851b882b621b6b276b2a582a5a2957295b194b173924372434072b0624371607140717031) = box8141_0_gram12_run32 :=
  run_from_eq row8141Orientation.signs 32 12 0xa0545493a4b254b2a0b250b25492b072b4625362ba52b052a052b432b2616321532143215021b37063704270217072403240a2b851b882b621b6b276b2a582a5a2957295b194b173924372434072b0624371607140717031 box8141_0_gram12_run0_eq (box8141_0_gram12_run32_eq)

def box8141_0_gram12 : Tree 12 := .close 44 0xa0545493a4b254b2a0b250b25492b072b4625362ba52b052a052b432b2616321532143215021b37063704270217072403240a2b851b882b621b6b276b2a582a5a2957295b194b173924372434072b0624371607140717031
private theorem box8141_0_gram12_checked : box8141_0_gram12.checkToFrom row8141Orientation.signs (fun _ => false) box8141_0_gram10_right = true :=
  Tree.checkToFrom_close_eq box8141_0_gram12_run (by decide +kernel)

def box8141_0_gram10 : Tree 12 := .split 0 0x0 1 7 (44650580401137) box8141_0_gram11 box8141_0_gram12
private theorem box8141_0_gram10_checked : box8141_0_gram10.checkToFrom row8141Orientation.signs (fun _ => false) box8141_0_gram9_left = true :=
  Tree.checkToFrom_split_eq box8141_0_gram10_run box8141_0_gram10_left_eq box8141_0_gram10_right_eq box8141_0_gram11_checked box8141_0_gram12_checked

private def box8141_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_0_gram9_right.bind (run row8141Orientation.signs 4 0x3210213032102194))).map Grid.toRows)
private def box8141_0_gram13_run0 : Option (Grid 12) := box8141_0_gram13_run0Rows.map Grid.ofRows
private theorem box8141_0_gram13_run0_eq : (box8141_0_gram9_right.bind (run row8141Orientation.signs 4 0x3210213032102194)) = box8141_0_gram13_run0 := by decide +kernel

private theorem box8141_0_gram13_run : box8141_0_gram9_right.bind (run row8141Orientation.signs 4 0x3210213032102194) = box8141_0_gram13_run0 :=
  box8141_0_gram13_run0_eq

private def box8141_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_0_gram13_run0 0 0 1 7 (44650580401137) false).map Grid.toRows)
private def box8141_0_gram13_left : Option (Grid 12) := box8141_0_gram13_leftRows.map Grid.ofRows
private theorem box8141_0_gram13_left_eq : splitChild? row8141Orientation.signs box8141_0_gram13_run0 0 0 1 7 (44650580401137) false = box8141_0_gram13_left := by decide +kernel

private def box8141_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_0_gram13_run0 0 0 1 7 (44650580401137) true).map Grid.toRows)
private def box8141_0_gram13_right : Option (Grid 12) := box8141_0_gram13_rightRows.map Grid.ofRows
private theorem box8141_0_gram13_right_eq : splitChild? row8141Orientation.signs box8141_0_gram13_run0 0 0 1 7 (44650580401137) true = box8141_0_gram13_right := by decide +kernel

private def box8141_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_0_gram13_left.bind (run row8141Orientation.signs 13 0x82a7a29782a5a2958295924172412130321082b6b27621747241))).map Grid.toRows)
private def box8141_0_gram14_run0 : Option (Grid 12) := box8141_0_gram14_run0Rows.map Grid.ofRows
private theorem box8141_0_gram14_run0_eq : (box8141_0_gram13_left.bind (run row8141Orientation.signs 13 0x82a7a29782a5a2958295924172412130321082b6b27621747241)) = box8141_0_gram14_run0 := by decide +kernel

private theorem box8141_0_gram14_run : box8141_0_gram13_left.bind (run row8141Orientation.signs 13 0x82a7a29782a5a2958295924172412130321082b6b27621747241) = box8141_0_gram14_run0 :=
  box8141_0_gram14_run0_eq

def box8141_0_gram14 : Tree 12 := .close 13 0x82a7a29782a5a2958295924172412130321082b6b27621747241
private theorem box8141_0_gram14_checked : box8141_0_gram14.checkToFrom row8141Orientation.signs (fun _ => false) box8141_0_gram13_left = true :=
  Tree.checkToFrom_close_eq box8141_0_gram14_run (by decide +kernel)

private def box8141_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_0_gram13_right.bind (run row8141Orientation.signs 16 0x74212170712072a8a29782b6b27682a5a2957295219491749243724343717031))).map Grid.toRows)
private def box8141_0_gram15_run0 : Option (Grid 12) := box8141_0_gram15_run0Rows.map Grid.ofRows
private theorem box8141_0_gram15_run0_eq : (box8141_0_gram13_right.bind (run row8141Orientation.signs 16 0x74212170712072a8a29782b6b27682a5a2957295219491749243724343717031)) = box8141_0_gram15_run0 := by decide +kernel

private theorem box8141_0_gram15_run : box8141_0_gram13_right.bind (run row8141Orientation.signs 16 0x74212170712072a8a29782b6b27682a5a2957295219491749243724343717031) = box8141_0_gram15_run0 :=
  box8141_0_gram15_run0_eq

def box8141_0_gram15 : Tree 12 := .close 16 0x74212170712072a8a29782b6b27682a5a2957295219491749243724343717031
private theorem box8141_0_gram15_checked : box8141_0_gram15.checkToFrom row8141Orientation.signs (fun _ => false) box8141_0_gram13_right = true :=
  Tree.checkToFrom_close_eq box8141_0_gram15_run (by decide +kernel)

def box8141_0_gram13 : Tree 12 := .split 4 0x3210213032102194 1 7 (44650580401137) box8141_0_gram14 box8141_0_gram15
private theorem box8141_0_gram13_checked : box8141_0_gram13.checkToFrom row8141Orientation.signs (fun _ => false) box8141_0_gram9_right = true :=
  Tree.checkToFrom_split_eq box8141_0_gram13_run box8141_0_gram13_left_eq box8141_0_gram13_right_eq box8141_0_gram14_checked box8141_0_gram15_checked

def box8141_0_gram9 : Tree 12 := .split 24 0x3210213032102130321021303210213032102130321076b996b7a486a684217472412130321076b996b7a486a6842174 1 9 (158663601921412) box8141_0_gram10 box8141_0_gram13
private theorem box8141_0_gram9_checked : box8141_0_gram9.checkToFrom row8141Orientation.signs (fun _ => false) box8141_0_gram8_left = true :=
  Tree.checkToFrom_split_eq box8141_0_gram9_run box8141_0_gram9_left_eq box8141_0_gram9_right_eq box8141_0_gram10_checked box8141_0_gram13_checked

private def box8141_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_0_gram8_right.bind (run row8141Orientation.signs 32 0x703170212170712072b621b6b2a5a285b1737243437182417031217072307130321021b681b5b194b473b173437170312170723071302130321051b821b6b1949174b1737031))).map Grid.toRows)
private def box8141_0_gram16_run0 : Option (Grid 12) := box8141_0_gram16_run0Rows.map Grid.ofRows
private theorem box8141_0_gram16_run0_eq : (box8141_0_gram8_right.bind (run row8141Orientation.signs 32 0x703170212170712072b621b6b2a5a285b1737243437182417031217072307130321021b681b5b194b473b173437170312170723071302130321051b821b6b1949174b1737031)) = box8141_0_gram16_run0 := by decide +kernel

private def box8141_0_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_0_gram16_run0.bind (run row8141Orientation.signs 3 0x703170212170))).map Grid.toRows)
private def box8141_0_gram16_run32 : Option (Grid 12) := box8141_0_gram16_run32Rows.map Grid.ofRows
private theorem box8141_0_gram16_run32_eq : (box8141_0_gram16_run0.bind (run row8141Orientation.signs 3 0x703170212170)) = box8141_0_gram16_run32 := by decide +kernel

private theorem box8141_0_gram16_run : box8141_0_gram8_right.bind (run row8141Orientation.signs 35 0x703170212170712072b621b6b2a5a285b1737243437182417031217072307130321021b681b5b194b473b173437170312170723071302130321051b821b6b1949174b1737031) = box8141_0_gram16_run32 :=
  run_from_eq row8141Orientation.signs 32 3 0x703170212170712072b621b6b2a5a285b1737243437182417031217072307130321021b681b5b194b473b173437170312170723071302130321051b821b6b1949174b1737031 box8141_0_gram16_run0_eq (box8141_0_gram16_run32_eq)

def box8141_0_gram16 : Tree 12 := .close 35 0x703170212170712072b621b6b2a5a285b1737243437182417031217072307130321021b681b5b194b473b173437170312170723071302130321051b821b6b1949174b1737031
private theorem box8141_0_gram16_checked : box8141_0_gram16.checkToFrom row8141Orientation.signs (fun _ => false) box8141_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box8141_0_gram16_run (by decide +kernel)

def box8141_0_gram8 : Tree 12 := .split 21 0x76b996b7a486a68476b996b7a486a68476b996b7a486a68476b996b7a486a68476b996b7a48676b97193 1 7 (75691282728365) box8141_0_gram9 box8141_0_gram16
private theorem box8141_0_gram8_checked : box8141_0_gram8.checkToFrom row8141Orientation.signs (fun _ => false) box8141_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box8141_0_gram8_run box8141_0_gram8_left_eq box8141_0_gram8_right_eq box8141_0_gram9_checked box8141_0_gram16_checked

def box8141_0_gram0 : Tree 12 := .split 25 0x72b6b2a592a5a685a28585ba75b965b8b598214085bab5987598b398839771434371402185ba87b9a9b8b498729496745142 1 9 (113169884797378) box8141_0_gram1 box8141_0_gram8
private theorem box8141_0_gram0_checked : box8141_0_gram0.checkToFrom row8141Orientation.signs (fun _ => false) box8141_0_start = true :=
  Tree.checkToFrom_split_eq box8141_0_gram0_run box8141_0_gram0_left_eq box8141_0_gram0_right_eq box8141_0_gram1_checked box8141_0_gram8_checked

def box8141_0 : CoherenceTree 12 := .box box8141_0_gram0

theorem box8141_0_checked : box8141_0.withAngles row8141Pattern row8141Orientation.signs row8141Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8141Pattern) (s := row8141Orientation.signs) (cuts := row8141Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box8141_0_gram0)
    box8141_0_start_eq box8141_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
