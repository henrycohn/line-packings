module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8141 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box8141_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8141Pattern row8141Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box8141_1_start : Option (Grid 12) := box8141_1_startRows.map Grid.ofRows
private theorem box8141_1_start_eq : (some (angleStart row8141Pattern row8141Cuts (204157319045446, 204526754952379))) = box8141_1_start := by decide +kernel

private def box8141_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_1_start.bind (run row8141Orientation.signs 20 0x72b6b2a5a28585bab598321085bab598b3988397214085ba87b9a9b8b49896747143514243714021))).map Grid.toRows)
private def box8141_1_gram0_run0 : Option (Grid 12) := box8141_1_gram0_run0Rows.map Grid.ofRows
private theorem box8141_1_gram0_run0_eq : (box8141_1_start.bind (run row8141Orientation.signs 20 0x72b6b2a5a28585bab598321085bab598b3988397214085ba87b9a9b8b49896747143514243714021)) = box8141_1_gram0_run0 := by decide +kernel

private theorem box8141_1_gram0_run : box8141_1_start.bind (run row8141Orientation.signs 20 0x72b6b2a5a28585bab598321085bab598b3988397214085ba87b9a9b8b49896747143514243714021) = box8141_1_gram0_run0 :=
  box8141_1_gram0_run0_eq

private def box8141_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_1_gram0_run0 0 0 1 9 (113554275023473) false).map Grid.toRows)
private def box8141_1_gram0_left : Option (Grid 12) := box8141_1_gram0_leftRows.map Grid.ofRows
private theorem box8141_1_gram0_left_eq : splitChild? row8141Orientation.signs box8141_1_gram0_run0 0 0 1 9 (113554275023473) false = box8141_1_gram0_left := by decide +kernel

private def box8141_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_1_gram0_run0 0 0 1 9 (113554275023473) true).map Grid.toRows)
private def box8141_1_gram0_right : Option (Grid 12) := box8141_1_gram0_rightRows.map Grid.ofRows
private theorem box8141_1_gram0_right_eq : splitChild? row8141Orientation.signs box8141_1_gram0_run0 0 0 1 9 (113554275023473) true = box8141_1_gram0_right := by decide +kernel

private def box8141_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_1_gram0_left.bind (run row8141Orientation.signs 9 0x96b776b996b776b996b776b996b7964176b9))).map Grid.toRows)
private def box8141_1_gram1_run0 : Option (Grid 12) := box8141_1_gram1_run0Rows.map Grid.ofRows
private theorem box8141_1_gram1_run0_eq : (box8141_1_gram0_left.bind (run row8141Orientation.signs 9 0x96b776b996b776b996b776b996b7964176b9)) = box8141_1_gram1_run0 := by decide +kernel

private theorem box8141_1_gram1_run : box8141_1_gram0_left.bind (run row8141Orientation.signs 9 0x96b776b996b776b996b776b996b7964176b9) = box8141_1_gram1_run0 :=
  box8141_1_gram1_run0_eq

private def box8141_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_1_gram1_run0 0 0 1 7 (77004252111439) false).map Grid.toRows)
private def box8141_1_gram1_left : Option (Grid 12) := box8141_1_gram1_leftRows.map Grid.ofRows
private theorem box8141_1_gram1_left_eq : splitChild? row8141Orientation.signs box8141_1_gram1_run0 0 0 1 7 (77004252111439) false = box8141_1_gram1_left := by decide +kernel

private def box8141_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_1_gram1_run0 0 0 1 7 (77004252111439) true).map Grid.toRows)
private def box8141_1_gram1_right : Option (Grid 12) := box8141_1_gram1_rightRows.map Grid.ofRows
private theorem box8141_1_gram1_right_eq : splitChild? row8141Orientation.signs box8141_1_gram1_run0 0 0 1 7 (77004252111439) true = box8141_1_gram1_right := by decide +kernel

private def box8141_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_1_gram1_left.bind (run row8141Orientation.signs 4 0x3240437140717031))).map Grid.toRows)
private def box8141_1_gram2_run0 : Option (Grid 12) := box8141_1_gram2_run0Rows.map Grid.ofRows
private theorem box8141_1_gram2_run0_eq : (box8141_1_gram1_left.bind (run row8141Orientation.signs 4 0x3240437140717031)) = box8141_1_gram2_run0 := by decide +kernel

private theorem box8141_1_gram2_run : box8141_1_gram1_left.bind (run row8141Orientation.signs 4 0x3240437140717031) = box8141_1_gram2_run0 :=
  box8141_1_gram2_run0_eq

private def box8141_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_1_gram2_run0 0 0 1 9 (69698041660815) false).map Grid.toRows)
private def box8141_1_gram2_left : Option (Grid 12) := box8141_1_gram2_leftRows.map Grid.ofRows
private theorem box8141_1_gram2_left_eq : splitChild? row8141Orientation.signs box8141_1_gram2_run0 0 0 1 9 (69698041660815) false = box8141_1_gram2_left := by decide +kernel

private def box8141_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_1_gram2_run0 0 0 1 9 (69698041660815) true).map Grid.toRows)
private def box8141_1_gram2_right : Option (Grid 12) := box8141_1_gram2_rightRows.map Grid.ofRows
private theorem box8141_1_gram2_right_eq : splitChild? row8141Orientation.signs box8141_1_gram2_run0 0 0 1 9 (69698041660815) true = box8141_1_gram2_right := by decide +kernel

private def box8141_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_1_gram2_left.bind (run row8141Orientation.signs 6 0x82a5a2958295926496719231))).map Grid.toRows)
private def box8141_1_gram3_run0 : Option (Grid 12) := box8141_1_gram3_run0Rows.map Grid.ofRows
private theorem box8141_1_gram3_run0_eq : (box8141_1_gram2_left.bind (run row8141Orientation.signs 6 0x82a5a2958295926496719231)) = box8141_1_gram3_run0 := by decide +kernel

private theorem box8141_1_gram3_run : box8141_1_gram2_left.bind (run row8141Orientation.signs 6 0x82a5a2958295926496719231) = box8141_1_gram3_run0 :=
  box8141_1_gram3_run0_eq

def box8141_1_gram3 : Tree 12 := .close 6 0x82a5a2958295926496719231
private theorem box8141_1_gram3_checked : box8141_1_gram3.checkToFrom row8141Orientation.signs (fun _ => false) box8141_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box8141_1_gram3_run (by decide +kernel)

private def box8141_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_1_gram2_right.bind (run row8141Orientation.signs 5 0x96b776b9b198b1949641))).map Grid.toRows)
private def box8141_1_gram4_run0 : Option (Grid 12) := box8141_1_gram4_run0Rows.map Grid.ofRows
private theorem box8141_1_gram4_run0_eq : (box8141_1_gram2_right.bind (run row8141Orientation.signs 5 0x96b776b9b198b1949641)) = box8141_1_gram4_run0 := by decide +kernel

private theorem box8141_1_gram4_run : box8141_1_gram2_right.bind (run row8141Orientation.signs 5 0x96b776b9b198b1949641) = box8141_1_gram4_run0 :=
  box8141_1_gram4_run0_eq

private def box8141_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_1_gram4_run0 0 0 1 7 (45842493170539) false).map Grid.toRows)
private def box8141_1_gram4_left : Option (Grid 12) := box8141_1_gram4_leftRows.map Grid.ofRows
private theorem box8141_1_gram4_left_eq : splitChild? row8141Orientation.signs box8141_1_gram4_run0 0 0 1 7 (45842493170539) false = box8141_1_gram4_left := by decide +kernel

private def box8141_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_1_gram4_run0 0 0 1 7 (45842493170539) true).map Grid.toRows)
private def box8141_1_gram4_right : Option (Grid 12) := box8141_1_gram4_rightRows.map Grid.ofRows
private theorem box8141_1_gram4_right_eq : splitChild? row8141Orientation.signs box8141_1_gram4_run0 0 0 1 7 (45842493170539) true = box8141_1_gram4_right := by decide +kernel

private def box8141_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_1_gram4_left.bind (run row8141Orientation.signs 3 0x97b676919671))).map Grid.toRows)
private def box8141_1_gram5_run0 : Option (Grid 12) := box8141_1_gram5_run0Rows.map Grid.ofRows
private theorem box8141_1_gram5_run0_eq : (box8141_1_gram4_left.bind (run row8141Orientation.signs 3 0x97b676919671)) = box8141_1_gram5_run0 := by decide +kernel

private theorem box8141_1_gram5_run : box8141_1_gram4_left.bind (run row8141Orientation.signs 3 0x97b676919671) = box8141_1_gram5_run0 :=
  box8141_1_gram5_run0_eq

def box8141_1_gram5 : Tree 12 := .close 3 0x97b676919671
private theorem box8141_1_gram5_checked : box8141_1_gram5.checkToFrom row8141Orientation.signs (fun _ => false) box8141_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box8141_1_gram5_run (by decide +kernel)

private def box8141_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_1_gram4_right.bind (run row8141Orientation.signs 11 0x907190419031703171b991b7b197b173907340717031))).map Grid.toRows)
private def box8141_1_gram6_run0 : Option (Grid 12) := box8141_1_gram6_run0Rows.map Grid.ofRows
private theorem box8141_1_gram6_run0_eq : (box8141_1_gram4_right.bind (run row8141Orientation.signs 11 0x907190419031703171b991b7b197b173907340717031)) = box8141_1_gram6_run0 := by decide +kernel

private theorem box8141_1_gram6_run : box8141_1_gram4_right.bind (run row8141Orientation.signs 11 0x907190419031703171b991b7b197b173907340717031) = box8141_1_gram6_run0 :=
  box8141_1_gram6_run0_eq

def box8141_1_gram6 : Tree 12 := .close 11 0x907190419031703171b991b7b197b173907340717031
private theorem box8141_1_gram6_checked : box8141_1_gram6.checkToFrom row8141Orientation.signs (fun _ => false) box8141_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box8141_1_gram6_run (by decide +kernel)

def box8141_1_gram4 : Tree 12 := .split 5 0x96b776b9b198b1949641 1 7 (45842493170539) box8141_1_gram5 box8141_1_gram6
private theorem box8141_1_gram4_checked : box8141_1_gram4.checkToFrom row8141Orientation.signs (fun _ => false) box8141_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box8141_1_gram4_run box8141_1_gram4_left_eq box8141_1_gram4_right_eq box8141_1_gram5_checked box8141_1_gram6_checked

def box8141_1_gram2 : Tree 12 := .split 4 0x3240437140717031 1 9 (69698041660815) box8141_1_gram3 box8141_1_gram4
private theorem box8141_1_gram2_checked : box8141_1_gram2.checkToFrom row8141Orientation.signs (fun _ => false) box8141_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box8141_1_gram2_run box8141_1_gram2_left_eq box8141_1_gram2_right_eq box8141_1_gram3_checked box8141_1_gram4_checked

private def box8141_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_1_gram1_right.bind (run row8141Orientation.signs 32 0x721072b621b6b2a5b173a2437243a3714371703121703240723071303210a1b8a486b394a684a1848164b173a6b1437170314031217072307130a1b8b198b496a486a1b56194b173a6b196b1437196417031713081b951b8b198a1b5b194b473b17343717031713081b991b851b8b1737031713081b9b194a1749164b1737031))).map Grid.toRows)
private def box8141_1_gram7_run0 : Option (Grid 12) := box8141_1_gram7_run0Rows.map Grid.ofRows
private theorem box8141_1_gram7_run0_eq : (box8141_1_gram1_right.bind (run row8141Orientation.signs 32 0x721072b621b6b2a5b173a2437243a3714371703121703240723071303210a1b8a486b394a684a1848164b173a6b1437170314031217072307130a1b8b198b496a486a1b56194b173a6b196b1437196417031713081b951b8b198a1b5b194b473b17343717031713081b991b851b8b1737031713081b9b194a1749164b1737031)) = box8141_1_gram7_run0 := by decide +kernel

private def box8141_1_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_1_gram7_run0.bind (run row8141Orientation.signs 32 0x721072b621b6b2a5b173a2437243a3714371703121703240723071303210a1b8a486b394a684a1848164b173a6b1437170314031217072307130a1b8b198b496))).map Grid.toRows)
private def box8141_1_gram7_run32 : Option (Grid 12) := box8141_1_gram7_run32Rows.map Grid.ofRows
private theorem box8141_1_gram7_run32_eq : (box8141_1_gram7_run0.bind (run row8141Orientation.signs 32 0x721072b621b6b2a5b173a2437243a3714371703121703240723071303210a1b8a486b394a684a1848164b173a6b1437170314031217072307130a1b8b198b496)) = box8141_1_gram7_run32 := by decide +kernel

private theorem box8141_1_gram7_run : box8141_1_gram1_right.bind (run row8141Orientation.signs 64 0x721072b621b6b2a5b173a2437243a3714371703121703240723071303210a1b8a486b394a684a1848164b173a6b1437170314031217072307130a1b8b198b496a486a1b56194b173a6b196b1437196417031713081b951b8b198a1b5b194b473b17343717031713081b991b851b8b1737031713081b9b194a1749164b1737031) = box8141_1_gram7_run32 :=
  run_from_eq row8141Orientation.signs 32 32 0x721072b621b6b2a5b173a2437243a3714371703121703240723071303210a1b8a486b394a684a1848164b173a6b1437170314031217072307130a1b8b198b496a486a1b56194b173a6b196b1437196417031713081b951b8b198a1b5b194b473b17343717031713081b991b851b8b1737031713081b9b194a1749164b1737031 box8141_1_gram7_run0_eq (box8141_1_gram7_run32_eq)

def box8141_1_gram7 : Tree 12 := .close 64 0x721072b621b6b2a5b173a2437243a3714371703121703240723071303210a1b8a486b394a684a1848164b173a6b1437170314031217072307130a1b8b198b496a486a1b56194b173a6b196b1437196417031713081b951b8b198a1b5b194b473b17343717031713081b991b851b8b1737031713081b9b194a1749164b1737031
private theorem box8141_1_gram7_checked : box8141_1_gram7.checkToFrom row8141Orientation.signs (fun _ => false) box8141_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box8141_1_gram7_run (by decide +kernel)

def box8141_1_gram1 : Tree 12 := .split 9 0x96b776b996b776b996b776b996b7964176b9 1 7 (77004252111439) box8141_1_gram2 box8141_1_gram7
private theorem box8141_1_gram1_checked : box8141_1_gram1.checkToFrom row8141Orientation.signs (fun _ => false) box8141_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box8141_1_gram1_run box8141_1_gram1_left_eq box8141_1_gram1_right_eq box8141_1_gram2_checked box8141_1_gram7_checked

private theorem box8141_1_gram8_run : box8141_1_gram0_right.bind (run row8141Orientation.signs 0 0x0) = box8141_1_gram0_right :=
  run_from_zero row8141Orientation.signs 0 box8141_1_gram0_right

private def box8141_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_1_gram0_right 0 0 1 7 (75915065174496) false).map Grid.toRows)
private def box8141_1_gram8_left : Option (Grid 12) := box8141_1_gram8_leftRows.map Grid.ofRows
private theorem box8141_1_gram8_left_eq : splitChild? row8141Orientation.signs box8141_1_gram0_right 0 0 1 7 (75915065174496) false = box8141_1_gram8_left := by decide +kernel

private def box8141_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_1_gram0_right 0 0 1 7 (75915065174496) true).map Grid.toRows)
private def box8141_1_gram8_right : Option (Grid 12) := box8141_1_gram8_rightRows.map Grid.ofRows
private theorem box8141_1_gram8_right_eq : splitChild? row8141Orientation.signs box8141_1_gram0_right 0 0 1 7 (75915065174496) true = box8141_1_gram8_right := by decide +kernel

private def box8141_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_1_gram8_left.bind (run row8141Orientation.signs 8 0x213076b996b7324076b9437140717031))).map Grid.toRows)
private def box8141_1_gram9_run0 : Option (Grid 12) := box8141_1_gram9_run0Rows.map Grid.ofRows
private theorem box8141_1_gram9_run0_eq : (box8141_1_gram8_left.bind (run row8141Orientation.signs 8 0x213076b996b7324076b9437140717031)) = box8141_1_gram9_run0 := by decide +kernel

private theorem box8141_1_gram9_run : box8141_1_gram8_left.bind (run row8141Orientation.signs 8 0x213076b996b7324076b9437140717031) = box8141_1_gram9_run0 :=
  box8141_1_gram9_run0_eq

private def box8141_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_1_gram9_run0 0 0 1 9 (159040514987926) false).map Grid.toRows)
private def box8141_1_gram9_left : Option (Grid 12) := box8141_1_gram9_leftRows.map Grid.ofRows
private theorem box8141_1_gram9_left_eq : splitChild? row8141Orientation.signs box8141_1_gram9_run0 0 0 1 9 (159040514987926) false = box8141_1_gram9_left := by decide +kernel

private def box8141_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_1_gram9_run0 0 0 1 9 (159040514987926) true).map Grid.toRows)
private def box8141_1_gram9_right : Option (Grid 12) := box8141_1_gram9_rightRows.map Grid.ofRows
private theorem box8141_1_gram9_right_eq : splitChild? row8141Orientation.signs box8141_1_gram9_run0 0 0 1 9 (159040514987926) true = box8141_1_gram9_right := by decide +kernel

private theorem box8141_1_gram10_run : box8141_1_gram9_left.bind (run row8141Orientation.signs 0 0x0) = box8141_1_gram9_left :=
  run_from_zero row8141Orientation.signs 0 box8141_1_gram9_left

private def box8141_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_1_gram9_left 0 0 1 7 (45297899702068) false).map Grid.toRows)
private def box8141_1_gram10_left : Option (Grid 12) := box8141_1_gram10_leftRows.map Grid.ofRows
private theorem box8141_1_gram10_left_eq : splitChild? row8141Orientation.signs box8141_1_gram9_left 0 0 1 7 (45297899702068) false = box8141_1_gram10_left := by decide +kernel

private def box8141_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_1_gram9_left 0 0 1 7 (45297899702068) true).map Grid.toRows)
private def box8141_1_gram10_right : Option (Grid 12) := box8141_1_gram10_rightRows.map Grid.ofRows
private theorem box8141_1_gram10_right_eq : splitChild? row8141Orientation.signs box8141_1_gram9_left 0 0 1 7 (45297899702068) true = box8141_1_gram10_right := by decide +kernel

private def box8141_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_1_gram10_left.bind (run row8141Orientation.signs 27 0x1073714270424271403143212130321072b6b2a5217443723210a29772b6b2a592a5a2852130321082b6b27672402174407172417031))).map Grid.toRows)
private def box8141_1_gram11_run0 : Option (Grid 12) := box8141_1_gram11_run0Rows.map Grid.ofRows
private theorem box8141_1_gram11_run0_eq : (box8141_1_gram10_left.bind (run row8141Orientation.signs 27 0x1073714270424271403143212130321072b6b2a5217443723210a29772b6b2a592a5a2852130321082b6b27672402174407172417031)) = box8141_1_gram11_run0 := by decide +kernel

private theorem box8141_1_gram11_run : box8141_1_gram10_left.bind (run row8141Orientation.signs 27 0x1073714270424271403143212130321072b6b2a5217443723210a29772b6b2a592a5a2852130321082b6b27672402174407172417031) = box8141_1_gram11_run0 :=
  box8141_1_gram11_run0_eq

def box8141_1_gram11 : Tree 12 := .close 27 0x1073714270424271403143212130321072b6b2a5217443723210a29772b6b2a592a5a2852130321082b6b27672402174407172417031
private theorem box8141_1_gram11_checked : box8141_1_gram11.checkToFrom row8141Orientation.signs (fun _ => false) box8141_1_gram10_left = true :=
  Tree.checkToFrom_close_eq box8141_1_gram11_run (by decide +kernel)

private def box8141_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_1_gram10_right.bind (run row8141Orientation.signs 16 0x72b6b2a5a295a285924382414321217072403240723081b5b194b17340717031))).map Grid.toRows)
private def box8141_1_gram12_run0 : Option (Grid 12) := box8141_1_gram12_run0Rows.map Grid.ofRows
private theorem box8141_1_gram12_run0_eq : (box8141_1_gram10_right.bind (run row8141Orientation.signs 16 0x72b6b2a5a295a285924382414321217072403240723081b5b194b17340717031)) = box8141_1_gram12_run0 := by decide +kernel

private theorem box8141_1_gram12_run : box8141_1_gram10_right.bind (run row8141Orientation.signs 16 0x72b6b2a5a295a285924382414321217072403240723081b5b194b17340717031) = box8141_1_gram12_run0 :=
  box8141_1_gram12_run0_eq

def box8141_1_gram12 : Tree 12 := .close 16 0x72b6b2a5a295a285924382414321217072403240723081b5b194b17340717031
private theorem box8141_1_gram12_checked : box8141_1_gram12.checkToFrom row8141Orientation.signs (fun _ => false) box8141_1_gram10_right = true :=
  Tree.checkToFrom_close_eq box8141_1_gram12_run (by decide +kernel)

def box8141_1_gram10 : Tree 12 := .split 0 0x0 1 7 (45297899702068) box8141_1_gram11 box8141_1_gram12
private theorem box8141_1_gram10_checked : box8141_1_gram10.checkToFrom row8141Orientation.signs (fun _ => false) box8141_1_gram9_left = true :=
  Tree.checkToFrom_split_eq box8141_1_gram10_run box8141_1_gram10_left_eq box8141_1_gram10_right_eq box8141_1_gram11_checked box8141_1_gram12_checked

private theorem box8141_1_gram13_run : box8141_1_gram9_right.bind (run row8141Orientation.signs 0 0x0) = box8141_1_gram9_right :=
  run_from_zero row8141Orientation.signs 0 box8141_1_gram9_right

private def box8141_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_1_gram9_right 0 0 1 7 (45297899702068) false).map Grid.toRows)
private def box8141_1_gram13_left : Option (Grid 12) := box8141_1_gram13_leftRows.map Grid.ofRows
private theorem box8141_1_gram13_left_eq : splitChild? row8141Orientation.signs box8141_1_gram9_right 0 0 1 7 (45297899702068) false = box8141_1_gram13_left := by decide +kernel

private def box8141_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_1_gram9_right 0 0 1 7 (45297899702068) true).map Grid.toRows)
private def box8141_1_gram13_right : Option (Grid 12) := box8141_1_gram13_rightRows.map Grid.ofRows
private theorem box8141_1_gram13_right_eq : splitChild? row8141Orientation.signs box8141_1_gram9_right 0 0 1 7 (45297899702068) true = box8141_1_gram13_right := by decide +kernel

private def box8141_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_1_gram13_left.bind (run row8141Orientation.signs 32 0x74212130321074a872b621b6b2a5a295b194b492a47291424271924121303210a29772b6b2a592a5a295a285217492412130321082b672b6b276b2a5a2959241724021303210b1972174407172417031))).map Grid.toRows)
private def box8141_1_gram14_run0 : Option (Grid 12) := box8141_1_gram14_run0Rows.map Grid.ofRows
private theorem box8141_1_gram14_run0_eq : (box8141_1_gram13_left.bind (run row8141Orientation.signs 32 0x74212130321074a872b621b6b2a5a295b194b492a47291424271924121303210a29772b6b2a592a5a295a285217492412130321082b672b6b276b2a5a2959241724021303210b1972174407172417031)) = box8141_1_gram14_run0 := by decide +kernel

private def box8141_1_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_1_gram14_run0.bind (run row8141Orientation.signs 8 0x74212130321074a872b621b6b2a5a295))).map Grid.toRows)
private def box8141_1_gram14_run32 : Option (Grid 12) := box8141_1_gram14_run32Rows.map Grid.ofRows
private theorem box8141_1_gram14_run32_eq : (box8141_1_gram14_run0.bind (run row8141Orientation.signs 8 0x74212130321074a872b621b6b2a5a295)) = box8141_1_gram14_run32 := by decide +kernel

private theorem box8141_1_gram14_run : box8141_1_gram13_left.bind (run row8141Orientation.signs 40 0x74212130321074a872b621b6b2a5a295b194b492a47291424271924121303210a29772b6b2a592a5a295a285217492412130321082b672b6b276b2a5a2959241724021303210b1972174407172417031) = box8141_1_gram14_run32 :=
  run_from_eq row8141Orientation.signs 32 8 0x74212130321074a872b621b6b2a5a295b194b492a47291424271924121303210a29772b6b2a592a5a295a285217492412130321082b672b6b276b2a5a2959241724021303210b1972174407172417031 box8141_1_gram14_run0_eq (box8141_1_gram14_run32_eq)

def box8141_1_gram14 : Tree 12 := .close 40 0x74212130321074a872b621b6b2a5a295b194b492a47291424271924121303210a29772b6b2a592a5a295a285217492412130321082b672b6b276b2a5a2959241724021303210b1972174407172417031
private theorem box8141_1_gram14_checked : box8141_1_gram14.checkToFrom row8141Orientation.signs (fun _ => false) box8141_1_gram13_left = true :=
  Tree.checkToFrom_close_eq box8141_1_gram14_run (by decide +kernel)

private def box8141_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_1_gram13_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_1_gram15_run0 : Option (Grid 12) := box8141_1_gram15_run0Rows.map Grid.ofRows
private theorem box8141_1_gram15_run0_eq : (box8141_1_gram13_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_1_gram15_run0 := by decide +kernel

private theorem box8141_1_gram15_run : box8141_1_gram13_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_1_gram15_run0 :=
  box8141_1_gram15_run0_eq

def box8141_1_gram15 : Tree 12 := .close 1 0x9071
private theorem box8141_1_gram15_checked : box8141_1_gram15.checkToFrom row8141Orientation.signs (fun _ => false) box8141_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box8141_1_gram15_run (by decide +kernel)

def box8141_1_gram13 : Tree 12 := .split 0 0x0 1 7 (45297899702068) box8141_1_gram14 box8141_1_gram15
private theorem box8141_1_gram13_checked : box8141_1_gram13.checkToFrom row8141Orientation.signs (fun _ => false) box8141_1_gram9_right = true :=
  Tree.checkToFrom_split_eq box8141_1_gram13_run box8141_1_gram13_left_eq box8141_1_gram13_right_eq box8141_1_gram14_checked box8141_1_gram15_checked

def box8141_1_gram9 : Tree 12 := .split 8 0x213076b996b7324076b9437140717031 1 9 (159040514987926) box8141_1_gram10 box8141_1_gram13
private theorem box8141_1_gram9_checked : box8141_1_gram9.checkToFrom row8141Orientation.signs (fun _ => false) box8141_1_gram8_left = true :=
  Tree.checkToFrom_split_eq box8141_1_gram9_run box8141_1_gram9_left_eq box8141_1_gram9_right_eq box8141_1_gram10_checked box8141_1_gram13_checked

private def box8141_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_1_gram8_right.bind (run row8141Orientation.signs 32 0x721072b621b6b2a5a28582412170724081b5b194b1737243437140317230713032104371703121707230713032107031217072307130321070317130703121707230713070317130703171307031713091747031))).map Grid.toRows)
private def box8141_1_gram16_run0 : Option (Grid 12) := box8141_1_gram16_run0Rows.map Grid.ofRows
private theorem box8141_1_gram16_run0_eq : (box8141_1_gram8_right.bind (run row8141Orientation.signs 32 0x721072b621b6b2a5a28582412170724081b5b194b1737243437140317230713032104371703121707230713032107031217072307130321070317130703121707230713070317130703171307031713091747031)) = box8141_1_gram16_run0 := by decide +kernel

private def box8141_1_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_1_gram16_run0.bind (run row8141Orientation.signs 10 0x721072b621b6b2a5a28582412170724081b5b194))).map Grid.toRows)
private def box8141_1_gram16_run32 : Option (Grid 12) := box8141_1_gram16_run32Rows.map Grid.ofRows
private theorem box8141_1_gram16_run32_eq : (box8141_1_gram16_run0.bind (run row8141Orientation.signs 10 0x721072b621b6b2a5a28582412170724081b5b194)) = box8141_1_gram16_run32 := by decide +kernel

private theorem box8141_1_gram16_run : box8141_1_gram8_right.bind (run row8141Orientation.signs 42 0x721072b621b6b2a5a28582412170724081b5b194b1737243437140317230713032104371703121707230713032107031217072307130321070317130703121707230713070317130703171307031713091747031) = box8141_1_gram16_run32 :=
  run_from_eq row8141Orientation.signs 32 10 0x721072b621b6b2a5a28582412170724081b5b194b1737243437140317230713032104371703121707230713032107031217072307130321070317130703121707230713070317130703171307031713091747031 box8141_1_gram16_run0_eq (box8141_1_gram16_run32_eq)

def box8141_1_gram16 : Tree 12 := .close 42 0x721072b621b6b2a5a28582412170724081b5b194b1737243437140317230713032104371703121707230713032107031217072307130321070317130703121707230713070317130703171307031713091747031
private theorem box8141_1_gram16_checked : box8141_1_gram16.checkToFrom row8141Orientation.signs (fun _ => false) box8141_1_gram8_right = true :=
  Tree.checkToFrom_close_eq box8141_1_gram16_run (by decide +kernel)

def box8141_1_gram8 : Tree 12 := .split 0 0x0 1 7 (75915065174496) box8141_1_gram9 box8141_1_gram16
private theorem box8141_1_gram8_checked : box8141_1_gram8.checkToFrom row8141Orientation.signs (fun _ => false) box8141_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box8141_1_gram8_run box8141_1_gram8_left_eq box8141_1_gram8_right_eq box8141_1_gram9_checked box8141_1_gram16_checked

def box8141_1_gram0 : Tree 12 := .split 20 0x72b6b2a5a28585bab598321085bab598b3988397214085ba87b9a9b8b49896747143514243714021 1 9 (113554275023473) box8141_1_gram1 box8141_1_gram8
private theorem box8141_1_gram0_checked : box8141_1_gram0.checkToFrom row8141Orientation.signs (fun _ => false) box8141_1_start = true :=
  Tree.checkToFrom_split_eq box8141_1_gram0_run box8141_1_gram0_left_eq box8141_1_gram0_right_eq box8141_1_gram1_checked box8141_1_gram8_checked

def box8141_1 : CoherenceTree 12 := .box box8141_1_gram0

theorem box8141_1_checked : box8141_1.withAngles row8141Pattern row8141Orientation.signs row8141Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8141Pattern) (s := row8141Orientation.signs) (cuts := row8141Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box8141_1_gram0)
    box8141_1_start_eq box8141_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
