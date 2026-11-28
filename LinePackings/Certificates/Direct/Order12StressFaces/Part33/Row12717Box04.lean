module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12717Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12717Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12717 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12717_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12717Pattern row12717Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box12717_4_start : Option (Grid 12) := box12717_4_startRows.map Grid.ofRows
private theorem box12717_4_start_eq : (some (angleStart row12717Pattern row12717Cuts (205265626766245, 205635062673177))) = box12717_4_start := by decide +kernel

private def box12717_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_4_start.bind (run row12717Orientation.signs 14 0x72a121303210b493213032102130321061a743955394954321303210))).map Grid.toRows)
private def box12717_4_gram0_run0 : Option (Grid 12) := box12717_4_gram0_run0Rows.map Grid.ofRows
private theorem box12717_4_gram0_run0_eq : (box12717_4_start.bind (run row12717Orientation.signs 14 0x72a121303210b493213032102130321061a743955394954321303210)) = box12717_4_gram0_run0 := by decide +kernel

private theorem box12717_4_gram0_run : box12717_4_start.bind (run row12717Orientation.signs 14 0x72a121303210b493213032102130321061a743955394954321303210) = box12717_4_gram0_run0 :=
  box12717_4_gram0_run0_eq

private def box12717_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_4_gram0_run0 0 0 3 10 (-114066519206826) false).map Grid.toRows)
private def box12717_4_gram0_left : Option (Grid 12) := box12717_4_gram0_leftRows.map Grid.ofRows
private theorem box12717_4_gram0_left_eq : splitChild? row12717Orientation.signs box12717_4_gram0_run0 0 0 3 10 (-114066519206826) false = box12717_4_gram0_left := by decide +kernel

private def box12717_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_4_gram0_run0 0 0 3 10 (-114066519206826) true).map Grid.toRows)
private def box12717_4_gram0_right : Option (Grid 12) := box12717_4_gram0_rightRows.map Grid.ofRows
private theorem box12717_4_gram0_right_eq : splitChild? row12717Orientation.signs box12717_4_gram0_run0 0 0 3 10 (-114066519206826) true = box12717_4_gram0_right := by decide +kernel

private theorem box12717_4_gram1_run : box12717_4_gram0_left.bind (run row12717Orientation.signs 0 0x0) = box12717_4_gram0_left :=
  run_from_zero row12717Orientation.signs 0 box12717_4_gram0_left

private def box12717_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_4_gram0_left 0 0 3 10 (-159850790940002) false).map Grid.toRows)
private def box12717_4_gram1_left : Option (Grid 12) := box12717_4_gram1_leftRows.map Grid.ofRows
private theorem box12717_4_gram1_left_eq : splitChild? row12717Orientation.signs box12717_4_gram0_left 0 0 3 10 (-159850790940002) false = box12717_4_gram1_left := by decide +kernel

private def box12717_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_4_gram0_left 0 0 3 10 (-159850790940002) true).map Grid.toRows)
private def box12717_4_gram1_right : Option (Grid 12) := box12717_4_gram1_rightRows.map Grid.ofRows
private theorem box12717_4_gram1_right_eq : splitChild? row12717Orientation.signs box12717_4_gram0_left 0 0 3 10 (-159850790940002) true = box12717_4_gram1_right := by decide +kernel

private def box12717_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_4_gram1_left.bind (run row12717Orientation.signs 9 0x7495a073708191a7a95487a3a943a8438143))).map Grid.toRows)
private def box12717_4_gram2_run0 : Option (Grid 12) := box12717_4_gram2_run0Rows.map Grid.ofRows
private theorem box12717_4_gram2_run0_eq : (box12717_4_gram1_left.bind (run row12717Orientation.signs 9 0x7495a073708191a7a95487a3a943a8438143)) = box12717_4_gram2_run0 := by decide +kernel

private theorem box12717_4_gram2_run : box12717_4_gram1_left.bind (run row12717Orientation.signs 9 0x7495a073708191a7a95487a3a943a8438143) = box12717_4_gram2_run0 :=
  box12717_4_gram2_run0_eq

private def box12717_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_4_gram2_run0 0 0 3 4 (52135648428433) false).map Grid.toRows)
private def box12717_4_gram2_left : Option (Grid 12) := box12717_4_gram2_leftRows.map Grid.ofRows
private theorem box12717_4_gram2_left_eq : splitChild? row12717Orientation.signs box12717_4_gram2_run0 0 0 3 4 (52135648428433) false = box12717_4_gram2_left := by decide +kernel

private def box12717_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_4_gram2_run0 0 0 3 4 (52135648428433) true).map Grid.toRows)
private def box12717_4_gram2_right : Option (Grid 12) := box12717_4_gram2_rightRows.map Grid.ofRows
private theorem box12717_4_gram2_right_eq : splitChild? row12717Orientation.signs box12717_4_gram2_run0 0 0 3 4 (52135648428433) true = box12717_4_gram2_right := by decide +kernel

private def box12717_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_4_gram2_left.bind (run row12717Orientation.signs 32 0x63946493964363a164306320321064b921a661a2603264712130321021a661a260a296a121a06120a07360a27081b49861a7749575a47183984391438143a0434031))).map Grid.toRows)
private def box12717_4_gram3_run0 : Option (Grid 12) := box12717_4_gram3_run0Rows.map Grid.ofRows
private theorem box12717_4_gram3_run0_eq : (box12717_4_gram2_left.bind (run row12717Orientation.signs 32 0x63946493964363a164306320321064b921a661a2603264712130321021a661a260a296a121a06120a07360a27081b49861a7749575a47183984391438143a0434031)) = box12717_4_gram3_run0 := by decide +kernel

private def box12717_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_4_gram3_run0.bind (run row12717Orientation.signs 1 0x6394))).map Grid.toRows)
private def box12717_4_gram3_run32 : Option (Grid 12) := box12717_4_gram3_run32Rows.map Grid.ofRows
private theorem box12717_4_gram3_run32_eq : (box12717_4_gram3_run0.bind (run row12717Orientation.signs 1 0x6394)) = box12717_4_gram3_run32 := by decide +kernel

private theorem box12717_4_gram3_run : box12717_4_gram2_left.bind (run row12717Orientation.signs 33 0x63946493964363a164306320321064b921a661a2603264712130321021a661a260a296a121a06120a07360a27081b49861a7749575a47183984391438143a0434031) = box12717_4_gram3_run32 :=
  run_from_eq row12717Orientation.signs 32 1 0x63946493964363a164306320321064b921a661a2603264712130321021a661a260a296a121a06120a07360a27081b49861a7749575a47183984391438143a0434031 box12717_4_gram3_run0_eq (box12717_4_gram3_run32_eq)

def box12717_4_gram3 : Tree 12 := .close 33 0x63946493964363a164306320321064b921a661a2603264712130321021a661a260a296a121a06120a07360a27081b49861a7749575a47183984391438143a0434031
private theorem box12717_4_gram3_checked : box12717_4_gram3.checkToFrom row12717Orientation.signs (fun _ => false) box12717_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box12717_4_gram3_run (by decide +kernel)

private def box12717_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_4_gram2_right.bind (run row12717Orientation.signs 1 0x9341))).map Grid.toRows)
private def box12717_4_gram4_run0 : Option (Grid 12) := box12717_4_gram4_run0Rows.map Grid.ofRows
private theorem box12717_4_gram4_run0_eq : (box12717_4_gram2_right.bind (run row12717Orientation.signs 1 0x9341)) = box12717_4_gram4_run0 := by decide +kernel

private theorem box12717_4_gram4_run : box12717_4_gram2_right.bind (run row12717Orientation.signs 1 0x9341) = box12717_4_gram4_run0 :=
  box12717_4_gram4_run0_eq

def box12717_4_gram4 : Tree 12 := .close 1 0x9341
private theorem box12717_4_gram4_checked : box12717_4_gram4.checkToFrom row12717Orientation.signs (fun _ => false) box12717_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box12717_4_gram4_run (by decide +kernel)

def box12717_4_gram2 : Tree 12 := .split 9 0x7495a073708191a7a95487a3a943a8438143 3 4 (52135648428433) box12717_4_gram3 box12717_4_gram4
private theorem box12717_4_gram2_checked : box12717_4_gram2.checkToFrom row12717Orientation.signs (fun _ => false) box12717_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box12717_4_gram2_run box12717_4_gram2_left_eq box12717_4_gram2_right_eq box12717_4_gram3_checked box12717_4_gram4_checked

private def box12717_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_4_gram1_right.bind (run row12717Orientation.signs 4 0x93a791a7a954a953))).map Grid.toRows)
private def box12717_4_gram5_run0 : Option (Grid 12) := box12717_4_gram5_run0Rows.map Grid.ofRows
private theorem box12717_4_gram5_run0_eq : (box12717_4_gram1_right.bind (run row12717Orientation.signs 4 0x93a791a7a954a953)) = box12717_4_gram5_run0 := by decide +kernel

private theorem box12717_4_gram5_run : box12717_4_gram1_right.bind (run row12717Orientation.signs 4 0x93a791a7a954a953) = box12717_4_gram5_run0 :=
  box12717_4_gram5_run0_eq

private def box12717_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_4_gram5_run0 0 0 3 4 (63282851174668) false).map Grid.toRows)
private def box12717_4_gram5_left : Option (Grid 12) := box12717_4_gram5_leftRows.map Grid.ofRows
private theorem box12717_4_gram5_left_eq : splitChild? row12717Orientation.signs box12717_4_gram5_run0 0 0 3 4 (63282851174668) false = box12717_4_gram5_left := by decide +kernel

private def box12717_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_4_gram5_run0 0 0 3 4 (63282851174668) true).map Grid.toRows)
private def box12717_4_gram5_right : Option (Grid 12) := box12717_4_gram5_rightRows.map Grid.ofRows
private theorem box12717_4_gram5_right_eq : splitChild? row12717Orientation.signs box12717_4_gram5_run0 0 0 3 4 (63282851174668) true = box12717_4_gram5_right := by decide +kernel

private def box12717_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_4_gram5_left.bind (run row12717Orientation.signs 22 0x64306320321064b921a696a160a16471612060a221a0a073a054b4937093509390439031b398984391434031))).map Grid.toRows)
private def box12717_4_gram6_run0 : Option (Grid 12) := box12717_4_gram6_run0Rows.map Grid.ofRows
private theorem box12717_4_gram6_run0_eq : (box12717_4_gram5_left.bind (run row12717Orientation.signs 22 0x64306320321064b921a696a160a16471612060a221a0a073a054b4937093509390439031b398984391434031)) = box12717_4_gram6_run0 := by decide +kernel

private theorem box12717_4_gram6_run : box12717_4_gram5_left.bind (run row12717Orientation.signs 22 0x64306320321064b921a696a160a16471612060a221a0a073a054b4937093509390439031b398984391434031) = box12717_4_gram6_run0 :=
  box12717_4_gram6_run0_eq

def box12717_4_gram6 : Tree 12 := .close 22 0x64306320321064b921a696a160a16471612060a221a0a073a054b4937093509390439031b398984391434031
private theorem box12717_4_gram6_checked : box12717_4_gram6.checkToFrom row12717Orientation.signs (fun _ => false) box12717_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box12717_4_gram6_run (by decide +kernel)

private def box12717_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_4_gram5_right.bind (run row12717Orientation.signs 1 0x9341))).map Grid.toRows)
private def box12717_4_gram7_run0 : Option (Grid 12) := box12717_4_gram7_run0Rows.map Grid.ofRows
private theorem box12717_4_gram7_run0_eq : (box12717_4_gram5_right.bind (run row12717Orientation.signs 1 0x9341)) = box12717_4_gram7_run0 := by decide +kernel

private theorem box12717_4_gram7_run : box12717_4_gram5_right.bind (run row12717Orientation.signs 1 0x9341) = box12717_4_gram7_run0 :=
  box12717_4_gram7_run0_eq

def box12717_4_gram7 : Tree 12 := .close 1 0x9341
private theorem box12717_4_gram7_checked : box12717_4_gram7.checkToFrom row12717Orientation.signs (fun _ => false) box12717_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box12717_4_gram7_run (by decide +kernel)

def box12717_4_gram5 : Tree 12 := .split 4 0x93a791a7a954a953 3 4 (63282851174668) box12717_4_gram6 box12717_4_gram7
private theorem box12717_4_gram5_checked : box12717_4_gram5.checkToFrom row12717Orientation.signs (fun _ => false) box12717_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box12717_4_gram5_run box12717_4_gram5_left_eq box12717_4_gram5_right_eq box12717_4_gram6_checked box12717_4_gram7_checked

def box12717_4_gram1 : Tree 12 := .split 0 0x0 3 10 (-159850790940002) box12717_4_gram2 box12717_4_gram5
private theorem box12717_4_gram1_checked : box12717_4_gram1.checkToFrom row12717Orientation.signs (fun _ => false) box12717_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box12717_4_gram1_run box12717_4_gram1_left_eq box12717_4_gram1_right_eq box12717_4_gram2_checked box12717_4_gram5_checked

private def box12717_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_4_gram0_right.bind (run row12717Orientation.signs 16 0x21a551a421a3a273726363a2a362a132513272a132a13241a3212130327663a7))).map Grid.toRows)
private def box12717_4_gram8_run0 : Option (Grid 12) := box12717_4_gram8_run0Rows.map Grid.ofRows
private theorem box12717_4_gram8_run0_eq : (box12717_4_gram0_right.bind (run row12717Orientation.signs 16 0x21a551a421a3a273726363a2a362a132513272a132a13241a3212130327663a7)) = box12717_4_gram8_run0 := by decide +kernel

private theorem box12717_4_gram8_run : box12717_4_gram0_right.bind (run row12717Orientation.signs 16 0x21a551a421a3a273726363a2a362a132513272a132a13241a3212130327663a7) = box12717_4_gram8_run0 :=
  box12717_4_gram8_run0_eq

def box12717_4_gram8 : Tree 12 := .close 16 0x21a551a421a3a273726363a2a362a132513272a132a13241a3212130327663a7
private theorem box12717_4_gram8_checked : box12717_4_gram8.checkToFrom row12717Orientation.signs (fun _ => false) box12717_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box12717_4_gram8_run (by decide +kernel)

def box12717_4_gram0 : Tree 12 := .split 14 0x72a121303210b493213032102130321061a743955394954321303210 3 10 (-114066519206826) box12717_4_gram1 box12717_4_gram8
private theorem box12717_4_gram0_checked : box12717_4_gram0.checkToFrom row12717Orientation.signs (fun _ => false) box12717_4_start = true :=
  Tree.checkToFrom_split_eq box12717_4_gram0_run box12717_4_gram0_left_eq box12717_4_gram0_right_eq box12717_4_gram1_checked box12717_4_gram8_checked

def box12717_4 : CoherenceTree 12 := .box box12717_4_gram0

theorem box12717_4_checked : box12717_4.withAngles row12717Pattern row12717Orientation.signs row12717Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12717Pattern) (s := row12717Orientation.signs) (cuts := row12717Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box12717_4_gram0)
    box12717_4_start_eq box12717_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
