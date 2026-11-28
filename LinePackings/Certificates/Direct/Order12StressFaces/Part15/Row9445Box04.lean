module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9445Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9445Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9445 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9445_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9445Pattern row9445Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box9445_4_start : Option (Grid 12) := box9445_4_startRows.map Grid.ofRows
private theorem box9445_4_start_eq : (some (angleStart row9445Pattern row9445Cuts (208221114021707, 208590549928640))) = box9445_4_start := by decide +kernel

private def box9445_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9445_4_start.bind (run row9445Orientation.signs 23 0x21633210216332102163321021633240213043104031324043104031431040314310403132604310403143714361))).map Grid.toRows)
private def box9445_4_gram0_run0 : Option (Grid 12) := box9445_4_gram0_run0Rows.map Grid.ofRows
private theorem box9445_4_gram0_run0_eq : (box9445_4_start.bind (run row9445Orientation.signs 23 0x21633210216332102163321021633240213043104031324043104031431040314310403132604310403143714361)) = box9445_4_gram0_run0 := by decide +kernel

private theorem box9445_4_gram0_run : box9445_4_start.bind (run row9445Orientation.signs 23 0x21633210216332102163321021633240213043104031324043104031431040314310403132604310403143714361) = box9445_4_gram0_run0 :=
  box9445_4_gram0_run0_eq

private def box9445_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9445Orientation.signs box9445_4_gram0_run0 0 0 6 9 (-113678627559670) false).map Grid.toRows)
private def box9445_4_gram0_left : Option (Grid 12) := box9445_4_gram0_leftRows.map Grid.ofRows
private theorem box9445_4_gram0_left_eq : splitChild? row9445Orientation.signs box9445_4_gram0_run0 0 0 6 9 (-113678627559670) false = box9445_4_gram0_left := by decide +kernel

private def box9445_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9445Orientation.signs box9445_4_gram0_run0 0 0 6 9 (-113678627559670) true).map Grid.toRows)
private def box9445_4_gram0_right : Option (Grid 12) := box9445_4_gram0_rightRows.map Grid.ofRows
private theorem box9445_4_gram0_right_eq : splitChild? row9445Orientation.signs box9445_4_gram0_run0 0 0 6 9 (-113678627559670) true = box9445_4_gram0_right := by decide +kernel

private def box9445_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9445_4_gram0_left.bind (run row9445Orientation.signs 6 0x97b676b996b776b996323210))).map Grid.toRows)
private def box9445_4_gram1_run0 : Option (Grid 12) := box9445_4_gram1_run0Rows.map Grid.ofRows
private theorem box9445_4_gram1_run0_eq : (box9445_4_gram0_left.bind (run row9445Orientation.signs 6 0x97b676b996b776b996323210)) = box9445_4_gram1_run0 := by decide +kernel

private theorem box9445_4_gram1_run : box9445_4_gram0_left.bind (run row9445Orientation.signs 6 0x97b676b996b776b996323210) = box9445_4_gram1_run0 :=
  box9445_4_gram1_run0_eq

def box9445_4_gram1 : Tree 12 := .close 6 0x97b676b996b776b996323210
private theorem box9445_4_gram1_checked : box9445_4_gram1.checkToFrom row9445Orientation.signs (fun _ => false) box9445_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box9445_4_gram1_run (by decide +kernel)

private def box9445_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9445_4_gram0_right.bind (run row9445Orientation.signs 32 0x81642163613221303210b39821632130321021303210216332107263216321303210216381432130321087b9986421632130321076b9967421632130321074b9b4969674216321303210216321303210216321303210216321303210))).map Grid.toRows)
private def box9445_4_gram2_run0 : Option (Grid 12) := box9445_4_gram2_run0Rows.map Grid.ofRows
private theorem box9445_4_gram2_run0_eq : (box9445_4_gram0_right.bind (run row9445Orientation.signs 32 0x81642163613221303210b39821632130321021303210216332107263216321303210216381432130321087b9986421632130321076b9967421632130321074b9b4969674216321303210216321303210216321303210216321303210)) = box9445_4_gram2_run0 := by decide +kernel

private def box9445_4_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9445_4_gram2_run0.bind (run row9445Orientation.signs 14 0x81642163613221303210b39821632130321021303210216332107263))).map Grid.toRows)
private def box9445_4_gram2_run32 : Option (Grid 12) := box9445_4_gram2_run32Rows.map Grid.ofRows
private theorem box9445_4_gram2_run32_eq : (box9445_4_gram2_run0.bind (run row9445Orientation.signs 14 0x81642163613221303210b39821632130321021303210216332107263)) = box9445_4_gram2_run32 := by decide +kernel

private theorem box9445_4_gram2_run : box9445_4_gram0_right.bind (run row9445Orientation.signs 46 0x81642163613221303210b39821632130321021303210216332107263216321303210216381432130321087b9986421632130321076b9967421632130321074b9b4969674216321303210216321303210216321303210216321303210) = box9445_4_gram2_run32 :=
  run_from_eq row9445Orientation.signs 32 14 0x81642163613221303210b39821632130321021303210216332107263216321303210216381432130321087b9986421632130321076b9967421632130321074b9b4969674216321303210216321303210216321303210216321303210 box9445_4_gram2_run0_eq (box9445_4_gram2_run32_eq)

private def box9445_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9445Orientation.signs box9445_4_gram2_run32 0 0 6 9 (-84883980738035) false).map Grid.toRows)
private def box9445_4_gram2_left : Option (Grid 12) := box9445_4_gram2_leftRows.map Grid.ofRows
private theorem box9445_4_gram2_left_eq : splitChild? row9445Orientation.signs box9445_4_gram2_run32 0 0 6 9 (-84883980738035) false = box9445_4_gram2_left := by decide +kernel

private def box9445_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9445Orientation.signs box9445_4_gram2_run32 0 0 6 9 (-84883980738035) true).map Grid.toRows)
private def box9445_4_gram2_right : Option (Grid 12) := box9445_4_gram2_rightRows.map Grid.ofRows
private theorem box9445_4_gram2_right_eq : splitChild? row9445Orientation.signs box9445_4_gram2_run32 0 0 6 9 (-84883980738035) true = box9445_4_gram2_right := by decide +kernel

private def box9445_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9445_4_gram2_left.bind (run row9445Orientation.signs 32 0x82a772b68296b2a592a5a2958295a274829392637263326163212130321085ba93b7b37692a5a27461747263716321636132321087b976b974b9a9b8b3986398b4969864))).map Grid.toRows)
private def box9445_4_gram3_run0 : Option (Grid 12) := box9445_4_gram3_run0Rows.map Grid.ofRows
private theorem box9445_4_gram3_run0_eq : (box9445_4_gram2_left.bind (run row9445Orientation.signs 32 0x82a772b68296b2a592a5a2958295a274829392637263326163212130321085ba93b7b37692a5a27461747263716321636132321087b976b974b9a9b8b3986398b4969864)) = box9445_4_gram3_run0 := by decide +kernel

private def box9445_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9445_4_gram3_run0.bind (run row9445Orientation.signs 2 0x82a772b6))).map Grid.toRows)
private def box9445_4_gram3_run32 : Option (Grid 12) := box9445_4_gram3_run32Rows.map Grid.ofRows
private theorem box9445_4_gram3_run32_eq : (box9445_4_gram3_run0.bind (run row9445Orientation.signs 2 0x82a772b6)) = box9445_4_gram3_run32 := by decide +kernel

private theorem box9445_4_gram3_run : box9445_4_gram2_left.bind (run row9445Orientation.signs 34 0x82a772b68296b2a592a5a2958295a274829392637263326163212130321085ba93b7b37692a5a27461747263716321636132321087b976b974b9a9b8b3986398b4969864) = box9445_4_gram3_run32 :=
  run_from_eq row9445Orientation.signs 32 2 0x82a772b68296b2a592a5a2958295a274829392637263326163212130321085ba93b7b37692a5a27461747263716321636132321087b976b974b9a9b8b3986398b4969864 box9445_4_gram3_run0_eq (box9445_4_gram3_run32_eq)

def box9445_4_gram3 : Tree 12 := .close 34 0x82a772b68296b2a592a5a2958295a274829392637263326163212130321085ba93b7b37692a5a27461747263716321636132321087b976b974b9a9b8b3986398b4969864
private theorem box9445_4_gram3_checked : box9445_4_gram3.checkToFrom row9445Orientation.signs (fun _ => false) box9445_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box9445_4_gram3_run (by decide +kernel)

private def box9445_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9445_4_gram2_right.bind (run row9445Orientation.signs 30 0x312032a882a7a3878296729692a5a295a274876492632163726182312130321074b9a9b8639893b7b896b496b3767694986471832163613221303210))).map Grid.toRows)
private def box9445_4_gram4_run0 : Option (Grid 12) := box9445_4_gram4_run0Rows.map Grid.ofRows
private theorem box9445_4_gram4_run0_eq : (box9445_4_gram2_right.bind (run row9445Orientation.signs 30 0x312032a882a7a3878296729692a5a295a274876492632163726182312130321074b9a9b8639893b7b896b496b3767694986471832163613221303210)) = box9445_4_gram4_run0 := by decide +kernel

private theorem box9445_4_gram4_run : box9445_4_gram2_right.bind (run row9445Orientation.signs 30 0x312032a882a7a3878296729692a5a295a274876492632163726182312130321074b9a9b8639893b7b896b496b3767694986471832163613221303210) = box9445_4_gram4_run0 :=
  box9445_4_gram4_run0_eq

def box9445_4_gram4 : Tree 12 := .close 30 0x312032a882a7a3878296729692a5a295a274876492632163726182312130321074b9a9b8639893b7b896b496b3767694986471832163613221303210
private theorem box9445_4_gram4_checked : box9445_4_gram4.checkToFrom row9445Orientation.signs (fun _ => false) box9445_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box9445_4_gram4_run (by decide +kernel)

def box9445_4_gram2 : Tree 12 := .split 46 0x81642163613221303210b39821632130321021303210216332107263216321303210216381432130321087b9986421632130321076b9967421632130321074b9b4969674216321303210216321303210216321303210216321303210 6 9 (-84883980738035) box9445_4_gram3 box9445_4_gram4
private theorem box9445_4_gram2_checked : box9445_4_gram2.checkToFrom row9445Orientation.signs (fun _ => false) box9445_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box9445_4_gram2_run box9445_4_gram2_left_eq box9445_4_gram2_right_eq box9445_4_gram3_checked box9445_4_gram4_checked

def box9445_4_gram0 : Tree 12 := .split 23 0x21633210216332102163321021633240213043104031324043104031431040314310403132604310403143714361 6 9 (-113678627559670) box9445_4_gram1 box9445_4_gram2
private theorem box9445_4_gram0_checked : box9445_4_gram0.checkToFrom row9445Orientation.signs (fun _ => false) box9445_4_start = true :=
  Tree.checkToFrom_split_eq box9445_4_gram0_run box9445_4_gram0_left_eq box9445_4_gram0_right_eq box9445_4_gram1_checked box9445_4_gram2_checked

def box9445_4 : CoherenceTree 12 := .box box9445_4_gram0

theorem box9445_4_checked : box9445_4.withAngles row9445Pattern row9445Orientation.signs row9445Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9445Pattern) (s := row9445Orientation.signs) (cuts := row9445Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box9445_4_gram0)
    box9445_4_start_eq box9445_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
