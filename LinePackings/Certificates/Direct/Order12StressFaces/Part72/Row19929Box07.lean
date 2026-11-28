module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19929 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19929_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19929Pattern row19929Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box19929_7_start : Option (Grid 12) := box19929_7_startRows.map Grid.ofRows
private theorem box19929_7_start_eq : (some (angleStart row19929Pattern row19929Cuts (206743370393976, 207112806300908))) = box19929_7_start := by decide +kernel

private def box19929_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_7_start.bind (run row19929Orientation.signs 21 0x215360322130321086b9215363b221303210b253215390412130321063b8b2659174b083215321303210))).map Grid.toRows)
private def box19929_7_gram0_run0 : Option (Grid 12) := box19929_7_gram0_run0Rows.map Grid.ofRows
private theorem box19929_7_gram0_run0_eq : (box19929_7_start.bind (run row19929Orientation.signs 21 0x215360322130321086b9215363b221303210b253215390412130321063b8b2659174b083215321303210)) = box19929_7_gram0_run0 := by decide +kernel

private theorem box19929_7_gram0_run : box19929_7_start.bind (run row19929Orientation.signs 21 0x215360322130321086b9215363b221303210b253215390412130321063b8b2659174b083215321303210) = box19929_7_gram0_run0 :=
  box19929_7_gram0_run0_eq

private def box19929_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_7_gram0_run0 0 0 0 10 (-72865515725705) false).map Grid.toRows)
private def box19929_7_gram0_left : Option (Grid 12) := box19929_7_gram0_leftRows.map Grid.ofRows
private theorem box19929_7_gram0_left_eq : splitChild? row19929Orientation.signs box19929_7_gram0_run0 0 0 0 10 (-72865515725705) false = box19929_7_gram0_left := by decide +kernel

private def box19929_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_7_gram0_run0 0 0 0 10 (-72865515725705) true).map Grid.toRows)
private def box19929_7_gram0_right : Option (Grid 12) := box19929_7_gram0_rightRows.map Grid.ofRows
private theorem box19929_7_gram0_right_eq : splitChild? row19929Orientation.signs box19929_7_gram0_run0 0 0 0 10 (-72865515725705) true = box19929_7_gram0_right := by decide +kernel

private def box19929_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_7_gram0_left.bind (run row19929Orientation.signs 32 0xa38770a3a873a38772a6a8b3a2b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a87363b2a387a8b3a8733210a387a8b3a873b25321303210a387a8b3215321303210a387))).map Grid.toRows)
private def box19929_7_gram1_run0 : Option (Grid 12) := box19929_7_gram1_run0Rows.map Grid.ofRows
private theorem box19929_7_gram1_run0_eq : (box19929_7_gram0_left.bind (run row19929Orientation.signs 32 0xa38770a3a873a38772a6a8b3a2b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a87363b2a387a8b3a8733210a387a8b3a873b25321303210a387a8b3215321303210a387)) = box19929_7_gram1_run0 := by decide +kernel

private def box19929_7_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_7_gram1_run0.bind (run row19929Orientation.signs 5 0xa38770a3a873a38772a6))).map Grid.toRows)
private def box19929_7_gram1_run32 : Option (Grid 12) := box19929_7_gram1_run32Rows.map Grid.ofRows
private theorem box19929_7_gram1_run32_eq : (box19929_7_gram1_run0.bind (run row19929Orientation.signs 5 0xa38770a3a873a38772a6)) = box19929_7_gram1_run32 := by decide +kernel

private theorem box19929_7_gram1_run : box19929_7_gram0_left.bind (run row19929Orientation.signs 37 0xa38770a3a873a38772a6a8b3a2b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a87363b2a387a8b3a8733210a387a8b3a873b25321303210a387a8b3215321303210a387) = box19929_7_gram1_run32 :=
  run_from_eq row19929Orientation.signs 32 5 0xa38770a3a873a38772a6a8b3a2b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a87363b2a387a8b3a8733210a387a8b3a873b25321303210a387a8b3215321303210a387 box19929_7_gram1_run0_eq (box19929_7_gram1_run32_eq)

private def box19929_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_7_gram1_run32 0 0 0 7 (135915033967657) false).map Grid.toRows)
private def box19929_7_gram1_left : Option (Grid 12) := box19929_7_gram1_leftRows.map Grid.ofRows
private theorem box19929_7_gram1_left_eq : splitChild? row19929Orientation.signs box19929_7_gram1_run32 0 0 0 7 (135915033967657) false = box19929_7_gram1_left := by decide +kernel

private def box19929_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_7_gram1_run32 0 0 0 7 (135915033967657) true).map Grid.toRows)
private def box19929_7_gram1_right : Option (Grid 12) := box19929_7_gram1_rightRows.map Grid.ofRows
private theorem box19929_7_gram1_right_eq : splitChild? row19929Orientation.signs box19929_7_gram1_run32 0 0 0 7 (135915033967657) true = box19929_7_gram1_right := by decide +kernel

private def box19929_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_7_gram1_left.bind (run row19929Orientation.signs 12 0x30a7a387a087a8b0a87080a7b08770a3a0738073b7327230))).map Grid.toRows)
private def box19929_7_gram2_run0 : Option (Grid 12) := box19929_7_gram2_run0Rows.map Grid.ofRows
private theorem box19929_7_gram2_run0_eq : (box19929_7_gram1_left.bind (run row19929Orientation.signs 12 0x30a7a387a087a8b0a87080a7b08770a3a0738073b7327230)) = box19929_7_gram2_run0 := by decide +kernel

private theorem box19929_7_gram2_run : box19929_7_gram1_left.bind (run row19929Orientation.signs 12 0x30a7a387a087a8b0a87080a7b08770a3a0738073b7327230) = box19929_7_gram2_run0 :=
  box19929_7_gram2_run0_eq

def box19929_7_gram2 : Tree 12 := .close 12 0x30a7a387a087a8b0a87080a7b08770a3a0738073b7327230
private theorem box19929_7_gram2_checked : box19929_7_gram2.checkToFrom row19929Orientation.signs (fun _ => false) box19929_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box19929_7_gram2_run (by decide +kernel)

private def box19929_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_7_gram1_right.bind (run row19929Orientation.signs 4 0x612060b2b0a3a8b3))).map Grid.toRows)
private def box19929_7_gram3_run0 : Option (Grid 12) := box19929_7_gram3_run0Rows.map Grid.ofRows
private theorem box19929_7_gram3_run0_eq : (box19929_7_gram1_right.bind (run row19929Orientation.signs 4 0x612060b2b0a3a8b3)) = box19929_7_gram3_run0 := by decide +kernel

private theorem box19929_7_gram3_run : box19929_7_gram1_right.bind (run row19929Orientation.signs 4 0x612060b2b0a3a8b3) = box19929_7_gram3_run0 :=
  box19929_7_gram3_run0_eq

private def box19929_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_7_gram3_run0 0 0 0 10 (-139989161013307) false).map Grid.toRows)
private def box19929_7_gram3_left : Option (Grid 12) := box19929_7_gram3_leftRows.map Grid.ofRows
private theorem box19929_7_gram3_left_eq : splitChild? row19929Orientation.signs box19929_7_gram3_run0 0 0 0 10 (-139989161013307) false = box19929_7_gram3_left := by decide +kernel

private def box19929_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_7_gram3_run0 0 0 0 10 (-139989161013307) true).map Grid.toRows)
private def box19929_7_gram3_right : Option (Grid 12) := box19929_7_gram3_rightRows.map Grid.ofRows
private theorem box19929_7_gram3_right_eq : splitChild? row19929Orientation.signs box19929_7_gram3_run0 0 0 0 10 (-139989161013307) true = box19929_7_gram3_right := by decide +kernel

private def box19929_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_7_gram3_left.bind (run row19929Orientation.signs 22 0x321032b921a6a296619492b3918393b2b9806480612090b260b2906260ba92a6b9a4b0a3a971b4a0a180a230))).map Grid.toRows)
private def box19929_7_gram4_run0 : Option (Grid 12) := box19929_7_gram4_run0Rows.map Grid.ofRows
private theorem box19929_7_gram4_run0_eq : (box19929_7_gram3_left.bind (run row19929Orientation.signs 22 0x321032b921a6a296619492b3918393b2b9806480612090b260b2906260ba92a6b9a4b0a3a971b4a0a180a230)) = box19929_7_gram4_run0 := by decide +kernel

private theorem box19929_7_gram4_run : box19929_7_gram3_left.bind (run row19929Orientation.signs 22 0x321032b921a6a296619492b3918393b2b9806480612090b260b2906260ba92a6b9a4b0a3a971b4a0a180a230) = box19929_7_gram4_run0 :=
  box19929_7_gram4_run0_eq

def box19929_7_gram4 : Tree 12 := .close 22 0x321032b921a6a296619492b3918393b2b9806480612090b260b2906260ba92a6b9a4b0a3a971b4a0a180a230
private theorem box19929_7_gram4_checked : box19929_7_gram4.checkToFrom row19929Orientation.signs (fun _ => false) box19929_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box19929_7_gram4_run (by decide +kernel)

private theorem box19929_7_gram5_run : box19929_7_gram3_right.bind (run row19929Orientation.signs 0 0x0) = box19929_7_gram3_right :=
  run_from_zero row19929Orientation.signs 0 box19929_7_gram3_right

private def box19929_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_7_gram3_right 0 0 0 7 (171513920134282) false).map Grid.toRows)
private def box19929_7_gram5_left : Option (Grid 12) := box19929_7_gram5_leftRows.map Grid.ofRows
private theorem box19929_7_gram5_left_eq : splitChild? row19929Orientation.signs box19929_7_gram3_right 0 0 0 7 (171513920134282) false = box19929_7_gram5_left := by decide +kernel

private def box19929_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_7_gram3_right 0 0 0 7 (171513920134282) true).map Grid.toRows)
private def box19929_7_gram5_right : Option (Grid 12) := box19929_7_gram5_rightRows.map Grid.ofRows
private theorem box19929_7_gram5_right_eq : splitChild? row19929Orientation.signs box19929_7_gram3_right 0 0 0 7 (171513920134282) true = box19929_7_gram5_right := by decide +kernel

private def box19929_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_7_gram5_left.bind (run row19929Orientation.signs 32 0x7641618081608610761060a76174816360b276916471637176a0869090a661a46074b0a3a98360b27691647176a0a18061806120a387a187a08761949074b0a360b2a8b06480a87084708170a38790879174b0838073a8707130))).map Grid.toRows)
private def box19929_7_gram6_run0 : Option (Grid 12) := box19929_7_gram6_run0Rows.map Grid.ofRows
private theorem box19929_7_gram6_run0_eq : (box19929_7_gram5_left.bind (run row19929Orientation.signs 32 0x7641618081608610761060a76174816360b276916471637176a0869090a661a46074b0a3a98360b27691647176a0a18061806120a387a187a08761949074b0a360b2a8b06480a87084708170a38790879174b0838073a8707130)) = box19929_7_gram6_run0 := by decide +kernel

private def box19929_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_7_gram6_run0.bind (run row19929Orientation.signs 13 0x7641618081608610761060a76174816360b276916471637176a0))).map Grid.toRows)
private def box19929_7_gram6_run32 : Option (Grid 12) := box19929_7_gram6_run32Rows.map Grid.ofRows
private theorem box19929_7_gram6_run32_eq : (box19929_7_gram6_run0.bind (run row19929Orientation.signs 13 0x7641618081608610761060a76174816360b276916471637176a0)) = box19929_7_gram6_run32 := by decide +kernel

private theorem box19929_7_gram6_run : box19929_7_gram5_left.bind (run row19929Orientation.signs 45 0x7641618081608610761060a76174816360b276916471637176a0869090a661a46074b0a3a98360b27691647176a0a18061806120a387a187a08761949074b0a360b2a8b06480a87084708170a38790879174b0838073a8707130) = box19929_7_gram6_run32 :=
  run_from_eq row19929Orientation.signs 32 13 0x7641618081608610761060a76174816360b276916471637176a0869090a661a46074b0a3a98360b27691647176a0a18061806120a387a187a08761949074b0a360b2a8b06480a87084708170a38790879174b0838073a8707130 box19929_7_gram6_run0_eq (box19929_7_gram6_run32_eq)

def box19929_7_gram6 : Tree 12 := .close 45 0x7641618081608610761060a76174816360b276916471637176a0869090a661a46074b0a3a98360b27691647176a0a18061806120a387a187a08761949074b0a360b2a8b06480a87084708170a38790879174b0838073a8707130
private theorem box19929_7_gram6_checked : box19929_7_gram6.checkToFrom row19929Orientation.signs (fun _ => false) box19929_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box19929_7_gram6_run (by decide +kernel)

private def box19929_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_7_gram5_right.bind (run row19929Orientation.signs 18 0x60818691a187619464819381438190818471648061808130908761949174807381707130))).map Grid.toRows)
private def box19929_7_gram7_run0 : Option (Grid 12) := box19929_7_gram7_run0Rows.map Grid.ofRows
private theorem box19929_7_gram7_run0_eq : (box19929_7_gram5_right.bind (run row19929Orientation.signs 18 0x60818691a187619464819381438190818471648061808130908761949174807381707130)) = box19929_7_gram7_run0 := by decide +kernel

private theorem box19929_7_gram7_run : box19929_7_gram5_right.bind (run row19929Orientation.signs 18 0x60818691a187619464819381438190818471648061808130908761949174807381707130) = box19929_7_gram7_run0 :=
  box19929_7_gram7_run0_eq

private def box19929_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_7_gram7_run0 0 0 0 10 (-106427338369506) false).map Grid.toRows)
private def box19929_7_gram7_left : Option (Grid 12) := box19929_7_gram7_leftRows.map Grid.ofRows
private theorem box19929_7_gram7_left_eq : splitChild? row19929Orientation.signs box19929_7_gram7_run0 0 0 0 10 (-106427338369506) false = box19929_7_gram7_left := by decide +kernel

private def box19929_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_7_gram7_run0 0 0 0 10 (-106427338369506) true).map Grid.toRows)
private def box19929_7_gram7_right : Option (Grid 12) := box19929_7_gram7_rightRows.map Grid.ofRows
private theorem box19929_7_gram7_right_eq : splitChild? row19929Orientation.signs box19929_7_gram7_run0 0 0 0 10 (-106427338369506) true = box19929_7_gram7_right := by decide +kernel

private def box19929_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_7_gram7_left.bind (run row19929Orientation.signs 32 0x3041403143214380846086402130321042a621a6a296409660946184a2b3906286916081408192b084906490b980a180a1876174b062906286917691608192b086a076a0b98092a660946174a8b39062869176916081a87192b076a0b9806480a1806180a38790a661a46094a8b3a2b3b0a3a98390628691608192b0b9806480a1806180a387a18792a690a661a4a8b3a2b3b0a3a98360b286916081a871a1806180a387b98661a4b0a3a8716480a940a130))).map Grid.toRows)
private def box19929_7_gram8_run0 : Option (Grid 12) := box19929_7_gram8_run0Rows.map Grid.ofRows
private theorem box19929_7_gram8_run0_eq : (box19929_7_gram7_left.bind (run row19929Orientation.signs 32 0x3041403143214380846086402130321042a621a6a296409660946184a2b3906286916081408192b084906490b980a180a1876174b062906286917691608192b086a076a0b98092a660946174a8b39062869176916081a87192b076a0b9806480a1806180a38790a661a46094a8b3a2b3b0a3a98390628691608192b0b9806480a1806180a387a18792a690a661a4a8b3a2b3b0a3a98360b286916081a871a1806180a387b98661a4b0a3a8716480a940a130)) = box19929_7_gram8_run0 := by decide +kernel

private def box19929_7_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_7_gram8_run0.bind (run row19929Orientation.signs 32 0x3041403143214380846086402130321042a621a6a296409660946184a2b3906286916081408192b084906490b980a180a1876174b062906286917691608192b086a076a0b98092a660946174a8b39062869176916081a87192b076a0b9806480a1806180a38790a661a46094a8b3a2b3b0a3))).map Grid.toRows)
private def box19929_7_gram8_run32 : Option (Grid 12) := box19929_7_gram8_run32Rows.map Grid.ofRows
private theorem box19929_7_gram8_run32_eq : (box19929_7_gram8_run0.bind (run row19929Orientation.signs 32 0x3041403143214380846086402130321042a621a6a296409660946184a2b3906286916081408192b084906490b980a180a1876174b062906286917691608192b086a076a0b98092a660946174a8b39062869176916081a87192b076a0b9806480a1806180a38790a661a46094a8b3a2b3b0a3)) = box19929_7_gram8_run32 := by decide +kernel

private def box19929_7_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_7_gram8_run32.bind (run row19929Orientation.signs 25 0x3041403143214380846086402130321042a621a6a296409660946184a2b3906286916081408192b084906490b980a180a187))).map Grid.toRows)
private def box19929_7_gram8_run64 : Option (Grid 12) := box19929_7_gram8_run64Rows.map Grid.ofRows
private theorem box19929_7_gram8_run64_eq : (box19929_7_gram8_run32.bind (run row19929Orientation.signs 25 0x3041403143214380846086402130321042a621a6a296409660946184a2b3906286916081408192b084906490b980a180a187)) = box19929_7_gram8_run64 := by decide +kernel

private theorem box19929_7_gram8_run : box19929_7_gram7_left.bind (run row19929Orientation.signs 89 0x3041403143214380846086402130321042a621a6a296409660946184a2b3906286916081408192b084906490b980a180a1876174b062906286917691608192b086a076a0b98092a660946174a8b39062869176916081a87192b076a0b9806480a1806180a38790a661a46094a8b3a2b3b0a3a98390628691608192b0b9806480a1806180a387a18792a690a661a4a8b3a2b3b0a3a98360b286916081a871a1806180a387b98661a4b0a3a8716480a940a130) = box19929_7_gram8_run64 :=
  run_from_eq row19929Orientation.signs 32 57 0x3041403143214380846086402130321042a621a6a296409660946184a2b3906286916081408192b084906490b980a180a1876174b062906286917691608192b086a076a0b98092a660946174a8b39062869176916081a87192b076a0b9806480a1806180a38790a661a46094a8b3a2b3b0a3a98390628691608192b0b9806480a1806180a387a18792a690a661a4a8b3a2b3b0a3a98360b286916081a871a1806180a387b98661a4b0a3a8716480a940a130 box19929_7_gram8_run0_eq (run_from_eq row19929Orientation.signs 32 25 0x3041403143214380846086402130321042a621a6a296409660946184a2b3906286916081408192b084906490b980a180a1876174b062906286917691608192b086a076a0b98092a660946174a8b39062869176916081a87192b076a0b9806480a1806180a38790a661a46094a8b3a2b3b0a3 box19929_7_gram8_run32_eq (box19929_7_gram8_run64_eq))

def box19929_7_gram8 : Tree 12 := .close 89 0x3041403143214380846086402130321042a621a6a296409660946184a2b3906286916081408192b084906490b980a180a1876174b062906286917691608192b086a076a0b98092a660946174a8b39062869176916081a87192b076a0b9806480a1806180a38790a661a46094a8b3a2b3b0a3a98390628691608192b0b9806480a1806180a387a18792a690a661a4a8b3a2b3b0a3a98360b286916081a871a1806180a387b98661a4b0a3a8716480a940a130
private theorem box19929_7_gram8_checked : box19929_7_gram8.checkToFrom row19929Orientation.signs (fun _ => false) box19929_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box19929_7_gram8_run (by decide +kernel)

private def box19929_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_7_gram7_right.bind (run row19929Orientation.signs 24 0x432143b0b4a02130321042a621a640a6a2b3b25360b2b062608132a0a260861061a460a4b0a3869164a064806180a130))).map Grid.toRows)
private def box19929_7_gram9_run0 : Option (Grid 12) := box19929_7_gram9_run0Rows.map Grid.ofRows
private theorem box19929_7_gram9_run0_eq : (box19929_7_gram7_right.bind (run row19929Orientation.signs 24 0x432143b0b4a02130321042a621a640a6a2b3b25360b2b062608132a0a260861061a460a4b0a3869164a064806180a130)) = box19929_7_gram9_run0 := by decide +kernel

private theorem box19929_7_gram9_run : box19929_7_gram7_right.bind (run row19929Orientation.signs 24 0x432143b0b4a02130321042a621a640a6a2b3b25360b2b062608132a0a260861061a460a4b0a3869164a064806180a130) = box19929_7_gram9_run0 :=
  box19929_7_gram9_run0_eq

def box19929_7_gram9 : Tree 12 := .close 24 0x432143b0b4a02130321042a621a640a6a2b3b25360b2b062608132a0a260861061a460a4b0a3869164a064806180a130
private theorem box19929_7_gram9_checked : box19929_7_gram9.checkToFrom row19929Orientation.signs (fun _ => false) box19929_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box19929_7_gram9_run (by decide +kernel)

def box19929_7_gram7 : Tree 12 := .split 18 0x60818691a187619464819381438190818471648061808130908761949174807381707130 0 10 (-106427338369506) box19929_7_gram8 box19929_7_gram9
private theorem box19929_7_gram7_checked : box19929_7_gram7.checkToFrom row19929Orientation.signs (fun _ => false) box19929_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box19929_7_gram7_run box19929_7_gram7_left_eq box19929_7_gram7_right_eq box19929_7_gram8_checked box19929_7_gram9_checked

def box19929_7_gram5 : Tree 12 := .split 0 0x0 0 7 (171513920134282) box19929_7_gram6 box19929_7_gram7
private theorem box19929_7_gram5_checked : box19929_7_gram5.checkToFrom row19929Orientation.signs (fun _ => false) box19929_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box19929_7_gram5_run box19929_7_gram5_left_eq box19929_7_gram5_right_eq box19929_7_gram6_checked box19929_7_gram7_checked

def box19929_7_gram3 : Tree 12 := .split 4 0x612060b2b0a3a8b3 0 10 (-139989161013307) box19929_7_gram4 box19929_7_gram5
private theorem box19929_7_gram3_checked : box19929_7_gram3.checkToFrom row19929Orientation.signs (fun _ => false) box19929_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box19929_7_gram3_run box19929_7_gram3_left_eq box19929_7_gram3_right_eq box19929_7_gram4_checked box19929_7_gram5_checked

def box19929_7_gram1 : Tree 12 := .split 37 0xa38770a3a873a38772a6a8b3a2b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a87363b2a387a8b3a8733210a387a8b3a873b25321303210a387a8b3215321303210a387 0 7 (135915033967657) box19929_7_gram2 box19929_7_gram3
private theorem box19929_7_gram1_checked : box19929_7_gram1.checkToFrom row19929Orientation.signs (fun _ => false) box19929_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box19929_7_gram1_run box19929_7_gram1_left_eq box19929_7_gram1_right_eq box19929_7_gram2_checked box19929_7_gram3_checked

private def box19929_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_7_gram0_right.bind (run row19929Orientation.signs 32 0x72a6a2b3a387a8b3a873a387a8b3a873a387a8b3a873b132213061203210a387a8b370a3a87321533210a387a8b382b3a873b25321303210a387a8b3a873215363b260b221303210a387a8b3a873b2532153b051502121303210a387a8b3215321303210a387a8b32153b13221303210))).map Grid.toRows)
private def box19929_7_gram10_run0 : Option (Grid 12) := box19929_7_gram10_run0Rows.map Grid.ofRows
private theorem box19929_7_gram10_run0_eq : (box19929_7_gram0_right.bind (run row19929Orientation.signs 32 0x72a6a2b3a387a8b3a873a387a8b3a873a387a8b3a873b132213061203210a387a8b370a3a87321533210a387a8b382b3a873b25321303210a387a8b3a873215363b260b221303210a387a8b3a873b2532153b051502121303210a387a8b3215321303210a387a8b32153b13221303210)) = box19929_7_gram10_run0 := by decide +kernel

private def box19929_7_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_7_gram10_run0.bind (run row19929Orientation.signs 24 0x72a6a2b3a387a8b3a873a387a8b3a873a387a8b3a873b132213061203210a387a8b370a3a87321533210a387a8b382b3))).map Grid.toRows)
private def box19929_7_gram10_run32 : Option (Grid 12) := box19929_7_gram10_run32Rows.map Grid.ofRows
private theorem box19929_7_gram10_run32_eq : (box19929_7_gram10_run0.bind (run row19929Orientation.signs 24 0x72a6a2b3a387a8b3a873a387a8b3a873a387a8b3a873b132213061203210a387a8b370a3a87321533210a387a8b382b3)) = box19929_7_gram10_run32 := by decide +kernel

private theorem box19929_7_gram10_run : box19929_7_gram0_right.bind (run row19929Orientation.signs 56 0x72a6a2b3a387a8b3a873a387a8b3a873a387a8b3a873b132213061203210a387a8b370a3a87321533210a387a8b382b3a873b25321303210a387a8b3a873215363b260b221303210a387a8b3a873b2532153b051502121303210a387a8b3215321303210a387a8b32153b13221303210) = box19929_7_gram10_run32 :=
  run_from_eq row19929Orientation.signs 32 24 0x72a6a2b3a387a8b3a873a387a8b3a873a387a8b3a873b132213061203210a387a8b370a3a87321533210a387a8b382b3a873b25321303210a387a8b3a873215363b260b221303210a387a8b3a873b2532153b051502121303210a387a8b3215321303210a387a8b32153b13221303210 box19929_7_gram10_run0_eq (box19929_7_gram10_run32_eq)

private def box19929_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_7_gram10_run32 0 0 0 7 (110578275597621) false).map Grid.toRows)
private def box19929_7_gram10_left : Option (Grid 12) := box19929_7_gram10_leftRows.map Grid.ofRows
private theorem box19929_7_gram10_left_eq : splitChild? row19929Orientation.signs box19929_7_gram10_run32 0 0 0 7 (110578275597621) false = box19929_7_gram10_left := by decide +kernel

private def box19929_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_7_gram10_run32 0 0 0 7 (110578275597621) true).map Grid.toRows)
private def box19929_7_gram10_right : Option (Grid 12) := box19929_7_gram10_rightRows.map Grid.ofRows
private theorem box19929_7_gram10_right_eq : splitChild? row19929Orientation.signs box19929_7_gram10_run32 0 0 0 7 (110578275597621) true = box19929_7_gram10_right := by decide +kernel

private def box19929_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_7_gram10_left.bind (run row19929Orientation.signs 29 0x6174718361838673816363b281b263727632647081707640721072b870b860b2b732b051647072b8b187b087619476a38273b732647081707230))).map Grid.toRows)
private def box19929_7_gram11_run0 : Option (Grid 12) := box19929_7_gram11_run0Rows.map Grid.ofRows
private theorem box19929_7_gram11_run0_eq : (box19929_7_gram10_left.bind (run row19929Orientation.signs 29 0x6174718361838673816363b281b263727632647081707640721072b870b860b2b732b051647072b8b187b087619476a38273b732647081707230)) = box19929_7_gram11_run0 := by decide +kernel

private theorem box19929_7_gram11_run : box19929_7_gram10_left.bind (run row19929Orientation.signs 29 0x6174718361838673816363b281b263727632647081707640721072b870b860b2b732b051647072b8b187b087619476a38273b732647081707230) = box19929_7_gram11_run0 :=
  box19929_7_gram11_run0_eq

def box19929_7_gram11 : Tree 12 := .close 29 0x6174718361838673816363b281b263727632647081707640721072b870b860b2b732b051647072b8b187b087619476a38273b732647081707230
private theorem box19929_7_gram11_checked : box19929_7_gram11.checkToFrom row19929Orientation.signs (fun _ => false) box19929_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box19929_7_gram11_run (by decide +kernel)

private def box19929_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_7_gram10_right.bind (run row19929Orientation.signs 18 0x60a4a0b360b2b062648060a4b0a360b2b062a06260a4648060b284a0b0a3b083a0738073))).map Grid.toRows)
private def box19929_7_gram12_run0 : Option (Grid 12) := box19929_7_gram12_run0Rows.map Grid.ofRows
private theorem box19929_7_gram12_run0_eq : (box19929_7_gram10_right.bind (run row19929Orientation.signs 18 0x60a4a0b360b2b062648060a4b0a360b2b062a06260a4648060b284a0b0a3b083a0738073)) = box19929_7_gram12_run0 := by decide +kernel

private theorem box19929_7_gram12_run : box19929_7_gram10_right.bind (run row19929Orientation.signs 18 0x60a4a0b360b2b062648060a4b0a360b2b062a06260a4648060b284a0b0a3b083a0738073) = box19929_7_gram12_run0 :=
  box19929_7_gram12_run0_eq

def box19929_7_gram12 : Tree 12 := .close 18 0x60a4a0b360b2b062648060a4b0a360b2b062a06260a4648060b284a0b0a3b083a0738073
private theorem box19929_7_gram12_checked : box19929_7_gram12.checkToFrom row19929Orientation.signs (fun _ => false) box19929_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box19929_7_gram12_run (by decide +kernel)

def box19929_7_gram10 : Tree 12 := .split 56 0x72a6a2b3a387a8b3a873a387a8b3a873a387a8b3a873b132213061203210a387a8b370a3a87321533210a387a8b382b3a873b25321303210a387a8b3a873215363b260b221303210a387a8b3a873b2532153b051502121303210a387a8b3215321303210a387a8b32153b13221303210 0 7 (110578275597621) box19929_7_gram11 box19929_7_gram12
private theorem box19929_7_gram10_checked : box19929_7_gram10.checkToFrom row19929Orientation.signs (fun _ => false) box19929_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box19929_7_gram10_run box19929_7_gram10_left_eq box19929_7_gram10_right_eq box19929_7_gram11_checked box19929_7_gram12_checked

def box19929_7_gram0 : Tree 12 := .split 21 0x215360322130321086b9215363b221303210b253215390412130321063b8b2659174b083215321303210 0 10 (-72865515725705) box19929_7_gram1 box19929_7_gram10
private theorem box19929_7_gram0_checked : box19929_7_gram0.checkToFrom row19929Orientation.signs (fun _ => false) box19929_7_start = true :=
  Tree.checkToFrom_split_eq box19929_7_gram0_run box19929_7_gram0_left_eq box19929_7_gram0_right_eq box19929_7_gram1_checked box19929_7_gram10_checked

def box19929_7 : CoherenceTree 12 := .box box19929_7_gram0

theorem box19929_7_checked : box19929_7.withAngles row19929Pattern row19929Orientation.signs row19929Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19929Pattern) (s := row19929Orientation.signs) (cuts := row19929Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box19929_7_gram0)
    box19929_7_start_eq box19929_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
