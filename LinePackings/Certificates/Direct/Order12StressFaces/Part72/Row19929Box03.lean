module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19929 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19929_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19929Pattern row19929Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box19929_3_start : Option (Grid 12) := box19929_3_startRows.map Grid.ofRows
private theorem box19929_3_start_eq : (some (angleStart row19929Pattern row19929Cuts (205265626766245, 205635062673177))) = box19929_3_start := by decide +kernel

private def box19929_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_3_start.bind (run row19929Orientation.signs 32 0xa153215360b2b051502121303210a387a8b3a5b3a387a8b3a873a387a8b3a873b132603221303210a387a8b3a873b253215363b221303210a387a8b3a873b25321532130321086b963b8a387b2659174a8b3b0832153))).map Grid.toRows)
private def box19929_3_gram0_run0 : Option (Grid 12) := box19929_3_gram0_run0Rows.map Grid.ofRows
private theorem box19929_3_gram0_run0_eq : (box19929_3_start.bind (run row19929Orientation.signs 32 0xa153215360b2b051502121303210a387a8b3a5b3a387a8b3a873a387a8b3a873b132603221303210a387a8b3a873b253215363b221303210a387a8b3a873b25321532130321086b963b8a387b2659174a8b3b0832153)) = box19929_3_gram0_run0 := by decide +kernel

private def box19929_3_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_3_gram0_run0.bind (run row19929Orientation.signs 11 0xa153215360b2b051502121303210a387a8b3a5b3a387))).map Grid.toRows)
private def box19929_3_gram0_run32 : Option (Grid 12) := box19929_3_gram0_run32Rows.map Grid.ofRows
private theorem box19929_3_gram0_run32_eq : (box19929_3_gram0_run0.bind (run row19929Orientation.signs 11 0xa153215360b2b051502121303210a387a8b3a5b3a387)) = box19929_3_gram0_run32 := by decide +kernel

private theorem box19929_3_gram0_run : box19929_3_start.bind (run row19929Orientation.signs 43 0xa153215360b2b051502121303210a387a8b3a5b3a387a8b3a873a387a8b3a873b132603221303210a387a8b3a873b253215363b221303210a387a8b3a873b25321532130321086b963b8a387b2659174a8b3b0832153) = box19929_3_gram0_run32 :=
  run_from_eq row19929Orientation.signs 32 11 0xa153215360b2b051502121303210a387a8b3a5b3a387a8b3a873a387a8b3a873b132603221303210a387a8b3a873b253215363b221303210a387a8b3a873b25321532130321086b963b8a387b2659174a8b3b0832153 box19929_3_gram0_run0_eq (box19929_3_gram0_run32_eq)

private def box19929_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_3_gram0_run32 0 0 0 10 (-79765222373763) false).map Grid.toRows)
private def box19929_3_gram0_left : Option (Grid 12) := box19929_3_gram0_leftRows.map Grid.ofRows
private theorem box19929_3_gram0_left_eq : splitChild? row19929Orientation.signs box19929_3_gram0_run32 0 0 0 10 (-79765222373763) false = box19929_3_gram0_left := by decide +kernel

private def box19929_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_3_gram0_run32 0 0 0 10 (-79765222373763) true).map Grid.toRows)
private def box19929_3_gram0_right : Option (Grid 12) := box19929_3_gram0_rightRows.map Grid.ofRows
private theorem box19929_3_gram0_right_eq : splitChild? row19929Orientation.signs box19929_3_gram0_run32 0 0 0 10 (-79765222373763) true = box19929_3_gram0_right := by decide +kernel

private def box19929_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_3_gram0_left.bind (run row19929Orientation.signs 32 0x70a3423143baa38772a642a67694a8b3a2b3a8736480a387a8b384b0b46063b260b2b0516480b25360b2b132b05184b0b460213061203210a873b253215360b2b132b051648021303210a387a873b253215360b2b13221303210a387a8b3a873b253215321303210))).map Grid.toRows)
private def box19929_3_gram1_run0 : Option (Grid 12) := box19929_3_gram1_run0Rows.map Grid.ofRows
private theorem box19929_3_gram1_run0_eq : (box19929_3_gram0_left.bind (run row19929Orientation.signs 32 0x70a3423143baa38772a642a67694a8b3a2b3a8736480a387a8b384b0b46063b260b2b0516480b25360b2b132b05184b0b460213061203210a873b253215360b2b132b051648021303210a387a873b253215360b2b13221303210a387a8b3a873b253215321303210)) = box19929_3_gram1_run0 := by decide +kernel

private def box19929_3_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_3_gram1_run0.bind (run row19929Orientation.signs 20 0x70a3423143baa38772a642a67694a8b3a2b3a8736480a387a8b384b0b46063b260b2b0516480b253))).map Grid.toRows)
private def box19929_3_gram1_run32 : Option (Grid 12) := box19929_3_gram1_run32Rows.map Grid.ofRows
private theorem box19929_3_gram1_run32_eq : (box19929_3_gram1_run0.bind (run row19929Orientation.signs 20 0x70a3423143baa38772a642a67694a8b3a2b3a8736480a387a8b384b0b46063b260b2b0516480b253)) = box19929_3_gram1_run32 := by decide +kernel

private theorem box19929_3_gram1_run : box19929_3_gram0_left.bind (run row19929Orientation.signs 52 0x70a3423143baa38772a642a67694a8b3a2b3a8736480a387a8b384b0b46063b260b2b0516480b25360b2b132b05184b0b460213061203210a873b253215360b2b132b051648021303210a387a873b253215360b2b13221303210a387a8b3a873b253215321303210) = box19929_3_gram1_run32 :=
  run_from_eq row19929Orientation.signs 32 20 0x70a3423143baa38772a642a67694a8b3a2b3a8736480a387a8b384b0b46063b260b2b0516480b25360b2b132b05184b0b460213061203210a873b253215360b2b132b051648021303210a387a873b253215360b2b13221303210a387a8b3a873b253215321303210 box19929_3_gram1_run0_eq (box19929_3_gram1_run32_eq)

private def box19929_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_3_gram1_run32 0 0 0 7 (138335945832575) false).map Grid.toRows)
private def box19929_3_gram1_left : Option (Grid 12) := box19929_3_gram1_leftRows.map Grid.ofRows
private theorem box19929_3_gram1_left_eq : splitChild? row19929Orientation.signs box19929_3_gram1_run32 0 0 0 7 (138335945832575) false = box19929_3_gram1_left := by decide +kernel

private def box19929_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_3_gram1_run32 0 0 0 7 (138335945832575) true).map Grid.toRows)
private def box19929_3_gram1_right : Option (Grid 12) := box19929_3_gram1_rightRows.map Grid.ofRows
private theorem box19929_3_gram1_right_eq : splitChild? row19929Orientation.signs box19929_3_gram1_run32 0 0 0 7 (138335945832575) true = box19929_3_gram1_right := by decide +kernel

private def box19929_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_3_gram1_left.bind (run row19929Orientation.signs 12 0x726376b263b2b672b3727642b73276324271217072407230))).map Grid.toRows)
private def box19929_3_gram2_run0 : Option (Grid 12) := box19929_3_gram2_run0Rows.map Grid.ofRows
private theorem box19929_3_gram2_run0_eq : (box19929_3_gram1_left.bind (run row19929Orientation.signs 12 0x726376b263b2b672b3727642b73276324271217072407230)) = box19929_3_gram2_run0 := by decide +kernel

private theorem box19929_3_gram2_run : box19929_3_gram1_left.bind (run row19929Orientation.signs 12 0x726376b263b2b672b3727642b73276324271217072407230) = box19929_3_gram2_run0 :=
  box19929_3_gram2_run0_eq

def box19929_3_gram2 : Tree 12 := .close 12 0x726376b263b2b672b3727642b73276324271217072407230
private theorem box19929_3_gram2_checked : box19929_3_gram2.checkToFrom row19929Orientation.signs (fun _ => false) box19929_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box19929_3_gram2_run (by decide +kernel)

private def box19929_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_3_gram1_right.bind (run row19929Orientation.signs 1 0x9271))).map Grid.toRows)
private def box19929_3_gram3_run0 : Option (Grid 12) := box19929_3_gram3_run0Rows.map Grid.ofRows
private theorem box19929_3_gram3_run0_eq : (box19929_3_gram1_right.bind (run row19929Orientation.signs 1 0x9271)) = box19929_3_gram3_run0 := by decide +kernel

private theorem box19929_3_gram3_run : box19929_3_gram1_right.bind (run row19929Orientation.signs 1 0x9271) = box19929_3_gram3_run0 :=
  box19929_3_gram3_run0_eq

private def box19929_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_3_gram3_run0 0 0 0 10 (-142700142523470) false).map Grid.toRows)
private def box19929_3_gram3_left : Option (Grid 12) := box19929_3_gram3_leftRows.map Grid.ofRows
private theorem box19929_3_gram3_left_eq : splitChild? row19929Orientation.signs box19929_3_gram3_run0 0 0 0 10 (-142700142523470) false = box19929_3_gram3_left := by decide +kernel

private def box19929_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_3_gram3_run0 0 0 0 10 (-142700142523470) true).map Grid.toRows)
private def box19929_3_gram3_right : Option (Grid 12) := box19929_3_gram3_rightRows.map Grid.ofRows
private theorem box19929_3_gram3_right_eq : splitChild? row19929Orientation.signs box19929_3_gram3_run0 0 0 0 10 (-142700142523470) true = box19929_3_gram3_right := by decide +kernel

private def box19929_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_3_gram3_left.bind (run row19929Orientation.signs 12 0x321032b993b8219792a672a6a296b9a4a971b4a0a180a230))).map Grid.toRows)
private def box19929_3_gram4_run0 : Option (Grid 12) := box19929_3_gram4_run0Rows.map Grid.ofRows
private theorem box19929_3_gram4_run0_eq : (box19929_3_gram3_left.bind (run row19929Orientation.signs 12 0x321032b993b8219792a672a6a296b9a4a971b4a0a180a230)) = box19929_3_gram4_run0 := by decide +kernel

private theorem box19929_3_gram4_run : box19929_3_gram3_left.bind (run row19929Orientation.signs 12 0x321032b993b8219792a672a6a296b9a4a971b4a0a180a230) = box19929_3_gram4_run0 :=
  box19929_3_gram4_run0_eq

def box19929_3_gram4 : Tree 12 := .close 12 0x321032b993b8219792a672a6a296b9a4a971b4a0a180a230
private theorem box19929_3_gram4_checked : box19929_3_gram4.checkToFrom row19929Orientation.signs (fun _ => false) box19929_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box19929_3_gram4_run (by decide +kernel)

private theorem box19929_3_gram5_run : box19929_3_gram3_right.bind (run row19929Orientation.signs 0 0x0) = box19929_3_gram3_right :=
  run_from_zero row19929Orientation.signs 0 box19929_3_gram3_right

private def box19929_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_3_gram3_right 0 0 0 7 (171985504252876) false).map Grid.toRows)
private def box19929_3_gram5_left : Option (Grid 12) := box19929_3_gram5_leftRows.map Grid.ofRows
private theorem box19929_3_gram5_left_eq : splitChild? row19929Orientation.signs box19929_3_gram3_right 0 0 0 7 (171985504252876) false = box19929_3_gram5_left := by decide +kernel

private def box19929_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_3_gram3_right 0 0 0 7 (171985504252876) true).map Grid.toRows)
private def box19929_3_gram5_right : Option (Grid 12) := box19929_3_gram5_rightRows.map Grid.ofRows
private theorem box19929_3_gram5_right_eq : splitChild? row19929Orientation.signs box19929_3_gram3_right 0 0 0 7 (171985504252876) true = box19929_3_gram5_right := by decide +kernel

private def box19929_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_3_gram5_left.bind (run row19929Orientation.signs 17 0x742172402130321072a642a6a296769421746472a9629271427176a0724072307130))).map Grid.toRows)
private def box19929_3_gram6_run0 : Option (Grid 12) := box19929_3_gram6_run0Rows.map Grid.ofRows
private theorem box19929_3_gram6_run0_eq : (box19929_3_gram5_left.bind (run row19929Orientation.signs 17 0x742172402130321072a642a6a296769421746472a9629271427176a0724072307130)) = box19929_3_gram6_run0 := by decide +kernel

private theorem box19929_3_gram6_run : box19929_3_gram5_left.bind (run row19929Orientation.signs 17 0x742172402130321072a642a6a296769421746472a9629271427176a0724072307130) = box19929_3_gram6_run0 :=
  box19929_3_gram6_run0_eq

def box19929_3_gram6 : Tree 12 := .close 17 0x742172402130321072a642a6a296769421746472a9629271427176a0724072307130
private theorem box19929_3_gram6_checked : box19929_3_gram6.checkToFrom row19929Orientation.signs (fun _ => false) box19929_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box19929_3_gram6_run (by decide +kernel)

private def box19929_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_3_gram5_right.bind (run row19929Orientation.signs 18 0x8641618084608640861061a486918471a18061808130a187619491748173807381707130))).map Grid.toRows)
private def box19929_3_gram7_run0 : Option (Grid 12) := box19929_3_gram7_run0Rows.map Grid.ofRows
private theorem box19929_3_gram7_run0_eq : (box19929_3_gram5_right.bind (run row19929Orientation.signs 18 0x8641618084608640861061a486918471a18061808130a187619491748173807381707130)) = box19929_3_gram7_run0 := by decide +kernel

private theorem box19929_3_gram7_run : box19929_3_gram5_right.bind (run row19929Orientation.signs 18 0x8641618084608640861061a486918471a18061808130a187619491748173807381707130) = box19929_3_gram7_run0 :=
  box19929_3_gram7_run0_eq

def box19929_3_gram7 : Tree 12 := .close 18 0x8641618084608640861061a486918471a18061808130a187619491748173807381707130
private theorem box19929_3_gram7_checked : box19929_3_gram7.checkToFrom row19929Orientation.signs (fun _ => false) box19929_3_gram5_right = true :=
  Tree.checkToFrom_close_eq box19929_3_gram7_run (by decide +kernel)

def box19929_3_gram5 : Tree 12 := .split 0 0x0 0 7 (171985504252876) box19929_3_gram6 box19929_3_gram7
private theorem box19929_3_gram5_checked : box19929_3_gram5.checkToFrom row19929Orientation.signs (fun _ => false) box19929_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box19929_3_gram5_run box19929_3_gram5_left_eq box19929_3_gram5_right_eq box19929_3_gram6_checked box19929_3_gram7_checked

def box19929_3_gram3 : Tree 12 := .split 1 0x9271 0 10 (-142700142523470) box19929_3_gram4 box19929_3_gram5
private theorem box19929_3_gram3_checked : box19929_3_gram3.checkToFrom row19929Orientation.signs (fun _ => false) box19929_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box19929_3_gram3_run box19929_3_gram3_left_eq box19929_3_gram3_right_eq box19929_3_gram4_checked box19929_3_gram5_checked

def box19929_3_gram1 : Tree 12 := .split 52 0x70a3423143baa38772a642a67694a8b3a2b3a8736480a387a8b384b0b46063b260b2b0516480b25360b2b132b05184b0b460213061203210a873b253215360b2b132b051648021303210a387a873b253215360b2b13221303210a387a8b3a873b253215321303210 0 7 (138335945832575) box19929_3_gram2 box19929_3_gram3
private theorem box19929_3_gram1_checked : box19929_3_gram1.checkToFrom row19929Orientation.signs (fun _ => false) box19929_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box19929_3_gram1_run box19929_3_gram1_left_eq box19929_3_gram1_right_eq box19929_3_gram2_checked box19929_3_gram3_checked

private def box19929_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_3_gram0_right.bind (run row19929Orientation.signs 13 0x60a460b2b062a06260a4a2b3b0a3b253a0515021648021303210))).map Grid.toRows)
private def box19929_3_gram8_run0 : Option (Grid 12) := box19929_3_gram8_run0Rows.map Grid.ofRows
private theorem box19929_3_gram8_run0_eq : (box19929_3_gram0_right.bind (run row19929Orientation.signs 13 0x60a460b2b062a06260a4a2b3b0a3b253a0515021648021303210)) = box19929_3_gram8_run0 := by decide +kernel

private theorem box19929_3_gram8_run : box19929_3_gram0_right.bind (run row19929Orientation.signs 13 0x60a460b2b062a06260a4a2b3b0a3b253a0515021648021303210) = box19929_3_gram8_run0 :=
  box19929_3_gram8_run0_eq

def box19929_3_gram8 : Tree 12 := .close 13 0x60a460b2b062a06260a4a2b3b0a3b253a0515021648021303210
private theorem box19929_3_gram8_checked : box19929_3_gram8.checkToFrom row19929Orientation.signs (fun _ => false) box19929_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box19929_3_gram8_run (by decide +kernel)

def box19929_3_gram0 : Tree 12 := .split 43 0xa153215360b2b051502121303210a387a8b3a5b3a387a8b3a873a387a8b3a873b132603221303210a387a8b3a873b253215363b221303210a387a8b3a873b25321532130321086b963b8a387b2659174a8b3b0832153 0 10 (-79765222373763) box19929_3_gram1 box19929_3_gram8
private theorem box19929_3_gram0_checked : box19929_3_gram0.checkToFrom row19929Orientation.signs (fun _ => false) box19929_3_start = true :=
  Tree.checkToFrom_split_eq box19929_3_gram0_run box19929_3_gram0_left_eq box19929_3_gram0_right_eq box19929_3_gram1_checked box19929_3_gram8_checked

def box19929_3 : CoherenceTree 12 := .box box19929_3_gram0

theorem box19929_3_checked : box19929_3.withAngles row19929Pattern row19929Orientation.signs row19929Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19929Pattern) (s := row19929Orientation.signs) (cuts := row19929Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box19929_3_gram0)
    box19929_3_start_eq box19929_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
