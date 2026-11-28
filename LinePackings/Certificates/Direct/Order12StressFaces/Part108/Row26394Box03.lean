module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26394Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26394Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26394 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26394_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26394Pattern row26394Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box26394_3_start : Option (Grid 12) := box26394_3_startRows.map Grid.ofRows
private theorem box26394_3_start_eq : (some (angleStart row26394Pattern row26394Cuts (207482242207841, 207851678114774))) = box26394_3_start := by decide +kernel

private def box26394_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_3_start.bind (run row26394Orientation.signs 12 0x907292a3827380737153704332107398216073a9a3989043))).map Grid.toRows)
private def box26394_3_gram0_run0 : Option (Grid 12) := box26394_3_gram0_run0Rows.map Grid.ofRows
private theorem box26394_3_gram0_run0_eq : (box26394_3_start.bind (run row26394Orientation.signs 12 0x907292a3827380737153704332107398216073a9a3989043)) = box26394_3_gram0_run0 := by decide +kernel

private theorem box26394_3_gram0_run : box26394_3_start.bind (run row26394Orientation.signs 12 0x907292a3827380737153704332107398216073a9a3989043) = box26394_3_gram0_run0 :=
  box26394_3_gram0_run0_eq

private def box26394_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26394Orientation.signs box26394_3_gram0_run0 0 0 4 8 (99883838184458) false).map Grid.toRows)
private def box26394_3_gram0_left : Option (Grid 12) := box26394_3_gram0_leftRows.map Grid.ofRows
private theorem box26394_3_gram0_left_eq : splitChild? row26394Orientation.signs box26394_3_gram0_run0 0 0 4 8 (99883838184458) false = box26394_3_gram0_left := by decide +kernel

private def box26394_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26394Orientation.signs box26394_3_gram0_run0 0 0 4 8 (99883838184458) true).map Grid.toRows)
private def box26394_3_gram0_right : Option (Grid 12) := box26394_3_gram0_rightRows.map Grid.ofRows
private theorem box26394_3_gram0_right_eq : splitChild? row26394Orientation.signs box26394_3_gram0_run0 0 0 4 8 (99883838184458) true = box26394_3_gram0_right := by decide +kernel

private def box26394_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_3_gram0_left.bind (run row26394Orientation.signs 22 0x821021988297809491848143907292818490213021988297918492a332a09140a098a0879087908470838043))).map Grid.toRows)
private def box26394_3_gram1_run0 : Option (Grid 12) := box26394_3_gram1_run0Rows.map Grid.ofRows
private theorem box26394_3_gram1_run0_eq : (box26394_3_gram0_left.bind (run row26394Orientation.signs 22 0x821021988297809491848143907292818490213021988297918492a332a09140a098a0879087908470838043)) = box26394_3_gram1_run0 := by decide +kernel

private theorem box26394_3_gram1_run : box26394_3_gram0_left.bind (run row26394Orientation.signs 22 0x821021988297809491848143907292818490213021988297918492a332a09140a098a0879087908470838043) = box26394_3_gram1_run0 :=
  box26394_3_gram1_run0_eq

def box26394_3_gram1 : Tree 12 := .close 22 0x821021988297809491848143907292818490213021988297918492a332a09140a098a0879087908470838043
private theorem box26394_3_gram1_checked : box26394_3_gram1.checkToFrom row26394Orientation.signs (fun _ => false) box26394_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box26394_3_gram1_run (by decide +kernel)

private def box26394_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_3_gram0_right.bind (run row26394Orientation.signs 32 0x8297b1759280719882979182928021808297908292808297928082979082904192808297918290829280218082979082928082979082928082979082928082978143804384a7748390838043))).map Grid.toRows)
private def box26394_3_gram2_run0 : Option (Grid 12) := box26394_3_gram2_run0Rows.map Grid.ofRows
private theorem box26394_3_gram2_run0_eq : (box26394_3_gram0_right.bind (run row26394Orientation.signs 32 0x8297b1759280719882979182928021808297908292808297928082979082904192808297918290829280218082979082928082979082928082979082928082978143804384a7748390838043)) = box26394_3_gram2_run0 := by decide +kernel

private def box26394_3_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_3_gram2_run0.bind (run row26394Orientation.signs 6 0x8297b1759280719882979182))).map Grid.toRows)
private def box26394_3_gram2_run32 : Option (Grid 12) := box26394_3_gram2_run32Rows.map Grid.ofRows
private theorem box26394_3_gram2_run32_eq : (box26394_3_gram2_run0.bind (run row26394Orientation.signs 6 0x8297b1759280719882979182)) = box26394_3_gram2_run32 := by decide +kernel

private theorem box26394_3_gram2_run : box26394_3_gram0_right.bind (run row26394Orientation.signs 38 0x8297b1759280719882979182928021808297908292808297928082979082904192808297918290829280218082979082928082979082928082979082928082978143804384a7748390838043) = box26394_3_gram2_run32 :=
  run_from_eq row26394Orientation.signs 32 6 0x8297b1759280719882979182928021808297908292808297928082979082904192808297918290829280218082979082928082979082928082979082928082978143804384a7748390838043 box26394_3_gram2_run0_eq (box26394_3_gram2_run32_eq)

private def box26394_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26394Orientation.signs box26394_3_gram2_run32 0 0 4 8 (134933961848098) false).map Grid.toRows)
private def box26394_3_gram2_left : Option (Grid 12) := box26394_3_gram2_leftRows.map Grid.ofRows
private theorem box26394_3_gram2_left_eq : splitChild? row26394Orientation.signs box26394_3_gram2_run32 0 0 4 8 (134933961848098) false = box26394_3_gram2_left := by decide +kernel

private def box26394_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26394Orientation.signs box26394_3_gram2_run32 0 0 4 8 (134933961848098) true).map Grid.toRows)
private def box26394_3_gram2_right : Option (Grid 12) := box26394_3_gram2_rightRows.map Grid.ofRows
private theorem box26394_3_gram2_right_eq : splitChild? row26394Orientation.signs box26394_3_gram2_run32 0 0 4 8 (134933961848098) true = box26394_3_gram2_right := by decide +kernel

private def box26394_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_3_gram2_left.bind (run row26394Orientation.signs 32 0xb176b1757165617471b2718282b17681b2818271b2617621719865b7b1a56184a182918286b165b18271ba2186217621218071988297b1757184718381438043a1829182b281b26192802180))).map Grid.toRows)
private def box26394_3_gram3_run0 : Option (Grid 12) := box26394_3_gram3_run0Rows.map Grid.ofRows
private theorem box26394_3_gram3_run0_eq : (box26394_3_gram2_left.bind (run row26394Orientation.signs 32 0xb176b1757165617471b2718282b17681b2818271b2617621719865b7b1a56184a182918286b165b18271ba2186217621218071988297b1757184718381438043a1829182b281b26192802180)) = box26394_3_gram3_run0 := by decide +kernel

private def box26394_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_3_gram3_run0.bind (run row26394Orientation.signs 6 0xb176b1757165617471b27182))).map Grid.toRows)
private def box26394_3_gram3_run32 : Option (Grid 12) := box26394_3_gram3_run32Rows.map Grid.ofRows
private theorem box26394_3_gram3_run32_eq : (box26394_3_gram3_run0.bind (run row26394Orientation.signs 6 0xb176b1757165617471b27182)) = box26394_3_gram3_run32 := by decide +kernel

private theorem box26394_3_gram3_run : box26394_3_gram2_left.bind (run row26394Orientation.signs 38 0xb176b1757165617471b2718282b17681b2818271b2617621719865b7b1a56184a182918286b165b18271ba2186217621218071988297b1757184718381438043a1829182b281b26192802180) = box26394_3_gram3_run32 :=
  run_from_eq row26394Orientation.signs 32 6 0xb176b1757165617471b2718282b17681b2818271b2617621719865b7b1a56184a182918286b165b18271ba2186217621218071988297b1757184718381438043a1829182b281b26192802180 box26394_3_gram3_run0_eq (box26394_3_gram3_run32_eq)

def box26394_3_gram3 : Tree 12 := .close 38 0xb176b1757165617471b2718282b17681b2818271b2617621719865b7b1a56184a182918286b165b18271ba2186217621218071988297b1757184718381438043a1829182b281b26192802180
private theorem box26394_3_gram3_checked : box26394_3_gram3.checkToFrom row26394Orientation.signs (fun _ => false) box26394_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box26394_3_gram3_run (by decide +kernel)

private def box26394_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_3_gram2_right.bind (run row26394Orientation.signs 1 0x9084))).map Grid.toRows)
private def box26394_3_gram4_run0 : Option (Grid 12) := box26394_3_gram4_run0Rows.map Grid.ofRows
private theorem box26394_3_gram4_run0_eq : (box26394_3_gram2_right.bind (run row26394Orientation.signs 1 0x9084)) = box26394_3_gram4_run0 := by decide +kernel

private theorem box26394_3_gram4_run : box26394_3_gram2_right.bind (run row26394Orientation.signs 1 0x9084) = box26394_3_gram4_run0 :=
  box26394_3_gram4_run0_eq

def box26394_3_gram4 : Tree 12 := .close 1 0x9084
private theorem box26394_3_gram4_checked : box26394_3_gram4.checkToFrom row26394Orientation.signs (fun _ => false) box26394_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box26394_3_gram4_run (by decide +kernel)

def box26394_3_gram2 : Tree 12 := .split 38 0x8297b1759280719882979182928021808297908292808297928082979082904192808297918290829280218082979082928082979082928082979082928082978143804384a7748390838043 4 8 (134933961848098) box26394_3_gram3 box26394_3_gram4
private theorem box26394_3_gram2_checked : box26394_3_gram2.checkToFrom row26394Orientation.signs (fun _ => false) box26394_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box26394_3_gram2_run box26394_3_gram2_left_eq box26394_3_gram2_right_eq box26394_3_gram3_checked box26394_3_gram4_checked

def box26394_3_gram0 : Tree 12 := .split 12 0x907292a3827380737153704332107398216073a9a3989043 4 8 (99883838184458) box26394_3_gram1 box26394_3_gram2
private theorem box26394_3_gram0_checked : box26394_3_gram0.checkToFrom row26394Orientation.signs (fun _ => false) box26394_3_start = true :=
  Tree.checkToFrom_split_eq box26394_3_gram0_run box26394_3_gram0_left_eq box26394_3_gram0_right_eq box26394_3_gram1_checked box26394_3_gram2_checked

def box26394_3 : CoherenceTree 12 := .box box26394_3_gram0

theorem box26394_3_checked : box26394_3.withAngles row26394Pattern row26394Orientation.signs row26394Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26394Pattern) (s := row26394Orientation.signs) (cuts := row26394Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box26394_3_gram0)
    box26394_3_start_eq box26394_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
