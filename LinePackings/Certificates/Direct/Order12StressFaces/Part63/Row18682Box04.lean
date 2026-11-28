module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part63.Row18682Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part63.Row18682Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18682 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18682_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18682Pattern row18682Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box18682_4_start : Option (Grid 12) := box18682_4_startRows.map Grid.ofRows
private theorem box18682_4_start_eq : (some (angleStart row18682Pattern row18682Cuts (206743370393976, 207112806300908))) = box18682_4_start := by decide +kernel

private def box18682_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18682_4_start.bind (run row18682Orientation.signs 24 0xb38782408173823182302130321087b9b9878173b16321532130321087b9b98787932153536163517531438021303210))).map Grid.toRows)
private def box18682_4_gram0_run0 : Option (Grid 12) := box18682_4_gram0_run0Rows.map Grid.ofRows
private theorem box18682_4_gram0_run0_eq : (box18682_4_start.bind (run row18682Orientation.signs 24 0xb38782408173823182302130321087b9b9878173b16321532130321087b9b98787932153536163517531438021303210)) = box18682_4_gram0_run0 := by decide +kernel

private theorem box18682_4_gram0_run : box18682_4_start.bind (run row18682Orientation.signs 24 0xb38782408173823182302130321087b9b9878173b16321532130321087b9b98787932153536163517531438021303210) = box18682_4_gram0_run0 :=
  box18682_4_gram0_run0_eq

private def box18682_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18682Orientation.signs box18682_4_gram0_run0 0 0 4 7 (-107124694523415) false).map Grid.toRows)
private def box18682_4_gram0_left : Option (Grid 12) := box18682_4_gram0_leftRows.map Grid.ofRows
private theorem box18682_4_gram0_left_eq : splitChild? row18682Orientation.signs box18682_4_gram0_run0 0 0 4 7 (-107124694523415) false = box18682_4_gram0_left := by decide +kernel

private def box18682_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18682Orientation.signs box18682_4_gram0_run0 0 0 4 7 (-107124694523415) true).map Grid.toRows)
private def box18682_4_gram0_right : Option (Grid 12) := box18682_4_gram0_rightRows.map Grid.ofRows
private theorem box18682_4_gram0_right_eq : splitChild? row18682Orientation.signs box18682_4_gram0_run0 0 0 4 7 (-107124694523415) true = box18682_4_gram0_right := by decide +kernel

private def box18682_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18682_4_gram0_left.bind (run row18682Orientation.signs 30 0x82b68642b27182b6725360528642b27150212130321082b6725321538642b2717261213032107253215321303210b184215321303210b48721534371))).map Grid.toRows)
private def box18682_4_gram1_run0 : Option (Grid 12) := box18682_4_gram1_run0Rows.map Grid.ofRows
private theorem box18682_4_gram1_run0_eq : (box18682_4_gram0_left.bind (run row18682Orientation.signs 30 0x82b68642b27182b6725360528642b27150212130321082b6725321538642b2717261213032107253215321303210b184215321303210b48721534371)) = box18682_4_gram1_run0 := by decide +kernel

private theorem box18682_4_gram1_run : box18682_4_gram0_left.bind (run row18682Orientation.signs 30 0x82b68642b27182b6725360528642b27150212130321082b6725321538642b2717261213032107253215321303210b184215321303210b48721534371) = box18682_4_gram1_run0 :=
  box18682_4_gram1_run0_eq

private def box18682_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18682Orientation.signs box18682_4_gram1_run0 0 0 3 4 (93777434362361) false).map Grid.toRows)
private def box18682_4_gram1_left : Option (Grid 12) := box18682_4_gram1_leftRows.map Grid.ofRows
private theorem box18682_4_gram1_left_eq : splitChild? row18682Orientation.signs box18682_4_gram1_run0 0 0 3 4 (93777434362361) false = box18682_4_gram1_left := by decide +kernel

private def box18682_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18682Orientation.signs box18682_4_gram1_run0 0 0 3 4 (93777434362361) true).map Grid.toRows)
private def box18682_4_gram1_right : Option (Grid 12) := box18682_4_gram1_rightRows.map Grid.ofRows
private theorem box18682_4_gram1_right_eq : splitChild? row18682Orientation.signs box18682_4_gram1_run0 0 0 3 4 (93777434362361) true = box18682_4_gram1_right := by decide +kernel

private def box18682_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18682_4_gram1_left.bind (run row18682Orientation.signs 28 0xb480b42040b8b284b0848043b0626052403150214380213082b6b28460848642b271803140314380824032402130b1877253814340313240))).map Grid.toRows)
private def box18682_4_gram2_run0 : Option (Grid 12) := box18682_4_gram2_run0Rows.map Grid.ofRows
private theorem box18682_4_gram2_run0_eq : (box18682_4_gram1_left.bind (run row18682Orientation.signs 28 0xb480b42040b8b284b0848043b0626052403150214380213082b6b28460848642b271803140314380824032402130b1877253814340313240)) = box18682_4_gram2_run0 := by decide +kernel

private theorem box18682_4_gram2_run : box18682_4_gram1_left.bind (run row18682Orientation.signs 28 0xb480b42040b8b284b0848043b0626052403150214380213082b6b28460848642b271803140314380824032402130b1877253814340313240) = box18682_4_gram2_run0 :=
  box18682_4_gram2_run0_eq

def box18682_4_gram2 : Tree 12 := .close 28 0xb480b42040b8b284b0848043b0626052403150214380213082b6b28460848642b271803140314380824032402130b1877253814340313240
private theorem box18682_4_gram2_checked : box18682_4_gram2.checkToFrom row18682Orientation.signs (fun _ => false) box18682_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box18682_4_gram2_run (by decide +kernel)

private def box18682_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18682_4_gram1_right.bind (run row18682Orientation.signs 15 0xb480b420b497b284b084b062b271b187b1846084b0738143704340317430))).map Grid.toRows)
private def box18682_4_gram3_run0 : Option (Grid 12) := box18682_4_gram3_run0Rows.map Grid.ofRows
private theorem box18682_4_gram3_run0_eq : (box18682_4_gram1_right.bind (run row18682Orientation.signs 15 0xb480b420b497b284b084b062b271b187b1846084b0738143704340317430)) = box18682_4_gram3_run0 := by decide +kernel

private theorem box18682_4_gram3_run : box18682_4_gram1_right.bind (run row18682Orientation.signs 15 0xb480b420b497b284b084b062b271b187b1846084b0738143704340317430) = box18682_4_gram3_run0 :=
  box18682_4_gram3_run0_eq

def box18682_4_gram3 : Tree 12 := .close 15 0xb480b420b497b284b084b062b271b187b1846084b0738143704340317430
private theorem box18682_4_gram3_checked : box18682_4_gram3.checkToFrom row18682Orientation.signs (fun _ => false) box18682_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box18682_4_gram3_run (by decide +kernel)

def box18682_4_gram1 : Tree 12 := .split 30 0x82b68642b27182b6725360528642b27150212130321082b6725321538642b2717261213032107253215321303210b184215321303210b48721534371 3 4 (93777434362361) box18682_4_gram2 box18682_4_gram3
private theorem box18682_4_gram1_checked : box18682_4_gram1.checkToFrom row18682Orientation.signs (fun _ => false) box18682_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box18682_4_gram1_run box18682_4_gram1_left_eq box18682_4_gram1_right_eq box18682_4_gram2_checked box18682_4_gram3_checked

private def box18682_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18682_4_gram0_right.bind (run row18682Orientation.signs 9 0x4280824042b882b6b27486b9b497b4769674))).map Grid.toRows)
private def box18682_4_gram4_run0 : Option (Grid 12) := box18682_4_gram4_run0Rows.map Grid.ofRows
private theorem box18682_4_gram4_run0_eq : (box18682_4_gram0_right.bind (run row18682Orientation.signs 9 0x4280824042b882b6b27486b9b497b4769674)) = box18682_4_gram4_run0 := by decide +kernel

private theorem box18682_4_gram4_run : box18682_4_gram0_right.bind (run row18682Orientation.signs 9 0x4280824042b882b6b27486b9b497b4769674) = box18682_4_gram4_run0 :=
  box18682_4_gram4_run0_eq

def box18682_4_gram4 : Tree 12 := .close 9 0x4280824042b882b6b27486b9b497b4769674
private theorem box18682_4_gram4_checked : box18682_4_gram4.checkToFrom row18682Orientation.signs (fun _ => false) box18682_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box18682_4_gram4_run (by decide +kernel)

def box18682_4_gram0 : Tree 12 := .split 24 0xb38782408173823182302130321087b9b9878173b16321532130321087b9b98787932153536163517531438021303210 4 7 (-107124694523415) box18682_4_gram1 box18682_4_gram4
private theorem box18682_4_gram0_checked : box18682_4_gram0.checkToFrom row18682Orientation.signs (fun _ => false) box18682_4_start = true :=
  Tree.checkToFrom_split_eq box18682_4_gram0_run box18682_4_gram0_left_eq box18682_4_gram0_right_eq box18682_4_gram1_checked box18682_4_gram4_checked

def box18682_4 : CoherenceTree 12 := .box box18682_4_gram0

theorem box18682_4_checked : box18682_4.withAngles row18682Pattern row18682Orientation.signs row18682Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18682Pattern) (s := row18682Orientation.signs) (cuts := row18682Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box18682_4_gram0)
    box18682_4_start_eq box18682_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
