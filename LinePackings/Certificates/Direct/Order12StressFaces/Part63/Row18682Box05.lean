module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part63.Row18682Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part63.Row18682Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18682 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18682_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18682Pattern row18682Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box18682_5_start : Option (Grid 12) := box18682_5_startRows.map Grid.ofRows
private theorem box18682_5_start_eq : (some (angleStart row18682Pattern row18682Cuts (207112806300908, 207482242207841))) = box18682_5_start := by decide +kernel

private def box18682_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18682_5_start.bind (run row18682Orientation.signs 27 0x7083824087b9b98782318230213032108173215360526031503150212130321087b9b987879321535361635132517531438021303210))).map Grid.toRows)
private def box18682_5_gram0_run0 : Option (Grid 12) := box18682_5_gram0_run0Rows.map Grid.ofRows
private theorem box18682_5_gram0_run0_eq : (box18682_5_start.bind (run row18682Orientation.signs 27 0x7083824087b9b98782318230213032108173215360526031503150212130321087b9b987879321535361635132517531438021303210)) = box18682_5_gram0_run0 := by decide +kernel

private theorem box18682_5_gram0_run : box18682_5_start.bind (run row18682Orientation.signs 27 0x7083824087b9b98782318230213032108173215360526031503150212130321087b9b987879321535361635132517531438021303210) = box18682_5_gram0_run0 :=
  box18682_5_gram0_run0_eq

private def box18682_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18682Orientation.signs box18682_5_gram0_run0 0 0 4 7 (-108794443640685) false).map Grid.toRows)
private def box18682_5_gram0_left : Option (Grid 12) := box18682_5_gram0_leftRows.map Grid.ofRows
private theorem box18682_5_gram0_left_eq : splitChild? row18682Orientation.signs box18682_5_gram0_run0 0 0 4 7 (-108794443640685) false = box18682_5_gram0_left := by decide +kernel

private def box18682_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18682Orientation.signs box18682_5_gram0_run0 0 0 4 7 (-108794443640685) true).map Grid.toRows)
private def box18682_5_gram0_right : Option (Grid 12) := box18682_5_gram0_rightRows.map Grid.ofRows
private theorem box18682_5_gram0_right_eq : splitChild? row18682Orientation.signs box18682_5_gram0_run0 0 0 4 7 (-108794443640685) true = box18682_5_gram0_right := by decide +kernel

private def box18682_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18682_5_gram0_left.bind (run row18682Orientation.signs 29 0xb062b28482b6864282b6864282b68642b2712130321082b6725321538642b271726121303210b187b184215321303210b4872153437121303210))).map Grid.toRows)
private def box18682_5_gram1_run0 : Option (Grid 12) := box18682_5_gram1_run0Rows.map Grid.ofRows
private theorem box18682_5_gram1_run0_eq : (box18682_5_gram0_left.bind (run row18682Orientation.signs 29 0xb062b28482b6864282b6864282b68642b2712130321082b6725321538642b271726121303210b187b184215321303210b4872153437121303210)) = box18682_5_gram1_run0 := by decide +kernel

private theorem box18682_5_gram1_run : box18682_5_gram0_left.bind (run row18682Orientation.signs 29 0xb062b28482b6864282b6864282b68642b2712130321082b6725321538642b271726121303210b187b184215321303210b4872153437121303210) = box18682_5_gram1_run0 :=
  box18682_5_gram1_run0_eq

private def box18682_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18682Orientation.signs box18682_5_gram1_run0 0 0 3 4 (93247251278244) false).map Grid.toRows)
private def box18682_5_gram1_left : Option (Grid 12) := box18682_5_gram1_leftRows.map Grid.ofRows
private theorem box18682_5_gram1_left_eq : splitChild? row18682Orientation.signs box18682_5_gram1_run0 0 0 3 4 (93247251278244) false = box18682_5_gram1_left := by decide +kernel

private def box18682_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18682Orientation.signs box18682_5_gram1_run0 0 0 3 4 (93247251278244) true).map Grid.toRows)
private def box18682_5_gram1_right : Option (Grid 12) := box18682_5_gram1_rightRows.map Grid.ofRows
private theorem box18682_5_gram1_right_eq : splitChild? row18682Orientation.signs box18682_5_gram1_run0 0 0 3 4 (93247251278244) true = box18682_5_gram1_right := by decide +kernel

private def box18682_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18682_5_gram1_left.bind (run row18682Orientation.signs 19 0x40b8b49898b7b487b06260524031502187b0b7804380213070b8b0623240b084608480434031))).map Grid.toRows)
private def box18682_5_gram2_run0 : Option (Grid 12) := box18682_5_gram2_run0Rows.map Grid.ofRows
private theorem box18682_5_gram2_run0_eq : (box18682_5_gram1_left.bind (run row18682Orientation.signs 19 0x40b8b49898b7b487b06260524031502187b0b7804380213070b8b0623240b084608480434031)) = box18682_5_gram2_run0 := by decide +kernel

private theorem box18682_5_gram2_run : box18682_5_gram1_left.bind (run row18682Orientation.signs 19 0x40b8b49898b7b487b06260524031502187b0b7804380213070b8b0623240b084608480434031) = box18682_5_gram2_run0 :=
  box18682_5_gram2_run0_eq

def box18682_5_gram2 : Tree 12 := .close 19 0x40b8b49898b7b487b06260524031502187b0b7804380213070b8b0623240b084608480434031
private theorem box18682_5_gram2_checked : box18682_5_gram2.checkToFrom row18682Orientation.signs (fun _ => false) box18682_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box18682_5_gram2_run (by decide +kernel)

private def box18682_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18682_5_gram1_right.bind (run row18682Orientation.signs 8 0xb04242b0b480b420b497b08440317430))).map Grid.toRows)
private def box18682_5_gram3_run0 : Option (Grid 12) := box18682_5_gram3_run0Rows.map Grid.ofRows
private theorem box18682_5_gram3_run0_eq : (box18682_5_gram1_right.bind (run row18682Orientation.signs 8 0xb04242b0b480b420b497b08440317430)) = box18682_5_gram3_run0 := by decide +kernel

private theorem box18682_5_gram3_run : box18682_5_gram1_right.bind (run row18682Orientation.signs 8 0xb04242b0b480b420b497b08440317430) = box18682_5_gram3_run0 :=
  box18682_5_gram3_run0_eq

def box18682_5_gram3 : Tree 12 := .close 8 0xb04242b0b480b420b497b08440317430
private theorem box18682_5_gram3_checked : box18682_5_gram3.checkToFrom row18682Orientation.signs (fun _ => false) box18682_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box18682_5_gram3_run (by decide +kernel)

def box18682_5_gram1 : Tree 12 := .split 29 0xb062b28482b6864282b6864282b68642b2712130321082b6725321538642b271726121303210b187b184215321303210b4872153437121303210 3 4 (93247251278244) box18682_5_gram2 box18682_5_gram3
private theorem box18682_5_gram1_checked : box18682_5_gram1.checkToFrom row18682Orientation.signs (fun _ => false) box18682_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box18682_5_gram1_run box18682_5_gram1_left_eq box18682_5_gram1_right_eq box18682_5_gram2_checked box18682_5_gram3_checked

private def box18682_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18682_5_gram0_right.bind (run row18682Orientation.signs 11 0x40b8b062804242b882b66084b27486b9b497b4769674))).map Grid.toRows)
private def box18682_5_gram4_run0 : Option (Grid 12) := box18682_5_gram4_run0Rows.map Grid.ofRows
private theorem box18682_5_gram4_run0_eq : (box18682_5_gram0_right.bind (run row18682Orientation.signs 11 0x40b8b062804242b882b66084b27486b9b497b4769674)) = box18682_5_gram4_run0 := by decide +kernel

private theorem box18682_5_gram4_run : box18682_5_gram0_right.bind (run row18682Orientation.signs 11 0x40b8b062804242b882b66084b27486b9b497b4769674) = box18682_5_gram4_run0 :=
  box18682_5_gram4_run0_eq

def box18682_5_gram4 : Tree 12 := .close 11 0x40b8b062804242b882b66084b27486b9b497b4769674
private theorem box18682_5_gram4_checked : box18682_5_gram4.checkToFrom row18682Orientation.signs (fun _ => false) box18682_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box18682_5_gram4_run (by decide +kernel)

def box18682_5_gram0 : Tree 12 := .split 27 0x7083824087b9b98782318230213032108173215360526031503150212130321087b9b987879321535361635132517531438021303210 4 7 (-108794443640685) box18682_5_gram1 box18682_5_gram4
private theorem box18682_5_gram0_checked : box18682_5_gram0.checkToFrom row18682Orientation.signs (fun _ => false) box18682_5_start = true :=
  Tree.checkToFrom_split_eq box18682_5_gram0_run box18682_5_gram0_left_eq box18682_5_gram0_right_eq box18682_5_gram1_checked box18682_5_gram4_checked

def box18682_5 : CoherenceTree 12 := .box box18682_5_gram0

theorem box18682_5_checked : box18682_5.withAngles row18682Pattern row18682Orientation.signs row18682Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18682Pattern) (s := row18682Orientation.signs) (cuts := row18682Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box18682_5_gram0)
    box18682_5_start_eq box18682_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
