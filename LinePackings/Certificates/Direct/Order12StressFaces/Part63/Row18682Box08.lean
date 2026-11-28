module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part63.Row18682Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part63.Row18682Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18682 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18682_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18682Pattern row18682Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box18682_8_start : Option (Grid 12) := box18682_8_startRows.map Grid.ofRows
private theorem box18682_8_start_eq : (some (angleStart row18682Pattern row18682Cuts (208221114021707, 208590549928640))) = box18682_8_start := by decide +kernel

private def box18682_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18682_8_start.bind (run row18682Orientation.signs 32 0xb16372532153b061824082312130321087b974b9b798b39898b796b793b78697b987b18770838173b4632130321087b9b798b39898b796b793b7b987b183817321536052653260315031502182302130321087b9b798b398b397b9879387879321535361635132517531438021303210))).map Grid.toRows)
private def box18682_8_gram0_run0 : Option (Grid 12) := box18682_8_gram0_run0Rows.map Grid.ofRows
private theorem box18682_8_gram0_run0_eq : (box18682_8_start.bind (run row18682Orientation.signs 32 0xb16372532153b061824082312130321087b974b9b798b39898b796b793b78697b987b18770838173b4632130321087b9b798b39898b796b793b7b987b183817321536052653260315031502182302130321087b9b798b398b397b9879387879321535361635132517531438021303210)) = box18682_8_gram0_run0 := by decide +kernel

private def box18682_8_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18682_8_gram0_run0.bind (run row18682Orientation.signs 24 0xb16372532153b061824082312130321087b974b9b798b39898b796b793b78697b987b18770838173b4632130321087b9))).map Grid.toRows)
private def box18682_8_gram0_run32 : Option (Grid 12) := box18682_8_gram0_run32Rows.map Grid.ofRows
private theorem box18682_8_gram0_run32_eq : (box18682_8_gram0_run0.bind (run row18682Orientation.signs 24 0xb16372532153b061824082312130321087b974b9b798b39898b796b793b78697b987b18770838173b4632130321087b9)) = box18682_8_gram0_run32 := by decide +kernel

private theorem box18682_8_gram0_run : box18682_8_start.bind (run row18682Orientation.signs 56 0xb16372532153b061824082312130321087b974b9b798b39898b796b793b78697b987b18770838173b4632130321087b9b798b39898b796b793b7b987b183817321536052653260315031502182302130321087b9b798b398b397b9879387879321535361635132517531438021303210) = box18682_8_gram0_run32 :=
  run_from_eq row18682Orientation.signs 32 24 0xb16372532153b061824082312130321087b974b9b798b39898b796b793b78697b987b18770838173b4632130321087b9b798b39898b796b793b7b987b183817321536052653260315031502182302130321087b9b798b398b397b9879387879321535361635132517531438021303210 box18682_8_gram0_run0_eq (box18682_8_gram0_run32_eq)

private def box18682_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18682Orientation.signs box18682_8_gram0_run32 0 0 3 4 (116945043486733) false).map Grid.toRows)
private def box18682_8_gram0_left : Option (Grid 12) := box18682_8_gram0_leftRows.map Grid.ofRows
private theorem box18682_8_gram0_left_eq : splitChild? row18682Orientation.signs box18682_8_gram0_run32 0 0 3 4 (116945043486733) false = box18682_8_gram0_left := by decide +kernel

private def box18682_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18682Orientation.signs box18682_8_gram0_run32 0 0 3 4 (116945043486733) true).map Grid.toRows)
private def box18682_8_gram0_right : Option (Grid 12) := box18682_8_gram0_rightRows.map Grid.ofRows
private theorem box18682_8_gram0_right_eq : splitChild? row18682Orientation.signs box18682_8_gram0_run32 0 0 3 4 (116945043486733) true = box18682_8_gram0_right := by decide +kernel

private def box18682_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18682_8_gram0_left.bind (run row18682Orientation.signs 20 0xb062b2712130321072532153321082b68642b27172612130321082b6725321538642b27121303210))).map Grid.toRows)
private def box18682_8_gram1_run0 : Option (Grid 12) := box18682_8_gram1_run0Rows.map Grid.ofRows
private theorem box18682_8_gram1_run0_eq : (box18682_8_gram0_left.bind (run row18682Orientation.signs 20 0xb062b2712130321072532153321082b68642b27172612130321082b6725321538642b27121303210)) = box18682_8_gram1_run0 := by decide +kernel

private theorem box18682_8_gram1_run : box18682_8_gram0_left.bind (run row18682Orientation.signs 20 0xb062b2712130321072532153321082b68642b27172612130321082b6725321538642b27121303210) = box18682_8_gram1_run0 :=
  box18682_8_gram1_run0_eq

private def box18682_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18682Orientation.signs box18682_8_gram1_run0 0 0 4 7 (-114047965378890) false).map Grid.toRows)
private def box18682_8_gram1_left : Option (Grid 12) := box18682_8_gram1_leftRows.map Grid.ofRows
private theorem box18682_8_gram1_left_eq : splitChild? row18682Orientation.signs box18682_8_gram1_run0 0 0 4 7 (-114047965378890) false = box18682_8_gram1_left := by decide +kernel

private def box18682_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18682Orientation.signs box18682_8_gram1_run0 0 0 4 7 (-114047965378890) true).map Grid.toRows)
private def box18682_8_gram1_right : Option (Grid 12) := box18682_8_gram1_rightRows.map Grid.ofRows
private theorem box18682_8_gram1_right_eq : splitChild? row18682Orientation.signs box18682_8_gram1_run0 0 0 4 7 (-114047965378890) true = box18682_8_gram1_right := by decide +kernel

private def box18682_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18682_8_gram1_left.bind (run row18682Orientation.signs 10 0xb487b47687b0b780748070b880b7b087b084b487))).map Grid.toRows)
private def box18682_8_gram2_run0 : Option (Grid 12) := box18682_8_gram2_run0Rows.map Grid.ofRows
private theorem box18682_8_gram2_run0_eq : (box18682_8_gram1_left.bind (run row18682Orientation.signs 10 0xb487b47687b0b780748070b880b7b087b084b487)) = box18682_8_gram2_run0 := by decide +kernel

private theorem box18682_8_gram2_run : box18682_8_gram1_left.bind (run row18682Orientation.signs 10 0xb487b47687b0b780748070b880b7b087b084b487) = box18682_8_gram2_run0 :=
  box18682_8_gram2_run0_eq

def box18682_8_gram2 : Tree 12 := .close 10 0xb487b47687b0b780748070b880b7b087b084b487
private theorem box18682_8_gram2_checked : box18682_8_gram2.checkToFrom row18682Orientation.signs (fun _ => false) box18682_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box18682_8_gram2_run (by decide +kernel)

private def box18682_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18682_8_gram1_right.bind (run row18682Orientation.signs 18 0x824042b840b882b642b6b284b084b062b48086b9b2988697b49792b6b476927696747264))).map Grid.toRows)
private def box18682_8_gram3_run0 : Option (Grid 12) := box18682_8_gram3_run0Rows.map Grid.ofRows
private theorem box18682_8_gram3_run0_eq : (box18682_8_gram1_right.bind (run row18682Orientation.signs 18 0x824042b840b882b642b6b284b084b062b48086b9b2988697b49792b6b476927696747264)) = box18682_8_gram3_run0 := by decide +kernel

private theorem box18682_8_gram3_run : box18682_8_gram1_right.bind (run row18682Orientation.signs 18 0x824042b840b882b642b6b284b084b062b48086b9b2988697b49792b6b476927696747264) = box18682_8_gram3_run0 :=
  box18682_8_gram3_run0_eq

def box18682_8_gram3 : Tree 12 := .close 18 0x824042b840b882b642b6b284b084b062b48086b9b2988697b49792b6b476927696747264
private theorem box18682_8_gram3_checked : box18682_8_gram3.checkToFrom row18682Orientation.signs (fun _ => false) box18682_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box18682_8_gram3_run (by decide +kernel)

def box18682_8_gram1 : Tree 12 := .split 20 0xb062b2712130321072532153321082b68642b27172612130321082b6725321538642b27121303210 4 7 (-114047965378890) box18682_8_gram2 box18682_8_gram3
private theorem box18682_8_gram1_checked : box18682_8_gram1.checkToFrom row18682Orientation.signs (fun _ => false) box18682_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box18682_8_gram1_run box18682_8_gram1_left_eq box18682_8_gram1_right_eq box18682_8_gram2_checked box18682_8_gram3_checked

private def box18682_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18682_8_gram0_right.bind (run row18682Orientation.signs 10 0x40b8b496b084b4639643b062b271726121303210))).map Grid.toRows)
private def box18682_8_gram4_run0 : Option (Grid 12) := box18682_8_gram4_run0Rows.map Grid.ofRows
private theorem box18682_8_gram4_run0_eq : (box18682_8_gram0_right.bind (run row18682Orientation.signs 10 0x40b8b496b084b4639643b062b271726121303210)) = box18682_8_gram4_run0 := by decide +kernel

private theorem box18682_8_gram4_run : box18682_8_gram0_right.bind (run row18682Orientation.signs 10 0x40b8b496b084b4639643b062b271726121303210) = box18682_8_gram4_run0 :=
  box18682_8_gram4_run0_eq

def box18682_8_gram4 : Tree 12 := .close 10 0x40b8b496b084b4639643b062b271726121303210
private theorem box18682_8_gram4_checked : box18682_8_gram4.checkToFrom row18682Orientation.signs (fun _ => false) box18682_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box18682_8_gram4_run (by decide +kernel)

def box18682_8_gram0 : Tree 12 := .split 56 0xb16372532153b061824082312130321087b974b9b798b39898b796b793b78697b987b18770838173b4632130321087b9b798b39898b796b793b7b987b183817321536052653260315031502182302130321087b9b798b398b397b9879387879321535361635132517531438021303210 3 4 (116945043486733) box18682_8_gram1 box18682_8_gram4
private theorem box18682_8_gram0_checked : box18682_8_gram0.checkToFrom row18682Orientation.signs (fun _ => false) box18682_8_start = true :=
  Tree.checkToFrom_split_eq box18682_8_gram0_run box18682_8_gram0_left_eq box18682_8_gram0_right_eq box18682_8_gram1_checked box18682_8_gram4_checked

def box18682_8 : CoherenceTree 12 := .box box18682_8_gram0

theorem box18682_8_checked : box18682_8.withAngles row18682Pattern row18682Orientation.signs row18682Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18682Pattern) (s := row18682Orientation.signs) (cuts := row18682Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box18682_8_gram0)
    box18682_8_start_eq box18682_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
