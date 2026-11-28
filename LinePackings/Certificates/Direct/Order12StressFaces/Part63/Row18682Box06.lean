module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part63.Row18682Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part63.Row18682Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18682 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18682_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18682Pattern row18682Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box18682_6_start : Option (Grid 12) := box18682_6_startRows.map Grid.ofRows
private theorem box18682_6_start_eq : (some (angleStart row18682Pattern row18682Cuts (207482242207841, 207851678114774))) = box18682_6_start := by decide +kernel

private def box18682_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18682_6_start.bind (run row18682Orientation.signs 32 0x725321532130321087b9b9878240b18370838173b1632153823182302130321087b9b39893b7b987b38781732153605265326031503150212130321087b9b498b398b98787932153536163513251753121303210))).map Grid.toRows)
private def box18682_6_gram0_run0 : Option (Grid 12) := box18682_6_gram0_run0Rows.map Grid.ofRows
private theorem box18682_6_gram0_run0_eq : (box18682_6_start.bind (run row18682Orientation.signs 32 0x725321532130321087b9b9878240b18370838173b1632153823182302130321087b9b39893b7b987b38781732153605265326031503150212130321087b9b498b398b98787932153536163513251753121303210)) = box18682_6_gram0_run0 := by decide +kernel

private def box18682_6_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18682_6_gram0_run0.bind (run row18682Orientation.signs 10 0x725321532130321087b9b9878240b18370838173))).map Grid.toRows)
private def box18682_6_gram0_run32 : Option (Grid 12) := box18682_6_gram0_run32Rows.map Grid.ofRows
private theorem box18682_6_gram0_run32_eq : (box18682_6_gram0_run0.bind (run row18682Orientation.signs 10 0x725321532130321087b9b9878240b18370838173)) = box18682_6_gram0_run32 := by decide +kernel

private theorem box18682_6_gram0_run : box18682_6_start.bind (run row18682Orientation.signs 42 0x725321532130321087b9b9878240b18370838173b1632153823182302130321087b9b39893b7b987b38781732153605265326031503150212130321087b9b498b398b98787932153536163513251753121303210) = box18682_6_gram0_run32 :=
  run_from_eq row18682Orientation.signs 32 10 0x725321532130321087b9b9878240b18370838173b1632153823182302130321087b9b39893b7b987b38781732153605265326031503150212130321087b9b498b398b98787932153536163513251753121303210 box18682_6_gram0_run0_eq (box18682_6_gram0_run32_eq)

private def box18682_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18682Orientation.signs box18682_6_gram0_run32 0 0 4 7 (-110436432994637) false).map Grid.toRows)
private def box18682_6_gram0_left : Option (Grid 12) := box18682_6_gram0_leftRows.map Grid.ofRows
private theorem box18682_6_gram0_left_eq : splitChild? row18682Orientation.signs box18682_6_gram0_run32 0 0 4 7 (-110436432994637) false = box18682_6_gram0_left := by decide +kernel

private def box18682_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18682Orientation.signs box18682_6_gram0_run32 0 0 4 7 (-110436432994637) true).map Grid.toRows)
private def box18682_6_gram0_right : Option (Grid 12) := box18682_6_gram0_rightRows.map Grid.ofRows
private theorem box18682_6_gram0_right_eq : splitChild? row18682Orientation.signs box18682_6_gram0_run32 0 0 4 7 (-110436432994637) true = box18682_6_gram0_right := by decide +kernel

private def box18682_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18682_6_gram0_left.bind (run row18682Orientation.signs 32 0x40b8b49898b780b7b48787b0b78087b970b8b798b987b08787b070b8b087b06287b070b8b087b284b084b06282b6b284864282b68642b27121303210b18782b6b184725321538642b27121303210b48782b6725321538642b271726121303210))).map Grid.toRows)
private def box18682_6_gram1_run0 : Option (Grid 12) := box18682_6_gram1_run0Rows.map Grid.ofRows
private theorem box18682_6_gram1_run0_eq : (box18682_6_gram0_left.bind (run row18682Orientation.signs 32 0x40b8b49898b780b7b48787b0b78087b970b8b798b987b08787b070b8b087b06287b070b8b087b284b084b06282b6b284864282b68642b27121303210b18782b6b184725321538642b27121303210b48782b6725321538642b271726121303210)) = box18682_6_gram1_run0 := by decide +kernel

private def box18682_6_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18682_6_gram1_run0.bind (run row18682Orientation.signs 16 0x40b8b49898b780b7b48787b0b78087b970b8b798b987b08787b070b8b087b062))).map Grid.toRows)
private def box18682_6_gram1_run32 : Option (Grid 12) := box18682_6_gram1_run32Rows.map Grid.ofRows
private theorem box18682_6_gram1_run32_eq : (box18682_6_gram1_run0.bind (run row18682Orientation.signs 16 0x40b8b49898b780b7b48787b0b78087b970b8b798b987b08787b070b8b087b062)) = box18682_6_gram1_run32 := by decide +kernel

private theorem box18682_6_gram1_run : box18682_6_gram0_left.bind (run row18682Orientation.signs 48 0x40b8b49898b780b7b48787b0b78087b970b8b798b987b08787b070b8b087b06287b070b8b087b284b084b06282b6b284864282b68642b27121303210b18782b6b184725321538642b27121303210b48782b6725321538642b271726121303210) = box18682_6_gram1_run32 :=
  run_from_eq row18682Orientation.signs 32 16 0x40b8b49898b780b7b48787b0b78087b970b8b798b987b08787b070b8b087b06287b070b8b087b284b084b06282b6b284864282b68642b27121303210b18782b6b184725321538642b27121303210b48782b6725321538642b271726121303210 box18682_6_gram1_run0_eq (box18682_6_gram1_run32_eq)

def box18682_6_gram1 : Tree 12 := .close 48 0x40b8b49898b780b7b48787b0b78087b970b8b798b987b08787b070b8b087b06287b070b8b087b284b084b06282b6b284864282b68642b27121303210b18782b6b184725321538642b27121303210b48782b6725321538642b271726121303210
private theorem box18682_6_gram1_checked : box18682_6_gram1.checkToFrom row18682Orientation.signs (fun _ => false) box18682_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box18682_6_gram1_run (by decide +kernel)

private def box18682_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18682_6_gram0_right.bind (run row18682Orientation.signs 10 0x40b8b084b0626084b27486b974b9b497b4769674))).map Grid.toRows)
private def box18682_6_gram2_run0 : Option (Grid 12) := box18682_6_gram2_run0Rows.map Grid.ofRows
private theorem box18682_6_gram2_run0_eq : (box18682_6_gram0_right.bind (run row18682Orientation.signs 10 0x40b8b084b0626084b27486b974b9b497b4769674)) = box18682_6_gram2_run0 := by decide +kernel

private theorem box18682_6_gram2_run : box18682_6_gram0_right.bind (run row18682Orientation.signs 10 0x40b8b084b0626084b27486b974b9b497b4769674) = box18682_6_gram2_run0 :=
  box18682_6_gram2_run0_eq

def box18682_6_gram2 : Tree 12 := .close 10 0x40b8b084b0626084b27486b974b9b497b4769674
private theorem box18682_6_gram2_checked : box18682_6_gram2.checkToFrom row18682Orientation.signs (fun _ => false) box18682_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box18682_6_gram2_run (by decide +kernel)

def box18682_6_gram0 : Tree 12 := .split 42 0x725321532130321087b9b9878240b18370838173b1632153823182302130321087b9b39893b7b987b38781732153605265326031503150212130321087b9b498b398b98787932153536163513251753121303210 4 7 (-110436432994637) box18682_6_gram1 box18682_6_gram2
private theorem box18682_6_gram0_checked : box18682_6_gram0.checkToFrom row18682Orientation.signs (fun _ => false) box18682_6_start = true :=
  Tree.checkToFrom_split_eq box18682_6_gram0_run box18682_6_gram0_left_eq box18682_6_gram0_right_eq box18682_6_gram1_checked box18682_6_gram2_checked

def box18682_6 : CoherenceTree 12 := .box box18682_6_gram0

theorem box18682_6_checked : box18682_6.withAngles row18682Pattern row18682Orientation.signs row18682Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18682Pattern) (s := row18682Orientation.signs) (cuts := row18682Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box18682_6_gram0)
    box18682_6_start_eq box18682_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
