module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part63.Row18682Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part63.Row18682Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18682 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18682_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18682Pattern row18682Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box18682_7_start : Option (Grid 12) := box18682_7_startRows.map Grid.ofRows
private theorem box18682_7_start_eq : (some (angleStart row18682Pattern row18682Cuts (207851678114774, 208221114021707))) = box18682_7_start := by decide +kernel

private def box18682_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18682_7_start.bind (run row18682Orientation.signs 32 0x82b686424371b2717261b06182402130321074b9b498b39898b796b793b7b987b1872153823121303210b798b18370838173b463b163215382302130321087b9b39898b793b7b987b387605265326031503150212130321087b9b798b39898b793b7b98787932153536163513251438021303210))).map Grid.toRows)
private def box18682_7_gram0_run0 : Option (Grid 12) := box18682_7_gram0_run0Rows.map Grid.ofRows
private theorem box18682_7_gram0_run0_eq : (box18682_7_start.bind (run row18682Orientation.signs 32 0x82b686424371b2717261b06182402130321074b9b498b39898b796b793b7b987b1872153823121303210b798b18370838173b463b163215382302130321087b9b39898b793b7b987b387605265326031503150212130321087b9b798b39898b793b7b98787932153536163513251438021303210)) = box18682_7_gram0_run0 := by decide +kernel

private def box18682_7_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18682_7_gram0_run0.bind (run row18682Orientation.signs 26 0x82b686424371b2717261b06182402130321074b9b498b39898b796b793b7b987b1872153823121303210b798b18370838173b463))).map Grid.toRows)
private def box18682_7_gram0_run32 : Option (Grid 12) := box18682_7_gram0_run32Rows.map Grid.ofRows
private theorem box18682_7_gram0_run32_eq : (box18682_7_gram0_run0.bind (run row18682Orientation.signs 26 0x82b686424371b2717261b06182402130321074b9b498b39898b796b793b7b987b1872153823121303210b798b18370838173b463)) = box18682_7_gram0_run32 := by decide +kernel

private theorem box18682_7_gram0_run : box18682_7_start.bind (run row18682Orientation.signs 58 0x82b686424371b2717261b06182402130321074b9b498b39898b796b793b7b987b1872153823121303210b798b18370838173b463b163215382302130321087b9b39898b793b7b987b387605265326031503150212130321087b9b798b39898b793b7b98787932153536163513251438021303210) = box18682_7_gram0_run32 :=
  run_from_eq row18682Orientation.signs 32 26 0x82b686424371b2717261b06182402130321074b9b498b39898b796b793b7b987b1872153823121303210b798b18370838173b463b163215382302130321087b9b39898b793b7b987b387605265326031503150212130321087b9b798b39898b793b7b98787932153536163513251438021303210 box18682_7_gram0_run0_eq (box18682_7_gram0_run32_eq)

private def box18682_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18682Orientation.signs box18682_7_gram0_run32 0 0 3 4 (118947374061234) false).map Grid.toRows)
private def box18682_7_gram0_left : Option (Grid 12) := box18682_7_gram0_leftRows.map Grid.ofRows
private theorem box18682_7_gram0_left_eq : splitChild? row18682Orientation.signs box18682_7_gram0_run32 0 0 3 4 (118947374061234) false = box18682_7_gram0_left := by decide +kernel

private def box18682_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18682Orientation.signs box18682_7_gram0_run32 0 0 3 4 (118947374061234) true).map Grid.toRows)
private def box18682_7_gram0_right : Option (Grid 12) := box18682_7_gram0_rightRows.map Grid.ofRows
private theorem box18682_7_gram0_right_eq : splitChild? row18682Orientation.signs box18682_7_gram0_run32 0 0 3 4 (118947374061234) true = box18682_7_gram0_right := by decide +kernel

private def box18682_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18682_7_gram0_left.bind (run row18682Orientation.signs 5 0x82b68642b27121303210))).map Grid.toRows)
private def box18682_7_gram1_run0 : Option (Grid 12) := box18682_7_gram1_run0Rows.map Grid.ofRows
private theorem box18682_7_gram1_run0_eq : (box18682_7_gram0_left.bind (run row18682Orientation.signs 5 0x82b68642b27121303210)) = box18682_7_gram1_run0 := by decide +kernel

private theorem box18682_7_gram1_run : box18682_7_gram0_left.bind (run row18682Orientation.signs 5 0x82b68642b27121303210) = box18682_7_gram1_run0 :=
  box18682_7_gram1_run0_eq

private def box18682_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18682Orientation.signs box18682_7_gram1_run0 0 0 4 7 (-112170630485464) false).map Grid.toRows)
private def box18682_7_gram1_left : Option (Grid 12) := box18682_7_gram1_leftRows.map Grid.ofRows
private theorem box18682_7_gram1_left_eq : splitChild? row18682Orientation.signs box18682_7_gram1_run0 0 0 4 7 (-112170630485464) false = box18682_7_gram1_left := by decide +kernel

private def box18682_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18682Orientation.signs box18682_7_gram1_run0 0 0 4 7 (-112170630485464) true).map Grid.toRows)
private def box18682_7_gram1_right : Option (Grid 12) := box18682_7_gram1_rightRows.map Grid.ofRows
private theorem box18682_7_gram1_right_eq : splitChild? row18682Orientation.signs box18682_7_gram1_run0 0 0 4 7 (-112170630485464) true = box18682_7_gram1_right := by decide +kernel

private def box18682_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18682_7_gram1_left.bind (run row18682Orientation.signs 11 0x40b8b49898b7b48787b0b78070b8b084b062b284b487))).map Grid.toRows)
private def box18682_7_gram2_run0 : Option (Grid 12) := box18682_7_gram2_run0Rows.map Grid.ofRows
private theorem box18682_7_gram2_run0_eq : (box18682_7_gram1_left.bind (run row18682Orientation.signs 11 0x40b8b49898b7b48787b0b78070b8b084b062b284b487)) = box18682_7_gram2_run0 := by decide +kernel

private theorem box18682_7_gram2_run : box18682_7_gram1_left.bind (run row18682Orientation.signs 11 0x40b8b49898b7b48787b0b78070b8b084b062b284b487) = box18682_7_gram2_run0 :=
  box18682_7_gram2_run0_eq

def box18682_7_gram2 : Tree 12 := .close 11 0x40b8b49898b7b48787b0b78070b8b084b062b284b487
private theorem box18682_7_gram2_checked : box18682_7_gram2.checkToFrom row18682Orientation.signs (fun _ => false) box18682_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box18682_7_gram2_run (by decide +kernel)

private def box18682_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18682_7_gram1_right.bind (run row18682Orientation.signs 9 0x40b8b062b0616084b27486b9b497b4769674))).map Grid.toRows)
private def box18682_7_gram3_run0 : Option (Grid 12) := box18682_7_gram3_run0Rows.map Grid.ofRows
private theorem box18682_7_gram3_run0_eq : (box18682_7_gram1_right.bind (run row18682Orientation.signs 9 0x40b8b062b0616084b27486b9b497b4769674)) = box18682_7_gram3_run0 := by decide +kernel

private theorem box18682_7_gram3_run : box18682_7_gram1_right.bind (run row18682Orientation.signs 9 0x40b8b062b0616084b27486b9b497b4769674) = box18682_7_gram3_run0 :=
  box18682_7_gram3_run0_eq

def box18682_7_gram3 : Tree 12 := .close 9 0x40b8b062b0616084b27486b9b497b4769674
private theorem box18682_7_gram3_checked : box18682_7_gram3.checkToFrom row18682Orientation.signs (fun _ => false) box18682_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box18682_7_gram3_run (by decide +kernel)

def box18682_7_gram1 : Tree 12 := .split 5 0x82b68642b27121303210 4 7 (-112170630485464) box18682_7_gram2 box18682_7_gram3
private theorem box18682_7_gram1_checked : box18682_7_gram1.checkToFrom row18682Orientation.signs (fun _ => false) box18682_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box18682_7_gram1_run box18682_7_gram1_left_eq box18682_7_gram1_right_eq box18682_7_gram2_checked box18682_7_gram3_checked

private def box18682_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18682_7_gram0_right.bind (run row18682Orientation.signs 17 0xb480b42040b8b49742b6b496b284b0847483b4639643b062b2714231403121303210))).map Grid.toRows)
private def box18682_7_gram4_run0 : Option (Grid 12) := box18682_7_gram4_run0Rows.map Grid.ofRows
private theorem box18682_7_gram4_run0_eq : (box18682_7_gram0_right.bind (run row18682Orientation.signs 17 0xb480b42040b8b49742b6b496b284b0847483b4639643b062b2714231403121303210)) = box18682_7_gram4_run0 := by decide +kernel

private theorem box18682_7_gram4_run : box18682_7_gram0_right.bind (run row18682Orientation.signs 17 0xb480b42040b8b49742b6b496b284b0847483b4639643b062b2714231403121303210) = box18682_7_gram4_run0 :=
  box18682_7_gram4_run0_eq

def box18682_7_gram4 : Tree 12 := .close 17 0xb480b42040b8b49742b6b496b284b0847483b4639643b062b2714231403121303210
private theorem box18682_7_gram4_checked : box18682_7_gram4.checkToFrom row18682Orientation.signs (fun _ => false) box18682_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box18682_7_gram4_run (by decide +kernel)

def box18682_7_gram0 : Tree 12 := .split 58 0x82b686424371b2717261b06182402130321074b9b498b39898b796b793b7b987b1872153823121303210b798b18370838173b463b163215382302130321087b9b39898b793b7b987b387605265326031503150212130321087b9b798b39898b793b7b98787932153536163513251438021303210 3 4 (118947374061234) box18682_7_gram1 box18682_7_gram4
private theorem box18682_7_gram0_checked : box18682_7_gram0.checkToFrom row18682Orientation.signs (fun _ => false) box18682_7_start = true :=
  Tree.checkToFrom_split_eq box18682_7_gram0_run box18682_7_gram0_left_eq box18682_7_gram0_right_eq box18682_7_gram1_checked box18682_7_gram4_checked

def box18682_7 : CoherenceTree 12 := .box box18682_7_gram0

theorem box18682_7_checked : box18682_7.withAngles row18682Pattern row18682Orientation.signs row18682Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18682Pattern) (s := row18682Orientation.signs) (cuts := row18682Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box18682_7_gram0)
    box18682_7_start_eq box18682_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
