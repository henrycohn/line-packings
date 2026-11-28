module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part63.Row18682Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part63.Row18682Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18682 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18682_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18682Pattern row18682Cuts (204526754952379, 205265626766245)))).map Grid.toRows)
private def box18682_1_start : Option (Grid 12) := box18682_1_startRows.map Grid.ofRows
private theorem box18682_1_start_eq : (some (angleStart row18682Pattern row18682Cuts (204526754952379, 205265626766245))) = box18682_1_start := by decide +kernel

private def box18682_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18682_1_start.bind (run row18682Orientation.signs 29 0x82408231823021303210817321532130321087b9b98721532130321087b9b98721532130321087b9215321303210b9878793b173215343802130))).map Grid.toRows)
private def box18682_1_gram0_run0 : Option (Grid 12) := box18682_1_gram0_run0Rows.map Grid.ofRows
private theorem box18682_1_gram0_run0_eq : (box18682_1_start.bind (run row18682Orientation.signs 29 0x82408231823021303210817321532130321087b9b98721532130321087b9b98721532130321087b9215321303210b9878793b173215343802130)) = box18682_1_gram0_run0 := by decide +kernel

private theorem box18682_1_gram0_run : box18682_1_start.bind (run row18682Orientation.signs 29 0x82408231823021303210817321532130321087b9b98721532130321087b9b98721532130321087b9215321303210b9878793b173215343802130) = box18682_1_gram0_run0 :=
  box18682_1_gram0_run0_eq

private def box18682_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18682Orientation.signs box18682_1_gram0_run0 0 0 4 7 (-108909988732978) false).map Grid.toRows)
private def box18682_1_gram0_left : Option (Grid 12) := box18682_1_gram0_leftRows.map Grid.ofRows
private theorem box18682_1_gram0_left_eq : splitChild? row18682Orientation.signs box18682_1_gram0_run0 0 0 4 7 (-108909988732978) false = box18682_1_gram0_left := by decide +kernel

private def box18682_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18682Orientation.signs box18682_1_gram0_run0 0 0 4 7 (-108909988732978) true).map Grid.toRows)
private def box18682_1_gram0_right : Option (Grid 12) := box18682_1_gram0_rightRows.map Grid.ofRows
private theorem box18682_1_gram0_right_eq : splitChild? row18682Orientation.signs box18682_1_gram0_run0 0 0 4 7 (-108909988732978) true = box18682_1_gram0_right := by decide +kernel

private def box18682_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18682_1_gram0_left.bind (run row18682Orientation.signs 10 0x82b6864282b68642b271b18481434321b4874371))).map Grid.toRows)
private def box18682_1_gram1_run0 : Option (Grid 12) := box18682_1_gram1_run0Rows.map Grid.ofRows
private theorem box18682_1_gram1_run0_eq : (box18682_1_gram0_left.bind (run row18682Orientation.signs 10 0x82b6864282b68642b271b18481434321b4874371)) = box18682_1_gram1_run0 := by decide +kernel

private theorem box18682_1_gram1_run : box18682_1_gram0_left.bind (run row18682Orientation.signs 10 0x82b6864282b68642b271b18481434321b4874371) = box18682_1_gram1_run0 :=
  box18682_1_gram1_run0_eq

private def box18682_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18682Orientation.signs box18682_1_gram1_run0 0 0 3 4 (88800961472790) false).map Grid.toRows)
private def box18682_1_gram1_left : Option (Grid 12) := box18682_1_gram1_leftRows.map Grid.ofRows
private theorem box18682_1_gram1_left_eq : splitChild? row18682Orientation.signs box18682_1_gram1_run0 0 0 3 4 (88800961472790) false = box18682_1_gram1_left := by decide +kernel

private def box18682_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18682Orientation.signs box18682_1_gram1_run0 0 0 3 4 (88800961472790) true).map Grid.toRows)
private def box18682_1_gram1_right : Option (Grid 12) := box18682_1_gram1_rightRows.map Grid.ofRows
private theorem box18682_1_gram1_right_eq : splitChild? row18682Orientation.signs box18682_1_gram1_run0 0 0 3 4 (88800961472790) true = box18682_1_gram1_right := by decide +kernel

private def box18682_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18682_1_gram1_left.bind (run row18682Orientation.signs 25 0x40b8b062605250212130b2842184608486424280824082b68642b271726140314380824032402130b1842153814340313240))).map Grid.toRows)
private def box18682_1_gram2_run0 : Option (Grid 12) := box18682_1_gram2_run0Rows.map Grid.ofRows
private theorem box18682_1_gram2_run0_eq : (box18682_1_gram1_left.bind (run row18682Orientation.signs 25 0x40b8b062605250212130b2842184608486424280824082b68642b271726140314380824032402130b1842153814340313240)) = box18682_1_gram2_run0 := by decide +kernel

private theorem box18682_1_gram2_run : box18682_1_gram1_left.bind (run row18682Orientation.signs 25 0x40b8b062605250212130b2842184608486424280824082b68642b271726140314380824032402130b1842153814340313240) = box18682_1_gram2_run0 :=
  box18682_1_gram2_run0_eq

def box18682_1_gram2 : Tree 12 := .close 25 0x40b8b062605250212130b2842184608486424280824082b68642b271726140314380824032402130b1842153814340313240
private theorem box18682_1_gram2_checked : box18682_1_gram2.checkToFrom row18682Orientation.signs (fun _ => false) box18682_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box18682_1_gram2_run (by decide +kernel)

private def box18682_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18682_1_gram1_right.bind (run row18682Orientation.signs 15 0x40b8b06260526042b2717261423150212130608486428240324042314031))).map Grid.toRows)
private def box18682_1_gram3_run0 : Option (Grid 12) := box18682_1_gram3_run0Rows.map Grid.ofRows
private theorem box18682_1_gram3_run0_eq : (box18682_1_gram1_right.bind (run row18682Orientation.signs 15 0x40b8b06260526042b2717261423150212130608486428240324042314031)) = box18682_1_gram3_run0 := by decide +kernel

private theorem box18682_1_gram3_run : box18682_1_gram1_right.bind (run row18682Orientation.signs 15 0x40b8b06260526042b2717261423150212130608486428240324042314031) = box18682_1_gram3_run0 :=
  box18682_1_gram3_run0_eq

def box18682_1_gram3 : Tree 12 := .close 15 0x40b8b06260526042b2717261423150212130608486428240324042314031
private theorem box18682_1_gram3_checked : box18682_1_gram3.checkToFrom row18682Orientation.signs (fun _ => false) box18682_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box18682_1_gram3_run (by decide +kernel)

def box18682_1_gram1 : Tree 12 := .split 10 0x82b6864282b68642b271b18481434321b4874371 3 4 (88800961472790) box18682_1_gram2 box18682_1_gram3
private theorem box18682_1_gram1_checked : box18682_1_gram1.checkToFrom row18682Orientation.signs (fun _ => false) box18682_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box18682_1_gram1_run box18682_1_gram1_left_eq box18682_1_gram1_right_eq box18682_1_gram2_checked box18682_1_gram3_checked

private def box18682_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18682_1_gram0_right.bind (run row18682Orientation.signs 13 0x40b8b06260525021b2846084864282b6b27486b9b497b4769674))).map Grid.toRows)
private def box18682_1_gram4_run0 : Option (Grid 12) := box18682_1_gram4_run0Rows.map Grid.ofRows
private theorem box18682_1_gram4_run0_eq : (box18682_1_gram0_right.bind (run row18682Orientation.signs 13 0x40b8b06260525021b2846084864282b6b27486b9b497b4769674)) = box18682_1_gram4_run0 := by decide +kernel

private theorem box18682_1_gram4_run : box18682_1_gram0_right.bind (run row18682Orientation.signs 13 0x40b8b06260525021b2846084864282b6b27486b9b497b4769674) = box18682_1_gram4_run0 :=
  box18682_1_gram4_run0_eq

def box18682_1_gram4 : Tree 12 := .close 13 0x40b8b06260525021b2846084864282b6b27486b9b497b4769674
private theorem box18682_1_gram4_checked : box18682_1_gram4.checkToFrom row18682Orientation.signs (fun _ => false) box18682_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box18682_1_gram4_run (by decide +kernel)

def box18682_1_gram0 : Tree 12 := .split 29 0x82408231823021303210817321532130321087b9b98721532130321087b9b98721532130321087b9215321303210b9878793b173215343802130 4 7 (-108909988732978) box18682_1_gram1 box18682_1_gram4
private theorem box18682_1_gram0_checked : box18682_1_gram0.checkToFrom row18682Orientation.signs (fun _ => false) box18682_1_start = true :=
  Tree.checkToFrom_split_eq box18682_1_gram0_run box18682_1_gram0_left_eq box18682_1_gram0_right_eq box18682_1_gram1_checked box18682_1_gram4_checked

def box18682_1 : CoherenceTree 12 := .box box18682_1_gram0

theorem box18682_1_checked : box18682_1.withAngles row18682Pattern row18682Orientation.signs row18682Cuts
    (fun _ _ => false) (204526754952379, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18682Pattern) (s := row18682Orientation.signs) (cuts := row18682Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 205265626766245)) (t := box18682_1_gram0)
    box18682_1_start_eq box18682_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
