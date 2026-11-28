module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part63.Row18682Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part63.Row18682Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18682 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18682_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18682Pattern row18682Cuts (205265626766245, 206004498580110)))).map Grid.toRows)
private def box18682_2_start : Option (Grid 12) := box18682_2_startRows.map Grid.ofRows
private theorem box18682_2_start_eq : (some (angleStart row18682Pattern row18682Cuts (205265626766245, 206004498580110))) = box18682_2_start := by decide +kernel

private def box18682_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18682_2_start.bind (run row18682Orientation.signs 24 0x82408231823021303210817321532130321087b9b98721532130321087b9b9878793b163215363517531438021303210))).map Grid.toRows)
private def box18682_2_gram0_run0 : Option (Grid 12) := box18682_2_gram0_run0Rows.map Grid.ofRows
private theorem box18682_2_gram0_run0_eq : (box18682_2_start.bind (run row18682Orientation.signs 24 0x82408231823021303210817321532130321087b9b98721532130321087b9b9878793b163215363517531438021303210)) = box18682_2_gram0_run0 := by decide +kernel

private theorem box18682_2_gram0_run : box18682_2_start.bind (run row18682Orientation.signs 24 0x82408231823021303210817321532130321087b9b98721532130321087b9b9878793b163215363517531438021303210) = box18682_2_gram0_run0 :=
  box18682_2_gram0_run0_eq

private def box18682_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18682Orientation.signs box18682_2_gram0_run0 0 0 4 7 (-108650015301997) false).map Grid.toRows)
private def box18682_2_gram0_left : Option (Grid 12) := box18682_2_gram0_leftRows.map Grid.ofRows
private theorem box18682_2_gram0_left_eq : splitChild? row18682Orientation.signs box18682_2_gram0_run0 0 0 4 7 (-108650015301997) false = box18682_2_gram0_left := by decide +kernel

private def box18682_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18682Orientation.signs box18682_2_gram0_run0 0 0 4 7 (-108650015301997) true).map Grid.toRows)
private def box18682_2_gram0_right : Option (Grid 12) := box18682_2_gram0_rightRows.map Grid.ofRows
private theorem box18682_2_gram0_right_eq : splitChild? row18682Orientation.signs box18682_2_gram0_run0 0 0 4 7 (-108650015301997) true = box18682_2_gram0_right := by decide +kernel

private def box18682_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18682_2_gram0_left.bind (run row18682Orientation.signs 6 0x82b68642b271b184b4874371))).map Grid.toRows)
private def box18682_2_gram1_run0 : Option (Grid 12) := box18682_2_gram1_run0Rows.map Grid.ofRows
private theorem box18682_2_gram1_run0_eq : (box18682_2_gram0_left.bind (run row18682Orientation.signs 6 0x82b68642b271b184b4874371)) = box18682_2_gram1_run0 := by decide +kernel

private theorem box18682_2_gram1_run : box18682_2_gram0_left.bind (run row18682Orientation.signs 6 0x82b68642b271b184b4874371) = box18682_2_gram1_run0 :=
  box18682_2_gram1_run0_eq

private def box18682_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18682Orientation.signs box18682_2_gram1_run0 0 0 3 4 (92153205511166) false).map Grid.toRows)
private def box18682_2_gram1_left : Option (Grid 12) := box18682_2_gram1_leftRows.map Grid.ofRows
private theorem box18682_2_gram1_left_eq : splitChild? row18682Orientation.signs box18682_2_gram1_run0 0 0 3 4 (92153205511166) false = box18682_2_gram1_left := by decide +kernel

private def box18682_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18682Orientation.signs box18682_2_gram1_run0 0 0 3 4 (92153205511166) true).map Grid.toRows)
private def box18682_2_gram1_right : Option (Grid 12) := box18682_2_gram1_rightRows.map Grid.ofRows
private theorem box18682_2_gram1_right_eq : splitChild? row18682Orientation.signs box18682_2_gram1_run0 0 0 3 4 (92153205511166) true = box18682_2_gram1_right := by decide +kernel

private def box18682_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18682_2_gram1_left.bind (run row18682Orientation.signs 26 0xb783b34287b0b480b084b0626052403150214380b28460848642213082b68642b2717261824032402130b1847253814340313240))).map Grid.toRows)
private def box18682_2_gram2_run0 : Option (Grid 12) := box18682_2_gram2_run0Rows.map Grid.ofRows
private theorem box18682_2_gram2_run0_eq : (box18682_2_gram1_left.bind (run row18682Orientation.signs 26 0xb783b34287b0b480b084b0626052403150214380b28460848642213082b68642b2717261824032402130b1847253814340313240)) = box18682_2_gram2_run0 := by decide +kernel

private theorem box18682_2_gram2_run : box18682_2_gram1_left.bind (run row18682Orientation.signs 26 0xb783b34287b0b480b084b0626052403150214380b28460848642213082b68642b2717261824032402130b1847253814340313240) = box18682_2_gram2_run0 :=
  box18682_2_gram2_run0_eq

def box18682_2_gram2 : Tree 12 := .close 26 0xb783b34287b0b480b084b0626052403150214380b28460848642213082b68642b2717261824032402130b1847253814340313240
private theorem box18682_2_gram2_checked : box18682_2_gram2.checkToFrom row18682Orientation.signs (fun _ => false) box18682_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box18682_2_gram2_run (by decide +kernel)

private def box18682_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18682_2_gram1_right.bind (run row18682Orientation.signs 26 0xb480b420b084b0626052b27172614031432150212130b18460848174b16372538642634282403240743082b68143704386424031))).map Grid.toRows)
private def box18682_2_gram3_run0 : Option (Grid 12) := box18682_2_gram3_run0Rows.map Grid.ofRows
private theorem box18682_2_gram3_run0_eq : (box18682_2_gram1_right.bind (run row18682Orientation.signs 26 0xb480b420b084b0626052b27172614031432150212130b18460848174b16372538642634282403240743082b68143704386424031)) = box18682_2_gram3_run0 := by decide +kernel

private theorem box18682_2_gram3_run : box18682_2_gram1_right.bind (run row18682Orientation.signs 26 0xb480b420b084b0626052b27172614031432150212130b18460848174b16372538642634282403240743082b68143704386424031) = box18682_2_gram3_run0 :=
  box18682_2_gram3_run0_eq

def box18682_2_gram3 : Tree 12 := .close 26 0xb480b420b084b0626052b27172614031432150212130b18460848174b16372538642634282403240743082b68143704386424031
private theorem box18682_2_gram3_checked : box18682_2_gram3.checkToFrom row18682Orientation.signs (fun _ => false) box18682_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box18682_2_gram3_run (by decide +kernel)

def box18682_2_gram1 : Tree 12 := .split 6 0x82b68642b271b184b4874371 3 4 (92153205511166) box18682_2_gram2 box18682_2_gram3
private theorem box18682_2_gram1_checked : box18682_2_gram1.checkToFrom row18682Orientation.signs (fun _ => false) box18682_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box18682_2_gram1_run box18682_2_gram1_left_eq box18682_2_gram1_right_eq box18682_2_gram2_checked box18682_2_gram3_checked

private def box18682_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18682_2_gram0_right.bind (run row18682Orientation.signs 15 0xb480b42040b8b284b084b06282b6b28482b66084b27486b9b497b4769674))).map Grid.toRows)
private def box18682_2_gram4_run0 : Option (Grid 12) := box18682_2_gram4_run0Rows.map Grid.ofRows
private theorem box18682_2_gram4_run0_eq : (box18682_2_gram0_right.bind (run row18682Orientation.signs 15 0xb480b42040b8b284b084b06282b6b28482b66084b27486b9b497b4769674)) = box18682_2_gram4_run0 := by decide +kernel

private theorem box18682_2_gram4_run : box18682_2_gram0_right.bind (run row18682Orientation.signs 15 0xb480b42040b8b284b084b06282b6b28482b66084b27486b9b497b4769674) = box18682_2_gram4_run0 :=
  box18682_2_gram4_run0_eq

def box18682_2_gram4 : Tree 12 := .close 15 0xb480b42040b8b284b084b06282b6b28482b66084b27486b9b497b4769674
private theorem box18682_2_gram4_checked : box18682_2_gram4.checkToFrom row18682Orientation.signs (fun _ => false) box18682_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box18682_2_gram4_run (by decide +kernel)

def box18682_2_gram0 : Tree 12 := .split 24 0x82408231823021303210817321532130321087b9b98721532130321087b9b9878793b163215363517531438021303210 4 7 (-108650015301997) box18682_2_gram1 box18682_2_gram4
private theorem box18682_2_gram0_checked : box18682_2_gram0.checkToFrom row18682Orientation.signs (fun _ => false) box18682_2_start = true :=
  Tree.checkToFrom_split_eq box18682_2_gram0_run box18682_2_gram0_left_eq box18682_2_gram0_right_eq box18682_2_gram1_checked box18682_2_gram4_checked

def box18682_2 : CoherenceTree 12 := .box box18682_2_gram0

theorem box18682_2_checked : box18682_2.withAngles row18682Pattern row18682Orientation.signs row18682Cuts
    (fun _ _ => false) (205265626766245, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18682Pattern) (s := row18682Orientation.signs) (cuts := row18682Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206004498580110)) (t := box18682_2_gram0)
    box18682_2_start_eq box18682_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
