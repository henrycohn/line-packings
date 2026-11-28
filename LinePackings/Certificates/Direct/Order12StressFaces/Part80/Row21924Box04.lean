module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21924Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21924Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21924 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21924_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21924Pattern row21924Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box21924_4_start : Option (Grid 12) := box21924_4_startRows.map Grid.ofRows
private theorem box21924_4_start_eq : (some (angleStart row21924Pattern row21924Cuts (207112806300908, 207482242207841))) = box21924_4_start := by decide +kernel

private def box21924_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_4_start.bind (run row21924Orientation.signs 11 0x537171a4a18421535487a187a0644381853121303210))).map Grid.toRows)
private def box21924_4_gram0_run0 : Option (Grid 12) := box21924_4_gram0_run0Rows.map Grid.ofRows
private theorem box21924_4_gram0_run0_eq : (box21924_4_start.bind (run row21924Orientation.signs 11 0x537171a4a18421535487a187a0644381853121303210)) = box21924_4_gram0_run0 := by decide +kernel

private theorem box21924_4_gram0_run : box21924_4_start.bind (run row21924Orientation.signs 11 0x537171a4a18421535487a187a0644381853121303210) = box21924_4_gram0_run0 :=
  box21924_4_gram0_run0_eq

private def box21924_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_4_gram0_run0 0 0 3 4 (116403304061033) false).map Grid.toRows)
private def box21924_4_gram0_left : Option (Grid 12) := box21924_4_gram0_leftRows.map Grid.ofRows
private theorem box21924_4_gram0_left_eq : splitChild? row21924Orientation.signs box21924_4_gram0_run0 0 0 3 4 (116403304061033) false = box21924_4_gram0_left := by decide +kernel

private def box21924_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_4_gram0_run0 0 0 3 4 (116403304061033) true).map Grid.toRows)
private def box21924_4_gram0_right : Option (Grid 12) := box21924_4_gram0_rightRows.map Grid.ofRows
private theorem box21924_4_gram0_right_eq : splitChild? row21924Orientation.signs box21924_4_gram0_run0 0 0 3 4 (116403304061033) true = box21924_4_gram0_right := by decide +kernel

private def box21924_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_4_gram0_left.bind (run row21924Orientation.signs 11 0x85434385538485745483854354874385857485415431))).map Grid.toRows)
private def box21924_4_gram1_run0 : Option (Grid 12) := box21924_4_gram1_run0Rows.map Grid.ofRows
private theorem box21924_4_gram1_run0_eq : (box21924_4_gram0_left.bind (run row21924Orientation.signs 11 0x85434385538485745483854354874385857485415431)) = box21924_4_gram1_run0 := by decide +kernel

private theorem box21924_4_gram1_run : box21924_4_gram0_left.bind (run row21924Orientation.signs 11 0x85434385538485745483854354874385857485415431) = box21924_4_gram1_run0 :=
  box21924_4_gram1_run0_eq

def box21924_4_gram1 : Tree 12 := .close 11 0x85434385538485745483854354874385857485415431
private theorem box21924_4_gram1_checked : box21924_4_gram1.checkToFrom row21924Orientation.signs (fun _ => false) box21924_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box21924_4_gram1_run (by decide +kernel)

private def box21924_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_4_gram0_right.bind (run row21924Orientation.signs 17 0x32102153213032102153213032102153213032102153213032107384215321303210))).map Grid.toRows)
private def box21924_4_gram2_run0 : Option (Grid 12) := box21924_4_gram2_run0Rows.map Grid.ofRows
private theorem box21924_4_gram2_run0_eq : (box21924_4_gram0_right.bind (run row21924Orientation.signs 17 0x32102153213032102153213032102153213032102153213032107384215321303210)) = box21924_4_gram2_run0 := by decide +kernel

private theorem box21924_4_gram2_run : box21924_4_gram0_right.bind (run row21924Orientation.signs 17 0x32102153213032102153213032102153213032102153213032107384215321303210) = box21924_4_gram2_run0 :=
  box21924_4_gram2_run0_eq

private def box21924_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_4_gram2_run0 0 0 3 4 (144313886423422) false).map Grid.toRows)
private def box21924_4_gram2_left : Option (Grid 12) := box21924_4_gram2_leftRows.map Grid.ofRows
private theorem box21924_4_gram2_left_eq : splitChild? row21924Orientation.signs box21924_4_gram2_run0 0 0 3 4 (144313886423422) false = box21924_4_gram2_left := by decide +kernel

private def box21924_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_4_gram2_run0 0 0 3 4 (144313886423422) true).map Grid.toRows)
private def box21924_4_gram2_right : Option (Grid 12) := box21924_4_gram2_rightRows.map Grid.ofRows
private theorem box21924_4_gram2_right_eq : splitChild? row21924Orientation.signs box21924_4_gram2_run0 0 0 3 4 (144313886423422) true = box21924_4_gram2_right := by decide +kernel

private def box21924_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_4_gram2_left.bind (run row21924Orientation.signs 28 0xa87373a1a130a3b973a8b375a0437532a940a3b973a8a0439460a940a3b960a2a9609460b375a27360a275327384a084a2738043a3414031))).map Grid.toRows)
private def box21924_4_gram3_run0 : Option (Grid 12) := box21924_4_gram3_run0Rows.map Grid.ofRows
private theorem box21924_4_gram3_run0_eq : (box21924_4_gram2_left.bind (run row21924Orientation.signs 28 0xa87373a1a130a3b973a8b375a0437532a940a3b973a8a0439460a940a3b960a2a9609460b375a27360a275327384a084a2738043a3414031)) = box21924_4_gram3_run0 := by decide +kernel

private theorem box21924_4_gram3_run : box21924_4_gram2_left.bind (run row21924Orientation.signs 28 0xa87373a1a130a3b973a8b375a0437532a940a3b973a8a0439460a940a3b960a2a9609460b375a27360a275327384a084a2738043a3414031) = box21924_4_gram3_run0 :=
  box21924_4_gram3_run0_eq

def box21924_4_gram3 : Tree 12 := .close 28 0xa87373a1a130a3b973a8b375a0437532a940a3b973a8a0439460a940a3b960a2a9609460b375a27360a275327384a084a2738043a3414031
private theorem box21924_4_gram3_checked : box21924_4_gram3.checkToFrom row21924Orientation.signs (fun _ => false) box21924_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box21924_4_gram3_run (by decide +kernel)

private def box21924_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_4_gram2_right.bind (run row21924Orientation.signs 1 0x8043))).map Grid.toRows)
private def box21924_4_gram4_run0 : Option (Grid 12) := box21924_4_gram4_run0Rows.map Grid.ofRows
private theorem box21924_4_gram4_run0_eq : (box21924_4_gram2_right.bind (run row21924Orientation.signs 1 0x8043)) = box21924_4_gram4_run0 := by decide +kernel

private theorem box21924_4_gram4_run : box21924_4_gram2_right.bind (run row21924Orientation.signs 1 0x8043) = box21924_4_gram4_run0 :=
  box21924_4_gram4_run0_eq

def box21924_4_gram4 : Tree 12 := .close 1 0x8043
private theorem box21924_4_gram4_checked : box21924_4_gram4.checkToFrom row21924Orientation.signs (fun _ => false) box21924_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box21924_4_gram4_run (by decide +kernel)

def box21924_4_gram2 : Tree 12 := .split 17 0x32102153213032102153213032102153213032102153213032107384215321303210 3 4 (144313886423422) box21924_4_gram3 box21924_4_gram4
private theorem box21924_4_gram2_checked : box21924_4_gram2.checkToFrom row21924Orientation.signs (fun _ => false) box21924_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box21924_4_gram2_run box21924_4_gram2_left_eq box21924_4_gram2_right_eq box21924_4_gram3_checked box21924_4_gram4_checked

def box21924_4_gram0 : Tree 12 := .split 11 0x537171a4a18421535487a187a0644381853121303210 3 4 (116403304061033) box21924_4_gram1 box21924_4_gram2
private theorem box21924_4_gram0_checked : box21924_4_gram0.checkToFrom row21924Orientation.signs (fun _ => false) box21924_4_start = true :=
  Tree.checkToFrom_split_eq box21924_4_gram0_run box21924_4_gram0_left_eq box21924_4_gram0_right_eq box21924_4_gram1_checked box21924_4_gram2_checked

def box21924_4 : CoherenceTree 12 := .box box21924_4_gram0

theorem box21924_4_checked : box21924_4.withAngles row21924Pattern row21924Orientation.signs row21924Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21924Pattern) (s := row21924Orientation.signs) (cuts := row21924Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box21924_4_gram0)
    box21924_4_start_eq box21924_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
