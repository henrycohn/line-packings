module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21892Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21892Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21892 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21892_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21892Pattern row21892Cuts (208959985835573, 209698857649439)))).map Grid.toRows)
private def box21892_11_start : Option (Grid 12) := box21892_11_startRows.map Grid.ofRows
private theorem box21892_11_start_eq : (some (angleStart row21892Pattern row21892Cuts (208959985835573, 209698857649439))) = box21892_11_start := by decide +kernel

private def box21892_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_11_start.bind (run row21892Orientation.signs 32 0x5497a154957321537532435121303210549795732153753221303210215321303210215321303210215321303210b2a6a265b783215365a2957285715371735132518531946021303210))).map Grid.toRows)
private def box21892_11_gram0_run0 : Option (Grid 12) := box21892_11_gram0_run0Rows.map Grid.ofRows
private theorem box21892_11_gram0_run0_eq : (box21892_11_start.bind (run row21892Orientation.signs 32 0x5497a154957321537532435121303210549795732153753221303210215321303210215321303210215321303210b2a6a265b783215365a2957285715371735132518531946021303210)) = box21892_11_gram0_run0 := by decide +kernel

private def box21892_11_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_11_gram0_run0.bind (run row21892Orientation.signs 5 0x5497a154957321537532))).map Grid.toRows)
private def box21892_11_gram0_run32 : Option (Grid 12) := box21892_11_gram0_run32Rows.map Grid.ofRows
private theorem box21892_11_gram0_run32_eq : (box21892_11_gram0_run0.bind (run row21892Orientation.signs 5 0x5497a154957321537532)) = box21892_11_gram0_run32 := by decide +kernel

private theorem box21892_11_gram0_run : box21892_11_start.bind (run row21892Orientation.signs 37 0x5497a154957321537532435121303210549795732153753221303210215321303210215321303210215321303210b2a6a265b783215365a2957285715371735132518531946021303210) = box21892_11_gram0_run32 :=
  run_from_eq row21892Orientation.signs 32 5 0x5497a154957321537532435121303210549795732153753221303210215321303210215321303210215321303210b2a6a265b783215365a2957285715371735132518531946021303210 box21892_11_gram0_run0_eq (box21892_11_gram0_run32_eq)

private def box21892_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21892Orientation.signs box21892_11_gram0_run32 0 0 3 10 (-9445285354501) false).map Grid.toRows)
private def box21892_11_gram0_left : Option (Grid 12) := box21892_11_gram0_leftRows.map Grid.ofRows
private theorem box21892_11_gram0_left_eq : splitChild? row21892Orientation.signs box21892_11_gram0_run32 0 0 3 10 (-9445285354501) false = box21892_11_gram0_left := by decide +kernel

private def box21892_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21892Orientation.signs box21892_11_gram0_run32 0 0 3 10 (-9445285354501) true).map Grid.toRows)
private def box21892_11_gram0_right : Option (Grid 12) := box21892_11_gram0_rightRows.map Grid.ofRows
private theorem box21892_11_gram0_right_eq : splitChild? row21892Orientation.signs box21892_11_gram0_run32 0 0 3 10 (-9445285354501) true = box21892_11_gram0_right := by decide +kernel

private def box21892_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_11_gram0_left.bind (run row21892Orientation.signs 20 0x312032bab2a5a265a2b365a2a3413210b2a5a154a2b354a3b573b273215375324351a34121303210))).map Grid.toRows)
private def box21892_11_gram1_run0 : Option (Grid 12) := box21892_11_gram1_run0Rows.map Grid.ofRows
private theorem box21892_11_gram1_run0_eq : (box21892_11_gram0_left.bind (run row21892Orientation.signs 20 0x312032bab2a5a265a2b365a2a3413210b2a5a154a2b354a3b573b273215375324351a34121303210)) = box21892_11_gram1_run0 := by decide +kernel

private theorem box21892_11_gram1_run : box21892_11_gram0_left.bind (run row21892Orientation.signs 20 0x312032bab2a5a265a2b365a2a3413210b2a5a154a2b354a3b573b273215375324351a34121303210) = box21892_11_gram1_run0 :=
  box21892_11_gram1_run0_eq

def box21892_11_gram1 : Tree 12 := .close 20 0x312032bab2a5a265a2b365a2a3413210b2a5a154a2b354a3b573b273215375324351a34121303210
private theorem box21892_11_gram1_checked : box21892_11_gram1.checkToFrom row21892Orientation.signs (fun _ => false) box21892_11_gram0_left = true :=
  Tree.checkToFrom_close_eq box21892_11_gram1_run (by decide +kernel)

private def box21892_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_11_gram0_right.bind (run row21892Orientation.signs 6 0xa321a253a321b273a253a341))).map Grid.toRows)
private def box21892_11_gram2_run0 : Option (Grid 12) := box21892_11_gram2_run0Rows.map Grid.ofRows
private theorem box21892_11_gram2_run0_eq : (box21892_11_gram0_right.bind (run row21892Orientation.signs 6 0xa321a253a321b273a253a341)) = box21892_11_gram2_run0 := by decide +kernel

private theorem box21892_11_gram2_run : box21892_11_gram0_right.bind (run row21892Orientation.signs 6 0xa321a253a321b273a253a341) = box21892_11_gram2_run0 :=
  box21892_11_gram2_run0_eq

private def box21892_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21892Orientation.signs box21892_11_gram2_run0 0 0 2 11 (-20870293835290) false).map Grid.toRows)
private def box21892_11_gram2_left : Option (Grid 12) := box21892_11_gram2_leftRows.map Grid.ofRows
private theorem box21892_11_gram2_left_eq : splitChild? row21892Orientation.signs box21892_11_gram2_run0 0 0 2 11 (-20870293835290) false = box21892_11_gram2_left := by decide +kernel

private def box21892_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21892Orientation.signs box21892_11_gram2_run0 0 0 2 11 (-20870293835290) true).map Grid.toRows)
private def box21892_11_gram2_right : Option (Grid 12) := box21892_11_gram2_rightRows.map Grid.ofRows
private theorem box21892_11_gram2_right_eq : splitChild? row21892Orientation.signs box21892_11_gram2_run0 0 0 2 11 (-20870293835290) true = box21892_11_gram2_right := by decide +kernel

private def box21892_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_11_gram2_left.bind (run row21892Orientation.signs 4 0xa5b3b5a3a3b2b532))).map Grid.toRows)
private def box21892_11_gram3_run0 : Option (Grid 12) := box21892_11_gram3_run0Rows.map Grid.ofRows
private theorem box21892_11_gram3_run0_eq : (box21892_11_gram2_left.bind (run row21892Orientation.signs 4 0xa5b3b5a3a3b2b532)) = box21892_11_gram3_run0 := by decide +kernel

private theorem box21892_11_gram3_run : box21892_11_gram2_left.bind (run row21892Orientation.signs 4 0xa5b3b5a3a3b2b532) = box21892_11_gram3_run0 :=
  box21892_11_gram3_run0_eq

def box21892_11_gram3 : Tree 12 := .close 4 0xa5b3b5a3a3b2b532
private theorem box21892_11_gram3_checked : box21892_11_gram3.checkToFrom row21892Orientation.signs (fun _ => false) box21892_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box21892_11_gram3_run (by decide +kernel)

private def box21892_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_11_gram2_right.bind (run row21892Orientation.signs 5 0x85b3b5a3a3b2b5a2b532))).map Grid.toRows)
private def box21892_11_gram4_run0 : Option (Grid 12) := box21892_11_gram4_run0Rows.map Grid.ofRows
private theorem box21892_11_gram4_run0_eq : (box21892_11_gram2_right.bind (run row21892Orientation.signs 5 0x85b3b5a3a3b2b5a2b532)) = box21892_11_gram4_run0 := by decide +kernel

private theorem box21892_11_gram4_run : box21892_11_gram2_right.bind (run row21892Orientation.signs 5 0x85b3b5a3a3b2b5a2b532) = box21892_11_gram4_run0 :=
  box21892_11_gram4_run0_eq

def box21892_11_gram4 : Tree 12 := .close 5 0x85b3b5a3a3b2b5a2b532
private theorem box21892_11_gram4_checked : box21892_11_gram4.checkToFrom row21892Orientation.signs (fun _ => false) box21892_11_gram2_right = true :=
  Tree.checkToFrom_close_eq box21892_11_gram4_run (by decide +kernel)

def box21892_11_gram2 : Tree 12 := .split 6 0xa321a253a321b273a253a341 2 11 (-20870293835290) box21892_11_gram3 box21892_11_gram4
private theorem box21892_11_gram2_checked : box21892_11_gram2.checkToFrom row21892Orientation.signs (fun _ => false) box21892_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box21892_11_gram2_run box21892_11_gram2_left_eq box21892_11_gram2_right_eq box21892_11_gram3_checked box21892_11_gram4_checked

def box21892_11_gram0 : Tree 12 := .split 37 0x5497a154957321537532435121303210549795732153753221303210215321303210215321303210215321303210b2a6a265b783215365a2957285715371735132518531946021303210 3 10 (-9445285354501) box21892_11_gram1 box21892_11_gram2
private theorem box21892_11_gram0_checked : box21892_11_gram0.checkToFrom row21892Orientation.signs (fun _ => false) box21892_11_start = true :=
  Tree.checkToFrom_split_eq box21892_11_gram0_run box21892_11_gram0_left_eq box21892_11_gram0_right_eq box21892_11_gram1_checked box21892_11_gram2_checked

def box21892_11 : CoherenceTree 12 := .box box21892_11_gram0

theorem box21892_11_checked : box21892_11.withAngles row21892Pattern row21892Orientation.signs row21892Cuts
    (fun _ _ => false) (208959985835573, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21892Pattern) (s := row21892Orientation.signs) (cuts := row21892Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209698857649439)) (t := box21892_11_gram0)
    box21892_11_start_eq box21892_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
