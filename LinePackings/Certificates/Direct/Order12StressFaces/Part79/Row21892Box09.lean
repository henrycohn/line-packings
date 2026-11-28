module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21892Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21892Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21892 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21892_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21892Pattern row21892Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box21892_9_start : Option (Grid 12) := box21892_9_startRows.map Grid.ofRows
private theorem box21892_9_start_eq : (some (angleStart row21892Pattern row21892Cuts (207851678114774, 208221114021707))) = box21892_9_start := by decide +kernel

private def box21892_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_9_start.bind (run row21892Orientation.signs 15 0xb273215321303210b2a6a265b78321539572537143717351946021303210))).map Grid.toRows)
private def box21892_9_gram0_run0 : Option (Grid 12) := box21892_9_gram0_run0Rows.map Grid.ofRows
private theorem box21892_9_gram0_run0_eq : (box21892_9_start.bind (run row21892Orientation.signs 15 0xb273215321303210b2a6a265b78321539572537143717351946021303210)) = box21892_9_gram0_run0 := by decide +kernel

private theorem box21892_9_gram0_run : box21892_9_start.bind (run row21892Orientation.signs 15 0xb273215321303210b2a6a265b78321539572537143717351946021303210) = box21892_9_gram0_run0 :=
  box21892_9_gram0_run0_eq

private def box21892_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21892Orientation.signs box21892_9_gram0_run0 0 0 2 11 (-105220190652835) false).map Grid.toRows)
private def box21892_9_gram0_left : Option (Grid 12) := box21892_9_gram0_leftRows.map Grid.ofRows
private theorem box21892_9_gram0_left_eq : splitChild? row21892Orientation.signs box21892_9_gram0_run0 0 0 2 11 (-105220190652835) false = box21892_9_gram0_left := by decide +kernel

private def box21892_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21892Orientation.signs box21892_9_gram0_run0 0 0 2 11 (-105220190652835) true).map Grid.toRows)
private def box21892_9_gram0_right : Option (Grid 12) := box21892_9_gram0_rightRows.map Grid.ofRows
private theorem box21892_9_gram0_right_eq : splitChild? row21892Orientation.signs box21892_9_gram0_run0 0 0 2 11 (-105220190652835) true = box21892_9_gram0_right := by decide +kernel

private def box21892_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_9_gram0_left.bind (run row21892Orientation.signs 3 0xb253b5323210))).map Grid.toRows)
private def box21892_9_gram1_run0 : Option (Grid 12) := box21892_9_gram1_run0Rows.map Grid.ofRows
private theorem box21892_9_gram1_run0_eq : (box21892_9_gram0_left.bind (run row21892Orientation.signs 3 0xb253b5323210)) = box21892_9_gram1_run0 := by decide +kernel

private theorem box21892_9_gram1_run : box21892_9_gram0_left.bind (run row21892Orientation.signs 3 0xb253b5323210) = box21892_9_gram1_run0 :=
  box21892_9_gram1_run0_eq

def box21892_9_gram1 : Tree 12 := .close 3 0xb253b5323210
private theorem box21892_9_gram1_checked : box21892_9_gram1.checkToFrom row21892Orientation.signs (fun _ => false) box21892_9_gram0_left = true :=
  Tree.checkToFrom_close_eq box21892_9_gram1_run (by decide +kernel)

private def box21892_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_9_gram0_right.bind (run row21892Orientation.signs 25 0x21303210b2532153a34121303210a154b5732153435121303210549795732153753221303210215321303210215321303210))).map Grid.toRows)
private def box21892_9_gram2_run0 : Option (Grid 12) := box21892_9_gram2_run0Rows.map Grid.ofRows
private theorem box21892_9_gram2_run0_eq : (box21892_9_gram0_right.bind (run row21892Orientation.signs 25 0x21303210b2532153a34121303210a154b5732153435121303210549795732153753221303210215321303210215321303210)) = box21892_9_gram2_run0 := by decide +kernel

private theorem box21892_9_gram2_run : box21892_9_gram0_right.bind (run row21892Orientation.signs 25 0x21303210b2532153a34121303210a154b5732153435121303210549795732153753221303210215321303210215321303210) = box21892_9_gram2_run0 :=
  box21892_9_gram2_run0_eq

private def box21892_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21892Orientation.signs box21892_9_gram2_run0 0 0 3 10 (-18277493447292) false).map Grid.toRows)
private def box21892_9_gram2_left : Option (Grid 12) := box21892_9_gram2_leftRows.map Grid.ofRows
private theorem box21892_9_gram2_left_eq : splitChild? row21892Orientation.signs box21892_9_gram2_run0 0 0 3 10 (-18277493447292) false = box21892_9_gram2_left := by decide +kernel

private def box21892_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21892Orientation.signs box21892_9_gram2_run0 0 0 3 10 (-18277493447292) true).map Grid.toRows)
private def box21892_9_gram2_right : Option (Grid 12) := box21892_9_gram2_rightRows.map Grid.ofRows
private theorem box21892_9_gram2_right_eq : splitChild? row21892Orientation.signs box21892_9_gram2_run0 0 0 3 10 (-18277493447292) true = box21892_9_gram2_right := by decide +kernel

private def box21892_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_9_gram2_left.bind (run row21892Orientation.signs 16 0x32baa3b9a9b8b2a5a265a2b365a2a341a8b9a9b8b2a5a154a9b3a8b3a2b354a3))).map Grid.toRows)
private def box21892_9_gram3_run0 : Option (Grid 12) := box21892_9_gram3_run0Rows.map Grid.ofRows
private theorem box21892_9_gram3_run0_eq : (box21892_9_gram2_left.bind (run row21892Orientation.signs 16 0x32baa3b9a9b8b2a5a265a2b365a2a341a8b9a9b8b2a5a154a9b3a8b3a2b354a3)) = box21892_9_gram3_run0 := by decide +kernel

private theorem box21892_9_gram3_run : box21892_9_gram2_left.bind (run row21892Orientation.signs 16 0x32baa3b9a9b8b2a5a265a2b365a2a341a8b9a9b8b2a5a154a9b3a8b3a2b354a3) = box21892_9_gram3_run0 :=
  box21892_9_gram3_run0_eq

def box21892_9_gram3 : Tree 12 := .close 16 0x32baa3b9a9b8b2a5a265a2b365a2a341a8b9a9b8b2a5a154a9b3a8b3a2b354a3
private theorem box21892_9_gram3_checked : box21892_9_gram3.checkToFrom row21892Orientation.signs (fun _ => false) box21892_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box21892_9_gram3_run (by decide +kernel)

private def box21892_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_9_gram2_right.bind (run row21892Orientation.signs 13 0xa2b3b2a3a253a3b2a321a253a3b2a132a341a253a3b2a132a253))).map Grid.toRows)
private def box21892_9_gram4_run0 : Option (Grid 12) := box21892_9_gram4_run0Rows.map Grid.ofRows
private theorem box21892_9_gram4_run0_eq : (box21892_9_gram2_right.bind (run row21892Orientation.signs 13 0xa2b3b2a3a253a3b2a321a253a3b2a132a341a253a3b2a132a253)) = box21892_9_gram4_run0 := by decide +kernel

private theorem box21892_9_gram4_run : box21892_9_gram2_right.bind (run row21892Orientation.signs 13 0xa2b3b2a3a253a3b2a321a253a3b2a132a341a253a3b2a132a253) = box21892_9_gram4_run0 :=
  box21892_9_gram4_run0_eq

def box21892_9_gram4 : Tree 12 := .close 13 0xa2b3b2a3a253a3b2a321a253a3b2a132a341a253a3b2a132a253
private theorem box21892_9_gram4_checked : box21892_9_gram4.checkToFrom row21892Orientation.signs (fun _ => false) box21892_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box21892_9_gram4_run (by decide +kernel)

def box21892_9_gram2 : Tree 12 := .split 25 0x21303210b2532153a34121303210a154b5732153435121303210549795732153753221303210215321303210215321303210 3 10 (-18277493447292) box21892_9_gram3 box21892_9_gram4
private theorem box21892_9_gram2_checked : box21892_9_gram2.checkToFrom row21892Orientation.signs (fun _ => false) box21892_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box21892_9_gram2_run box21892_9_gram2_left_eq box21892_9_gram2_right_eq box21892_9_gram3_checked box21892_9_gram4_checked

def box21892_9_gram0 : Tree 12 := .split 15 0xb273215321303210b2a6a265b78321539572537143717351946021303210 2 11 (-105220190652835) box21892_9_gram1 box21892_9_gram2
private theorem box21892_9_gram0_checked : box21892_9_gram0.checkToFrom row21892Orientation.signs (fun _ => false) box21892_9_start = true :=
  Tree.checkToFrom_split_eq box21892_9_gram0_run box21892_9_gram0_left_eq box21892_9_gram0_right_eq box21892_9_gram1_checked box21892_9_gram2_checked

def box21892_9 : CoherenceTree 12 := .box box21892_9_gram0

theorem box21892_9_checked : box21892_9.withAngles row21892Pattern row21892Orientation.signs row21892Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21892Pattern) (s := row21892Orientation.signs) (cuts := row21892Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box21892_9_gram0)
    box21892_9_start_eq box21892_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
