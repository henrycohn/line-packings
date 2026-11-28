module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27086Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27086Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27086 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27086_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27086Pattern row27086Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box27086_0_start : Option (Grid 12) := box27086_0_startRows.map Grid.ofRows
private theorem box27086_0_start_eq : (some (angleStart row27086Pattern row27086Cuts (203787883138514, 204157319045446))) = box27086_0_start := by decide +kernel

private def box27086_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_0_start.bind (run row27086Orientation.signs 9 0xa253321064baa0b4a0436092b04190412150))).map Grid.toRows)
private def box27086_0_gram0_run0 : Option (Grid 12) := box27086_0_gram0_run0Rows.map Grid.ofRows
private theorem box27086_0_gram0_run0_eq : (box27086_0_start.bind (run row27086Orientation.signs 9 0xa253321064baa0b4a0436092b04190412150)) = box27086_0_gram0_run0 := by decide +kernel

private theorem box27086_0_gram0_run : box27086_0_start.bind (run row27086Orientation.signs 9 0xa253321064baa0b4a0436092b04190412150) = box27086_0_gram0_run0 :=
  box27086_0_gram0_run0_eq

private def box27086_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_0_gram0_run0 0 0 0 6 (111307121307477) false).map Grid.toRows)
private def box27086_0_gram0_left : Option (Grid 12) := box27086_0_gram0_leftRows.map Grid.ofRows
private theorem box27086_0_gram0_left_eq : splitChild? row27086Orientation.signs box27086_0_gram0_run0 0 0 0 6 (111307121307477) false = box27086_0_gram0_left := by decide +kernel

private def box27086_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_0_gram0_run0 0 0 0 6 (111307121307477) true).map Grid.toRows)
private def box27086_0_gram0_right : Option (Grid 12) := box27086_0_gram0_rightRows.map Grid.ofRows
private theorem box27086_0_gram0_right_eq : splitChild? row27086Orientation.signs box27086_0_gram0_run0 0 0 0 6 (111307121307477) true = box27086_0_gram0_right := by decide +kernel

private def box27086_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_0_gram0_left.bind (run row27086Orientation.signs 5 0x30a880a6a08680a3a062))).map Grid.toRows)
private def box27086_0_gram1_run0 : Option (Grid 12) := box27086_0_gram1_run0Rows.map Grid.ofRows
private theorem box27086_0_gram1_run0_eq : (box27086_0_gram0_left.bind (run row27086Orientation.signs 5 0x30a880a6a08680a3a062)) = box27086_0_gram1_run0 := by decide +kernel

private theorem box27086_0_gram1_run : box27086_0_gram0_left.bind (run row27086Orientation.signs 5 0x30a880a6a08680a3a062) = box27086_0_gram1_run0 :=
  box27086_0_gram1_run0_eq

def box27086_0_gram1 : Tree 12 := .close 5 0x30a880a6a08680a3a062
private theorem box27086_0_gram1_checked : box27086_0_gram1.checkToFrom row27086Orientation.signs (fun _ => false) box27086_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box27086_0_gram1_run (by decide +kernel)

private def box27086_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_0_gram0_right.bind (run row27086Orientation.signs 7 0xa5b3b310b1a4a140a130b0a4a062))).map Grid.toRows)
private def box27086_0_gram2_run0 : Option (Grid 12) := box27086_0_gram2_run0Rows.map Grid.ofRows
private theorem box27086_0_gram2_run0_eq : (box27086_0_gram0_right.bind (run row27086Orientation.signs 7 0xa5b3b310b1a4a140a130b0a4a062)) = box27086_0_gram2_run0 := by decide +kernel

private theorem box27086_0_gram2_run : box27086_0_gram0_right.bind (run row27086Orientation.signs 7 0xa5b3b310b1a4a140a130b0a4a062) = box27086_0_gram2_run0 :=
  box27086_0_gram2_run0_eq

private def box27086_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_0_gram2_run0 0 0 4 6 (-124298901499678) false).map Grid.toRows)
private def box27086_0_gram2_left : Option (Grid 12) := box27086_0_gram2_leftRows.map Grid.ofRows
private theorem box27086_0_gram2_left_eq : splitChild? row27086Orientation.signs box27086_0_gram2_run0 0 0 4 6 (-124298901499678) false = box27086_0_gram2_left := by decide +kernel

private def box27086_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_0_gram2_run0 0 0 4 6 (-124298901499678) true).map Grid.toRows)
private def box27086_0_gram2_right : Option (Grid 12) := box27086_0_gram2_rightRows.map Grid.ofRows
private theorem box27086_0_gram2_right_eq : splitChild? row27086Orientation.signs box27086_0_gram2_run0 0 0 4 6 (-124298901499678) true = box27086_0_gram2_right := by decide +kernel

private def box27086_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_0_gram2_left.bind (run row27086Orientation.signs 2 0x42a661a4))).map Grid.toRows)
private def box27086_0_gram3_run0 : Option (Grid 12) := box27086_0_gram3_run0Rows.map Grid.ofRows
private theorem box27086_0_gram3_run0_eq : (box27086_0_gram2_left.bind (run row27086Orientation.signs 2 0x42a661a4)) = box27086_0_gram3_run0 := by decide +kernel

private theorem box27086_0_gram3_run : box27086_0_gram2_left.bind (run row27086Orientation.signs 2 0x42a661a4) = box27086_0_gram3_run0 :=
  box27086_0_gram3_run0_eq

private def box27086_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_0_gram3_run0 0 0 0 6 (157732220176461) false).map Grid.toRows)
private def box27086_0_gram3_left : Option (Grid 12) := box27086_0_gram3_leftRows.map Grid.ofRows
private theorem box27086_0_gram3_left_eq : splitChild? row27086Orientation.signs box27086_0_gram3_run0 0 0 0 6 (157732220176461) false = box27086_0_gram3_left := by decide +kernel

private def box27086_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_0_gram3_run0 0 0 0 6 (157732220176461) true).map Grid.toRows)
private def box27086_0_gram3_right : Option (Grid 12) := box27086_0_gram3_rightRows.map Grid.ofRows
private theorem box27086_0_gram3_right_eq : splitChild? row27086Orientation.signs box27086_0_gram3_run0 0 0 0 6 (157732220176461) true = box27086_0_gram3_right := by decide +kernel

private def box27086_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_0_gram3_left.bind (run row27086Orientation.signs 6 0xa940a92090b6b0a460a4a062))).map Grid.toRows)
private def box27086_0_gram4_run0 : Option (Grid 12) := box27086_0_gram4_run0Rows.map Grid.ofRows
private theorem box27086_0_gram4_run0_eq : (box27086_0_gram3_left.bind (run row27086Orientation.signs 6 0xa940a92090b6b0a460a4a062)) = box27086_0_gram4_run0 := by decide +kernel

private theorem box27086_0_gram4_run : box27086_0_gram3_left.bind (run row27086Orientation.signs 6 0xa940a92090b6b0a460a4a062) = box27086_0_gram4_run0 :=
  box27086_0_gram4_run0_eq

def box27086_0_gram4 : Tree 12 := .close 6 0xa940a92090b6b0a460a4a062
private theorem box27086_0_gram4_checked : box27086_0_gram4.checkToFrom row27086Orientation.signs (fun _ => false) box27086_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box27086_0_gram4_run (by decide +kernel)

private def box27086_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_0_gram3_right.bind (run row27086Orientation.signs 15 0x4230321042ba329442319321b24021303210329442319321b26021606120))).map Grid.toRows)
private def box27086_0_gram5_run0 : Option (Grid 12) := box27086_0_gram5_run0Rows.map Grid.ofRows
private theorem box27086_0_gram5_run0_eq : (box27086_0_gram3_right.bind (run row27086Orientation.signs 15 0x4230321042ba329442319321b24021303210329442319321b26021606120)) = box27086_0_gram5_run0 := by decide +kernel

private theorem box27086_0_gram5_run : box27086_0_gram3_right.bind (run row27086Orientation.signs 15 0x4230321042ba329442319321b24021303210329442319321b26021606120) = box27086_0_gram5_run0 :=
  box27086_0_gram5_run0_eq

def box27086_0_gram5 : Tree 12 := .close 15 0x4230321042ba329442319321b24021303210329442319321b26021606120
private theorem box27086_0_gram5_checked : box27086_0_gram5.checkToFrom row27086Orientation.signs (fun _ => false) box27086_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box27086_0_gram5_run (by decide +kernel)

def box27086_0_gram3 : Tree 12 := .split 2 0x42a661a4 0 6 (157732220176461) box27086_0_gram4 box27086_0_gram5
private theorem box27086_0_gram3_checked : box27086_0_gram3.checkToFrom row27086Orientation.signs (fun _ => false) box27086_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box27086_0_gram3_run box27086_0_gram3_left_eq box27086_0_gram3_right_eq box27086_0_gram4_checked box27086_0_gram5_checked

private def box27086_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_0_gram2_right.bind (run row27086Orientation.signs 25 0x3240423042a632944231932121904210321064ba90b6ba9660b491a4b0a4a0622190a94090b642a660b491a490a4a964a253))).map Grid.toRows)
private def box27086_0_gram6_run0 : Option (Grid 12) := box27086_0_gram6_run0Rows.map Grid.ofRows
private theorem box27086_0_gram6_run0_eq : (box27086_0_gram2_right.bind (run row27086Orientation.signs 25 0x3240423042a632944231932121904210321064ba90b6ba9660b491a4b0a4a0622190a94090b642a660b491a490a4a964a253)) = box27086_0_gram6_run0 := by decide +kernel

private theorem box27086_0_gram6_run : box27086_0_gram2_right.bind (run row27086Orientation.signs 25 0x3240423042a632944231932121904210321064ba90b6ba9660b491a4b0a4a0622190a94090b642a660b491a490a4a964a253) = box27086_0_gram6_run0 :=
  box27086_0_gram6_run0_eq

def box27086_0_gram6 : Tree 12 := .close 25 0x3240423042a632944231932121904210321064ba90b6ba9660b491a4b0a4a0622190a94090b642a660b491a490a4a964a253
private theorem box27086_0_gram6_checked : box27086_0_gram6.checkToFrom row27086Orientation.signs (fun _ => false) box27086_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box27086_0_gram6_run (by decide +kernel)

def box27086_0_gram2 : Tree 12 := .split 7 0xa5b3b310b1a4a140a130b0a4a062 4 6 (-124298901499678) box27086_0_gram3 box27086_0_gram6
private theorem box27086_0_gram2_checked : box27086_0_gram2.checkToFrom row27086Orientation.signs (fun _ => false) box27086_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box27086_0_gram2_run box27086_0_gram2_left_eq box27086_0_gram2_right_eq box27086_0_gram3_checked box27086_0_gram6_checked

def box27086_0_gram0 : Tree 12 := .split 9 0xa253321064baa0b4a0436092b04190412150 0 6 (111307121307477) box27086_0_gram1 box27086_0_gram2
private theorem box27086_0_gram0_checked : box27086_0_gram0.checkToFrom row27086Orientation.signs (fun _ => false) box27086_0_start = true :=
  Tree.checkToFrom_split_eq box27086_0_gram0_run box27086_0_gram0_left_eq box27086_0_gram0_right_eq box27086_0_gram1_checked box27086_0_gram2_checked

def box27086_0 : CoherenceTree 12 := .box box27086_0_gram0

theorem box27086_0_checked : box27086_0.withAngles row27086Pattern row27086Orientation.signs row27086Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27086Pattern) (s := row27086Orientation.signs) (cuts := row27086Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box27086_0_gram0)
    box27086_0_start_eq box27086_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
