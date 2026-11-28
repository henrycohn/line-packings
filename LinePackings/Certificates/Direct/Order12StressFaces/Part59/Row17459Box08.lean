module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17459Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17459Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17459 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17459_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17459Pattern row17459Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box17459_8_start : Option (Grid 12) := box17459_8_startRows.map Grid.ofRows
private theorem box17459_8_start_eq : (some (angleStart row17459Pattern row17459Cuts (208959985835573, 209329421742506))) = box17459_8_start := by decide +kernel

private def box17459_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_8_start.bind (run row17459Orientation.signs 17 0x745373828762a19476a2a29697a5a9b4ba42b6424031213043b93286926461934253))).map Grid.toRows)
private def box17459_8_gram0_run0 : Option (Grid 12) := box17459_8_gram0_run0Rows.map Grid.ofRows
private theorem box17459_8_gram0_run0_eq : (box17459_8_start.bind (run row17459Orientation.signs 17 0x745373828762a19476a2a29697a5a9b4ba42b6424031213043b93286926461934253)) = box17459_8_gram0_run0 := by decide +kernel

private theorem box17459_8_gram0_run : box17459_8_start.bind (run row17459Orientation.signs 17 0x745373828762a19476a2a29697a5a9b4ba42b6424031213043b93286926461934253) = box17459_8_gram0_run0 :=
  box17459_8_gram0_run0_eq

private def box17459_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17459Orientation.signs box17459_8_gram0_run0 0 0 0 5 (102847547474581) false).map Grid.toRows)
private def box17459_8_gram0_left : Option (Grid 12) := box17459_8_gram0_leftRows.map Grid.ofRows
private theorem box17459_8_gram0_left_eq : splitChild? row17459Orientation.signs box17459_8_gram0_run0 0 0 0 5 (102847547474581) false = box17459_8_gram0_left := by decide +kernel

private def box17459_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17459Orientation.signs box17459_8_gram0_run0 0 0 0 5 (102847547474581) true).map Grid.toRows)
private def box17459_8_gram0_right : Option (Grid 12) := box17459_8_gram0_rightRows.map Grid.ofRows
private theorem box17459_8_gram0_right_eq : splitChild? row17459Orientation.signs box17459_8_gram0_run0 0 0 0 5 (102847547474581) true = box17459_8_gram0_right := by decide +kernel

private def box17459_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_8_gram0_left.bind (run row17459Orientation.signs 2 0x90537052))).map Grid.toRows)
private def box17459_8_gram1_run0 : Option (Grid 12) := box17459_8_gram1_run0Rows.map Grid.ofRows
private theorem box17459_8_gram1_run0_eq : (box17459_8_gram0_left.bind (run row17459Orientation.signs 2 0x90537052)) = box17459_8_gram1_run0 := by decide +kernel

private theorem box17459_8_gram1_run : box17459_8_gram0_left.bind (run row17459Orientation.signs 2 0x90537052) = box17459_8_gram1_run0 :=
  box17459_8_gram1_run0_eq

private def box17459_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17459Orientation.signs box17459_8_gram1_run0 0 0 0 5 (67782533152627) false).map Grid.toRows)
private def box17459_8_gram1_left : Option (Grid 12) := box17459_8_gram1_leftRows.map Grid.ofRows
private theorem box17459_8_gram1_left_eq : splitChild? row17459Orientation.signs box17459_8_gram1_run0 0 0 0 5 (67782533152627) false = box17459_8_gram1_left := by decide +kernel

private def box17459_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17459Orientation.signs box17459_8_gram1_run0 0 0 0 5 (67782533152627) true).map Grid.toRows)
private def box17459_8_gram1_right : Option (Grid 12) := box17459_8_gram1_rightRows.map Grid.ofRows
private theorem box17459_8_gram1_right_eq : splitChild? row17459Orientation.signs box17459_8_gram1_run0 0 0 0 5 (67782533152627) true = box17459_8_gram1_right := by decide +kernel

private def box17459_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_8_gram1_left.bind (run row17459Orientation.signs 5 0x60959053506265906520))).map Grid.toRows)
private def box17459_8_gram2_run0 : Option (Grid 12) := box17459_8_gram2_run0Rows.map Grid.ofRows
private theorem box17459_8_gram2_run0_eq : (box17459_8_gram1_left.bind (run row17459Orientation.signs 5 0x60959053506265906520)) = box17459_8_gram2_run0 := by decide +kernel

private theorem box17459_8_gram2_run : box17459_8_gram1_left.bind (run row17459Orientation.signs 5 0x60959053506265906520) = box17459_8_gram2_run0 :=
  box17459_8_gram2_run0_eq

def box17459_8_gram2 : Tree 12 := .close 5 0x60959053506265906520
private theorem box17459_8_gram2_checked : box17459_8_gram2.checkToFrom row17459Orientation.signs (fun _ => false) box17459_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box17459_8_gram2_run (by decide +kernel)

private def box17459_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_8_gram1_right.bind (run row17459Orientation.signs 32 0x61b8b6a7b18676a26182b6908690b6a7a2968295a9b4ba749253b0817650325081302130321074b997a6a985a875b0949083805387626052659097507650213032108095b05490534052659021505130))).map Grid.toRows)
private def box17459_8_gram3_run0 : Option (Grid 12) := box17459_8_gram3_run0Rows.map Grid.ofRows
private theorem box17459_8_gram3_run0_eq : (box17459_8_gram1_right.bind (run row17459Orientation.signs 32 0x61b8b6a7b18676a26182b6908690b6a7a2968295a9b4ba749253b0817650325081302130321074b997a6a985a875b0949083805387626052659097507650213032108095b05490534052659021505130)) = box17459_8_gram3_run0 := by decide +kernel

private def box17459_8_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_8_gram3_run0.bind (run row17459Orientation.signs 8 0x61b8b6a7b18676a26182b6908690b6a7))).map Grid.toRows)
private def box17459_8_gram3_run32 : Option (Grid 12) := box17459_8_gram3_run32Rows.map Grid.ofRows
private theorem box17459_8_gram3_run32_eq : (box17459_8_gram3_run0.bind (run row17459Orientation.signs 8 0x61b8b6a7b18676a26182b6908690b6a7)) = box17459_8_gram3_run32 := by decide +kernel

private theorem box17459_8_gram3_run : box17459_8_gram1_right.bind (run row17459Orientation.signs 40 0x61b8b6a7b18676a26182b6908690b6a7a2968295a9b4ba749253b0817650325081302130321074b997a6a985a875b0949083805387626052659097507650213032108095b05490534052659021505130) = box17459_8_gram3_run32 :=
  run_from_eq row17459Orientation.signs 32 8 0x61b8b6a7b18676a26182b6908690b6a7a2968295a9b4ba749253b0817650325081302130321074b997a6a985a875b0949083805387626052659097507650213032108095b05490534052659021505130 box17459_8_gram3_run0_eq (box17459_8_gram3_run32_eq)

def box17459_8_gram3 : Tree 12 := .close 40 0x61b8b6a7b18676a26182b6908690b6a7a2968295a9b4ba749253b0817650325081302130321074b997a6a985a875b0949083805387626052659097507650213032108095b05490534052659021505130
private theorem box17459_8_gram3_checked : box17459_8_gram3.checkToFrom row17459Orientation.signs (fun _ => false) box17459_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box17459_8_gram3_run (by decide +kernel)

def box17459_8_gram1 : Tree 12 := .split 2 0x90537052 0 5 (67782533152627) box17459_8_gram2 box17459_8_gram3
private theorem box17459_8_gram1_checked : box17459_8_gram1.checkToFrom row17459Orientation.signs (fun _ => false) box17459_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box17459_8_gram1_run box17459_8_gram1_left_eq box17459_8_gram1_right_eq box17459_8_gram2_checked box17459_8_gram3_checked

private def box17459_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_8_gram0_right.bind (run row17459Orientation.signs 32 0xa096a9b494539043b981a0414031ba909180a960a94043109485a194b09481939453845391438091a04190314031849091804310a094b05480534053914340314350))).map Grid.toRows)
private def box17459_8_gram4_run0 : Option (Grid 12) := box17459_8_gram4_run0Rows.map Grid.ofRows
private theorem box17459_8_gram4_run0_eq : (box17459_8_gram0_right.bind (run row17459Orientation.signs 32 0xa096a9b494539043b981a0414031ba909180a960a94043109485a194b09481939453845391438091a04190314031849091804310a094b05480534053914340314350)) = box17459_8_gram4_run0 := by decide +kernel

private def box17459_8_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_8_gram4_run0.bind (run row17459Orientation.signs 1 0xa096))).map Grid.toRows)
private def box17459_8_gram4_run32 : Option (Grid 12) := box17459_8_gram4_run32Rows.map Grid.ofRows
private theorem box17459_8_gram4_run32_eq : (box17459_8_gram4_run0.bind (run row17459Orientation.signs 1 0xa096)) = box17459_8_gram4_run32 := by decide +kernel

private theorem box17459_8_gram4_run : box17459_8_gram0_right.bind (run row17459Orientation.signs 33 0xa096a9b494539043b981a0414031ba909180a960a94043109485a194b09481939453845391438091a04190314031849091804310a094b05480534053914340314350) = box17459_8_gram4_run32 :=
  run_from_eq row17459Orientation.signs 32 1 0xa096a9b494539043b981a0414031ba909180a960a94043109485a194b09481939453845391438091a04190314031849091804310a094b05480534053914340314350 box17459_8_gram4_run0_eq (box17459_8_gram4_run32_eq)

def box17459_8_gram4 : Tree 12 := .close 33 0xa096a9b494539043b981a0414031ba909180a960a94043109485a194b09481939453845391438091a04190314031849091804310a094b05480534053914340314350
private theorem box17459_8_gram4_checked : box17459_8_gram4.checkToFrom row17459Orientation.signs (fun _ => false) box17459_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box17459_8_gram4_run (by decide +kernel)

def box17459_8_gram0 : Tree 12 := .split 17 0x745373828762a19476a2a29697a5a9b4ba42b6424031213043b93286926461934253 0 5 (102847547474581) box17459_8_gram1 box17459_8_gram4
private theorem box17459_8_gram0_checked : box17459_8_gram0.checkToFrom row17459Orientation.signs (fun _ => false) box17459_8_start = true :=
  Tree.checkToFrom_split_eq box17459_8_gram0_run box17459_8_gram0_left_eq box17459_8_gram0_right_eq box17459_8_gram1_checked box17459_8_gram4_checked

def box17459_8 : CoherenceTree 12 := .box box17459_8_gram0

theorem box17459_8_checked : box17459_8.withAngles row17459Pattern row17459Orientation.signs row17459Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17459Pattern) (s := row17459Orientation.signs) (cuts := row17459Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box17459_8_gram0)
    box17459_8_start_eq box17459_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
