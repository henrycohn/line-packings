module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29286Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29286Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29286 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29286_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29286Pattern row29286Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box29286_5_start : Option (Grid 12) := box29286_5_startRows.map Grid.ofRows
private theorem box29286_5_start_eq : (some (angleStart row29286Pattern row29286Cuts (208590549928640, 208959985835573))) = box29286_5_start := by decide +kernel

private def box29286_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29286_5_start.bind (run row29286Orientation.signs 32 0x8031b3a8b0a8a586719498a3b1a391a38163a85340919281a0318031b3a9a586a186618598a391a3ba9385638163a85321303210b3a9a5865386a186638532856185ba9385638163a8538653b3a9b3a8a58653866185))).map Grid.toRows)
private def box29286_5_gram0_run0 : Option (Grid 12) := box29286_5_gram0_run0Rows.map Grid.ofRows
private theorem box29286_5_gram0_run0_eq : (box29286_5_start.bind (run row29286Orientation.signs 32 0x8031b3a8b0a8a586719498a3b1a391a38163a85340919281a0318031b3a9a586a186618598a391a3ba9385638163a85321303210b3a9a5865386a186638532856185ba9385638163a8538653b3a9b3a8a58653866185)) = box29286_5_gram0_run0 := by decide +kernel

private def box29286_5_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29286_5_gram0_run0.bind (run row29286Orientation.signs 11 0x8031b3a8b0a8a586719498a3b1a391a38163a8534091))).map Grid.toRows)
private def box29286_5_gram0_run32 : Option (Grid 12) := box29286_5_gram0_run32Rows.map Grid.ofRows
private theorem box29286_5_gram0_run32_eq : (box29286_5_gram0_run0.bind (run row29286Orientation.signs 11 0x8031b3a8b0a8a586719498a3b1a391a38163a8534091)) = box29286_5_gram0_run32 := by decide +kernel

private theorem box29286_5_gram0_run : box29286_5_start.bind (run row29286Orientation.signs 43 0x8031b3a8b0a8a586719498a3b1a391a38163a85340919281a0318031b3a9a586a186618598a391a3ba9385638163a85321303210b3a9a5865386a186638532856185ba9385638163a8538653b3a9b3a8a58653866185) = box29286_5_gram0_run32 :=
  run_from_eq row29286Orientation.signs 32 11 0x8031b3a8b0a8a586719498a3b1a391a38163a85340919281a0318031b3a9a586a186618598a391a3ba9385638163a85321303210b3a9a5865386a186638532856185ba9385638163a8538653b3a9b3a8a58653866185 box29286_5_gram0_run0_eq (box29286_5_gram0_run32_eq)

private def box29286_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29286Orientation.signs box29286_5_gram0_run32 0 0 1 11 (99778144282973) false).map Grid.toRows)
private def box29286_5_gram0_left : Option (Grid 12) := box29286_5_gram0_leftRows.map Grid.ofRows
private theorem box29286_5_gram0_left_eq : splitChild? row29286Orientation.signs box29286_5_gram0_run32 0 0 1 11 (99778144282973) false = box29286_5_gram0_left := by decide +kernel

private def box29286_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29286Orientation.signs box29286_5_gram0_run32 0 0 1 11 (99778144282973) true).map Grid.toRows)
private def box29286_5_gram0_right : Option (Grid 12) := box29286_5_gram0_rightRows.map Grid.ofRows
private theorem box29286_5_gram0_right_eq : splitChild? row29286Orientation.signs box29286_5_gram0_run32 0 0 1 11 (99778144282973) true = box29286_5_gram0_right := by decide +kernel

private def box29286_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29286_5_gram0_left.bind (run row29286Orientation.signs 16 0x907270919281927197b071902190b740b0a8ba98a893908398b1b09192812190))).map Grid.toRows)
private def box29286_5_gram1_run0 : Option (Grid 12) := box29286_5_gram1_run0Rows.map Grid.ofRows
private theorem box29286_5_gram1_run0_eq : (box29286_5_gram0_left.bind (run row29286Orientation.signs 16 0x907270919281927197b071902190b740b0a8ba98a893908398b1b09192812190)) = box29286_5_gram1_run0 := by decide +kernel

private theorem box29286_5_gram1_run : box29286_5_gram0_left.bind (run row29286Orientation.signs 16 0x907270919281927197b071902190b740b0a8ba98a893908398b1b09192812190) = box29286_5_gram1_run0 :=
  box29286_5_gram1_run0_eq

def box29286_5_gram1 : Tree 12 := .close 16 0x907270919281927197b071902190b740b0a8ba98a893908398b1b09192812190
private theorem box29286_5_gram1_checked : box29286_5_gram1.checkToFrom row29286Orientation.signs (fun _ => false) box29286_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box29286_5_gram1_run (by decide +kernel)

private def box29286_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29286_5_gram0_right.bind (run row29286Orientation.signs 32 0xa1b5b1a391a39281ba902190b3a9b0a8a1b5b1a391a39281a031ba902190b0a8a1b5b1a391a39281a031ba90b3a9b0a8a1b5b1a3a031ba90b3a9b0a8a1b5b1a3a031ba90b0a8a1b5ba90b0a8ba90))).map Grid.toRows)
private def box29286_5_gram2_run0 : Option (Grid 12) := box29286_5_gram2_run0Rows.map Grid.ofRows
private theorem box29286_5_gram2_run0_eq : (box29286_5_gram0_right.bind (run row29286Orientation.signs 32 0xa1b5b1a391a39281ba902190b3a9b0a8a1b5b1a391a39281a031ba902190b0a8a1b5b1a391a39281a031ba90b3a9b0a8a1b5b1a3a031ba90b3a9b0a8a1b5b1a3a031ba90b0a8a1b5ba90b0a8ba90)) = box29286_5_gram2_run0 := by decide +kernel

private def box29286_5_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29286_5_gram2_run0.bind (run row29286Orientation.signs 7 0xa1b5b1a391a39281ba902190b3a9))).map Grid.toRows)
private def box29286_5_gram2_run32 : Option (Grid 12) := box29286_5_gram2_run32Rows.map Grid.ofRows
private theorem box29286_5_gram2_run32_eq : (box29286_5_gram2_run0.bind (run row29286Orientation.signs 7 0xa1b5b1a391a39281ba902190b3a9)) = box29286_5_gram2_run32 := by decide +kernel

private theorem box29286_5_gram2_run : box29286_5_gram0_right.bind (run row29286Orientation.signs 39 0xa1b5b1a391a39281ba902190b3a9b0a8a1b5b1a391a39281a031ba902190b0a8a1b5b1a391a39281a031ba90b3a9b0a8a1b5b1a3a031ba90b3a9b0a8a1b5b1a3a031ba90b0a8a1b5ba90b0a8ba90) = box29286_5_gram2_run32 :=
  run_from_eq row29286Orientation.signs 32 7 0xa1b5b1a391a39281ba902190b3a9b0a8a1b5b1a391a39281a031ba902190b0a8a1b5b1a391a39281a031ba90b3a9b0a8a1b5b1a3a031ba90b3a9b0a8a1b5b1a3a031ba90b0a8a1b5ba90b0a8ba90 box29286_5_gram2_run0_eq (box29286_5_gram2_run32_eq)

private def box29286_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29286Orientation.signs box29286_5_gram2_run32 0 0 3 11 (-93627495056796) false).map Grid.toRows)
private def box29286_5_gram2_left : Option (Grid 12) := box29286_5_gram2_leftRows.map Grid.ofRows
private theorem box29286_5_gram2_left_eq : splitChild? row29286Orientation.signs box29286_5_gram2_run32 0 0 3 11 (-93627495056796) false = box29286_5_gram2_left := by decide +kernel

private def box29286_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29286Orientation.signs box29286_5_gram2_run32 0 0 3 11 (-93627495056796) true).map Grid.toRows)
private def box29286_5_gram2_right : Option (Grid 12) := box29286_5_gram2_rightRows.map Grid.ofRows
private theorem box29286_5_gram2_right_eq : splitChild? row29286Orientation.signs box29286_5_gram2_run32 0 0 3 11 (-93627495056796) true = box29286_5_gram2_right := by decide +kernel

private def box29286_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29286_5_gram2_left.bind (run row29286Orientation.signs 8 0xa1b4ba93a4b1a470b3a9a1b5b1a3ba93))).map Grid.toRows)
private def box29286_5_gram3_run0 : Option (Grid 12) := box29286_5_gram3_run0Rows.map Grid.ofRows
private theorem box29286_5_gram3_run0_eq : (box29286_5_gram2_left.bind (run row29286Orientation.signs 8 0xa1b4ba93a4b1a470b3a9a1b5b1a3ba93)) = box29286_5_gram3_run0 := by decide +kernel

private theorem box29286_5_gram3_run : box29286_5_gram2_left.bind (run row29286Orientation.signs 8 0xa1b4ba93a4b1a470b3a9a1b5b1a3ba93) = box29286_5_gram3_run0 :=
  box29286_5_gram3_run0_eq

def box29286_5_gram3 : Tree 12 := .close 8 0xa1b4ba93a4b1a470b3a9a1b5b1a3ba93
private theorem box29286_5_gram3_checked : box29286_5_gram3.checkToFrom row29286Orientation.signs (fun _ => false) box29286_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box29286_5_gram3_run (by decide +kernel)

private def box29286_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29286_5_gram2_right.bind (run row29286Orientation.signs 32 0x972197a07190213092103210219771b491a371927092709192813281a0319031b7a071902190b0a8a1b57194b1a391a3a89370929281a0312190a1b598b3b1a391a3ba9392812190))).map Grid.toRows)
private def box29286_5_gram4_run0 : Option (Grid 12) := box29286_5_gram4_run0Rows.map Grid.ofRows
private theorem box29286_5_gram4_run0_eq : (box29286_5_gram2_right.bind (run row29286Orientation.signs 32 0x972197a07190213092103210219771b491a371927092709192813281a0319031b7a071902190b0a8a1b57194b1a391a3a89370929281a0312190a1b598b3b1a391a3ba9392812190)) = box29286_5_gram4_run0 := by decide +kernel

private def box29286_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29286_5_gram4_run0.bind (run row29286Orientation.signs 4 0x972197a071902130))).map Grid.toRows)
private def box29286_5_gram4_run32 : Option (Grid 12) := box29286_5_gram4_run32Rows.map Grid.ofRows
private theorem box29286_5_gram4_run32_eq : (box29286_5_gram4_run0.bind (run row29286Orientation.signs 4 0x972197a071902130)) = box29286_5_gram4_run32 := by decide +kernel

private theorem box29286_5_gram4_run : box29286_5_gram2_right.bind (run row29286Orientation.signs 36 0x972197a07190213092103210219771b491a371927092709192813281a0319031b7a071902190b0a8a1b57194b1a391a3a89370929281a0312190a1b598b3b1a391a3ba9392812190) = box29286_5_gram4_run32 :=
  run_from_eq row29286Orientation.signs 32 4 0x972197a07190213092103210219771b491a371927092709192813281a0319031b7a071902190b0a8a1b57194b1a391a3a89370929281a0312190a1b598b3b1a391a3ba9392812190 box29286_5_gram4_run0_eq (box29286_5_gram4_run32_eq)

def box29286_5_gram4 : Tree 12 := .close 36 0x972197a07190213092103210219771b491a371927092709192813281a0319031b7a071902190b0a8a1b57194b1a391a3a89370929281a0312190a1b598b3b1a391a3ba9392812190
private theorem box29286_5_gram4_checked : box29286_5_gram4.checkToFrom row29286Orientation.signs (fun _ => false) box29286_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box29286_5_gram4_run (by decide +kernel)

def box29286_5_gram2 : Tree 12 := .split 39 0xa1b5b1a391a39281ba902190b3a9b0a8a1b5b1a391a39281a031ba902190b0a8a1b5b1a391a39281a031ba90b3a9b0a8a1b5b1a3a031ba90b3a9b0a8a1b5b1a3a031ba90b0a8a1b5ba90b0a8ba90 3 11 (-93627495056796) box29286_5_gram3 box29286_5_gram4
private theorem box29286_5_gram2_checked : box29286_5_gram2.checkToFrom row29286Orientation.signs (fun _ => false) box29286_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box29286_5_gram2_run box29286_5_gram2_left_eq box29286_5_gram2_right_eq box29286_5_gram3_checked box29286_5_gram4_checked

def box29286_5_gram0 : Tree 12 := .split 43 0x8031b3a8b0a8a586719498a3b1a391a38163a85340919281a0318031b3a9a586a186618598a391a3ba9385638163a85321303210b3a9a5865386a186638532856185ba9385638163a8538653b3a9b3a8a58653866185 1 11 (99778144282973) box29286_5_gram1 box29286_5_gram2
private theorem box29286_5_gram0_checked : box29286_5_gram0.checkToFrom row29286Orientation.signs (fun _ => false) box29286_5_start = true :=
  Tree.checkToFrom_split_eq box29286_5_gram0_run box29286_5_gram0_left_eq box29286_5_gram0_right_eq box29286_5_gram1_checked box29286_5_gram2_checked

def box29286_5 : CoherenceTree 12 := .box box29286_5_gram0

theorem box29286_5_checked : box29286_5.withAngles row29286Pattern row29286Orientation.signs row29286Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29286Pattern) (s := row29286Orientation.signs) (cuts := row29286Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box29286_5_gram0)
    box29286_5_start_eq box29286_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
