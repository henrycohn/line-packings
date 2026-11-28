module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27086Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27086Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27086 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27086_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27086Pattern row27086Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box27086_1_start : Option (Grid 12) := box27086_1_startRows.map Grid.ofRows
private theorem box27086_1_start_eq : (some (angleStart row27086Pattern row27086Cuts (204157319045446, 204526754952379))) = box27086_1_start := by decide +kernel

private def box27086_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_1_start.bind (run row27086Orientation.signs 7 0xa2533210a0b4a043609290412150))).map Grid.toRows)
private def box27086_1_gram0_run0 : Option (Grid 12) := box27086_1_gram0_run0Rows.map Grid.ofRows
private theorem box27086_1_gram0_run0_eq : (box27086_1_start.bind (run row27086Orientation.signs 7 0xa2533210a0b4a043609290412150)) = box27086_1_gram0_run0 := by decide +kernel

private theorem box27086_1_gram0_run : box27086_1_start.bind (run row27086Orientation.signs 7 0xa2533210a0b4a043609290412150) = box27086_1_gram0_run0 :=
  box27086_1_gram0_run0_eq

private def box27086_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_1_gram0_run0 0 0 0 6 (111192209133547) false).map Grid.toRows)
private def box27086_1_gram0_left : Option (Grid 12) := box27086_1_gram0_leftRows.map Grid.ofRows
private theorem box27086_1_gram0_left_eq : splitChild? row27086Orientation.signs box27086_1_gram0_run0 0 0 0 6 (111192209133547) false = box27086_1_gram0_left := by decide +kernel

private def box27086_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_1_gram0_run0 0 0 0 6 (111192209133547) true).map Grid.toRows)
private def box27086_1_gram0_right : Option (Grid 12) := box27086_1_gram0_rightRows.map Grid.ofRows
private theorem box27086_1_gram0_right_eq : splitChild? row27086Orientation.signs box27086_1_gram0_run0 0 0 0 6 (111192209133547) true = box27086_1_gram0_right := by decide +kernel

private def box27086_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_1_gram0_left.bind (run row27086Orientation.signs 5 0xa83080a6a08680a3a062))).map Grid.toRows)
private def box27086_1_gram1_run0 : Option (Grid 12) := box27086_1_gram1_run0Rows.map Grid.ofRows
private theorem box27086_1_gram1_run0_eq : (box27086_1_gram0_left.bind (run row27086Orientation.signs 5 0xa83080a6a08680a3a062)) = box27086_1_gram1_run0 := by decide +kernel

private theorem box27086_1_gram1_run : box27086_1_gram0_left.bind (run row27086Orientation.signs 5 0xa83080a6a08680a3a062) = box27086_1_gram1_run0 :=
  box27086_1_gram1_run0_eq

def box27086_1_gram1 : Tree 12 := .close 5 0xa83080a6a08680a3a062
private theorem box27086_1_gram1_checked : box27086_1_gram1.checkToFrom row27086Orientation.signs (fun _ => false) box27086_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box27086_1_gram1_run (by decide +kernel)

private def box27086_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_1_gram0_right.bind (run row27086Orientation.signs 6 0xb310b1a4a130b0a4b062a062))).map Grid.toRows)
private def box27086_1_gram2_run0 : Option (Grid 12) := box27086_1_gram2_run0Rows.map Grid.ofRows
private theorem box27086_1_gram2_run0_eq : (box27086_1_gram0_right.bind (run row27086Orientation.signs 6 0xb310b1a4a130b0a4b062a062)) = box27086_1_gram2_run0 := by decide +kernel

private theorem box27086_1_gram2_run : box27086_1_gram0_right.bind (run row27086Orientation.signs 6 0xb310b1a4a130b0a4b062a062) = box27086_1_gram2_run0 :=
  box27086_1_gram2_run0_eq

private def box27086_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_1_gram2_run0 0 0 4 6 (-124929373640301) false).map Grid.toRows)
private def box27086_1_gram2_left : Option (Grid 12) := box27086_1_gram2_leftRows.map Grid.ofRows
private theorem box27086_1_gram2_left_eq : splitChild? row27086Orientation.signs box27086_1_gram2_run0 0 0 4 6 (-124929373640301) false = box27086_1_gram2_left := by decide +kernel

private def box27086_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_1_gram2_run0 0 0 4 6 (-124929373640301) true).map Grid.toRows)
private def box27086_1_gram2_right : Option (Grid 12) := box27086_1_gram2_rightRows.map Grid.ofRows
private theorem box27086_1_gram2_right_eq : splitChild? row27086Orientation.signs box27086_1_gram2_run0 0 0 4 6 (-124929373640301) true = box27086_1_gram2_right := by decide +kernel

private def box27086_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_1_gram2_left.bind (run row27086Orientation.signs 1 0x42a6))).map Grid.toRows)
private def box27086_1_gram3_run0 : Option (Grid 12) := box27086_1_gram3_run0Rows.map Grid.ofRows
private theorem box27086_1_gram3_run0_eq : (box27086_1_gram2_left.bind (run row27086Orientation.signs 1 0x42a6)) = box27086_1_gram3_run0 := by decide +kernel

private theorem box27086_1_gram3_run : box27086_1_gram2_left.bind (run row27086Orientation.signs 1 0x42a6) = box27086_1_gram3_run0 :=
  box27086_1_gram3_run0_eq

private def box27086_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_1_gram3_run0 0 0 0 6 (157859482042963) false).map Grid.toRows)
private def box27086_1_gram3_left : Option (Grid 12) := box27086_1_gram3_leftRows.map Grid.ofRows
private theorem box27086_1_gram3_left_eq : splitChild? row27086Orientation.signs box27086_1_gram3_run0 0 0 0 6 (157859482042963) false = box27086_1_gram3_left := by decide +kernel

private def box27086_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_1_gram3_run0 0 0 0 6 (157859482042963) true).map Grid.toRows)
private def box27086_1_gram3_right : Option (Grid 12) := box27086_1_gram3_rightRows.map Grid.ofRows
private theorem box27086_1_gram3_right_eq : splitChild? row27086Orientation.signs box27086_1_gram3_run0 0 0 0 6 (157859482042963) true = box27086_1_gram3_right := by decide +kernel

private def box27086_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_1_gram3_left.bind (run row27086Orientation.signs 7 0xa980a94090b6b0a460a480a3a062))).map Grid.toRows)
private def box27086_1_gram4_run0 : Option (Grid 12) := box27086_1_gram4_run0Rows.map Grid.ofRows
private theorem box27086_1_gram4_run0_eq : (box27086_1_gram3_left.bind (run row27086Orientation.signs 7 0xa980a94090b6b0a460a480a3a062)) = box27086_1_gram4_run0 := by decide +kernel

private theorem box27086_1_gram4_run : box27086_1_gram3_left.bind (run row27086Orientation.signs 7 0xa980a94090b6b0a460a480a3a062) = box27086_1_gram4_run0 :=
  box27086_1_gram4_run0_eq

def box27086_1_gram4 : Tree 12 := .close 7 0xa980a94090b6b0a460a480a3a062
private theorem box27086_1_gram4_checked : box27086_1_gram4.checkToFrom row27086Orientation.signs (fun _ => false) box27086_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box27086_1_gram4_run (by decide +kernel)

private def box27086_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_1_gram3_right.bind (run row27086Orientation.signs 21 0x321021b6b2a4b15232414231b240213032103294423193212190321090b690424231b260216061406120))).map Grid.toRows)
private def box27086_1_gram5_run0 : Option (Grid 12) := box27086_1_gram5_run0Rows.map Grid.ofRows
private theorem box27086_1_gram5_run0_eq : (box27086_1_gram3_right.bind (run row27086Orientation.signs 21 0x321021b6b2a4b15232414231b240213032103294423193212190321090b690424231b260216061406120)) = box27086_1_gram5_run0 := by decide +kernel

private theorem box27086_1_gram5_run : box27086_1_gram3_right.bind (run row27086Orientation.signs 21 0x321021b6b2a4b15232414231b240213032103294423193212190321090b690424231b260216061406120) = box27086_1_gram5_run0 :=
  box27086_1_gram5_run0_eq

def box27086_1_gram5 : Tree 12 := .close 21 0x321021b6b2a4b15232414231b240213032103294423193212190321090b690424231b260216061406120
private theorem box27086_1_gram5_checked : box27086_1_gram5.checkToFrom row27086Orientation.signs (fun _ => false) box27086_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box27086_1_gram5_run (by decide +kernel)

def box27086_1_gram3 : Tree 12 := .split 1 0x42a6 0 6 (157859482042963) box27086_1_gram4 box27086_1_gram5
private theorem box27086_1_gram3_checked : box27086_1_gram3.checkToFrom row27086Orientation.signs (fun _ => false) box27086_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box27086_1_gram3_run box27086_1_gram3_left_eq box27086_1_gram3_right_eq box27086_1_gram4_checked box27086_1_gram5_checked

private def box27086_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_1_gram2_right.bind (run row27086Orientation.signs 32 0x64ba90b6ba9660b4b0a490a4a964a253a062a940321064ba90b6ba9660b4b0a4a964a5b3a2532150a940b34064ba90b6ba9660b4b0a4a964a5b35092a062b3a0a940b34064ba90b692a6ba9660b4b0a490a4a253a062a94090b6a0b460b4b0a490a4a964a5b3a253a062b340321064baa2532150a5b35021b3a0))).map Grid.toRows)
private def box27086_1_gram6_run0 : Option (Grid 12) := box27086_1_gram6_run0Rows.map Grid.ofRows
private theorem box27086_1_gram6_run0_eq : (box27086_1_gram2_right.bind (run row27086Orientation.signs 32 0x64ba90b6ba9660b4b0a490a4a964a253a062a940321064ba90b6ba9660b4b0a4a964a5b3a2532150a940b34064ba90b6ba9660b4b0a4a964a5b35092a062b3a0a940b34064ba90b692a6ba9660b4b0a490a4a253a062a94090b6a0b460b4b0a490a4a964a5b3a253a062b340321064baa2532150a5b35021b3a0)) = box27086_1_gram6_run0 := by decide +kernel

private def box27086_1_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_1_gram6_run0.bind (run row27086Orientation.signs 29 0x64ba90b6ba9660b4b0a490a4a964a253a062a940321064ba90b6ba9660b4b0a4a964a5b3a2532150a940b34064ba90b6ba9660b4b0a4a964a5b3))).map Grid.toRows)
private def box27086_1_gram6_run32 : Option (Grid 12) := box27086_1_gram6_run32Rows.map Grid.ofRows
private theorem box27086_1_gram6_run32_eq : (box27086_1_gram6_run0.bind (run row27086Orientation.signs 29 0x64ba90b6ba9660b4b0a490a4a964a253a062a940321064ba90b6ba9660b4b0a4a964a5b3a2532150a940b34064ba90b6ba9660b4b0a4a964a5b3)) = box27086_1_gram6_run32 := by decide +kernel

private theorem box27086_1_gram6_run : box27086_1_gram2_right.bind (run row27086Orientation.signs 61 0x64ba90b6ba9660b4b0a490a4a964a253a062a940321064ba90b6ba9660b4b0a4a964a5b3a2532150a940b34064ba90b6ba9660b4b0a4a964a5b35092a062b3a0a940b34064ba90b692a6ba9660b4b0a490a4a253a062a94090b6a0b460b4b0a490a4a964a5b3a253a062b340321064baa2532150a5b35021b3a0) = box27086_1_gram6_run32 :=
  run_from_eq row27086Orientation.signs 32 29 0x64ba90b6ba9660b4b0a490a4a964a253a062a940321064ba90b6ba9660b4b0a4a964a5b3a2532150a940b34064ba90b6ba9660b4b0a4a964a5b35092a062b3a0a940b34064ba90b692a6ba9660b4b0a490a4a253a062a94090b6a0b460b4b0a490a4a964a5b3a253a062b340321064baa2532150a5b35021b3a0 box27086_1_gram6_run0_eq (box27086_1_gram6_run32_eq)

private def box27086_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_1_gram6_run32 0 0 4 6 (-91419445912498) false).map Grid.toRows)
private def box27086_1_gram6_left : Option (Grid 12) := box27086_1_gram6_leftRows.map Grid.ofRows
private theorem box27086_1_gram6_left_eq : splitChild? row27086Orientation.signs box27086_1_gram6_run32 0 0 4 6 (-91419445912498) false = box27086_1_gram6_left := by decide +kernel

private def box27086_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_1_gram6_run32 0 0 4 6 (-91419445912498) true).map Grid.toRows)
private def box27086_1_gram6_right : Option (Grid 12) := box27086_1_gram6_rightRows.map Grid.ofRows
private theorem box27086_1_gram6_right_eq : splitChild? row27086Orientation.signs box27086_1_gram6_run32 0 0 4 6 (-91419445912498) true = box27086_1_gram6_right := by decide +kernel

private def box27086_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_1_gram6_left.bind (run row27086Orientation.signs 9 0x31423241423121903240214090b642a660a4))).map Grid.toRows)
private def box27086_1_gram7_run0 : Option (Grid 12) := box27086_1_gram7_run0Rows.map Grid.ofRows
private theorem box27086_1_gram7_run0_eq : (box27086_1_gram6_left.bind (run row27086Orientation.signs 9 0x31423241423121903240214090b642a660a4)) = box27086_1_gram7_run0 := by decide +kernel

private theorem box27086_1_gram7_run : box27086_1_gram6_left.bind (run row27086Orientation.signs 9 0x31423241423121903240214090b642a660a4) = box27086_1_gram7_run0 :=
  box27086_1_gram7_run0_eq

def box27086_1_gram7 : Tree 12 := .close 9 0x31423241423121903240214090b642a660a4
private theorem box27086_1_gram7_checked : box27086_1_gram7.checkToFrom row27086Orientation.signs (fun _ => false) box27086_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box27086_1_gram7_run (by decide +kernel)

private def box27086_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_1_gram6_right.bind (run row27086Orientation.signs 8 0xa09660b490a4a094a964b064a062a940))).map Grid.toRows)
private def box27086_1_gram8_run0 : Option (Grid 12) := box27086_1_gram8_run0Rows.map Grid.ofRows
private theorem box27086_1_gram8_run0_eq : (box27086_1_gram6_right.bind (run row27086Orientation.signs 8 0xa09660b490a4a094a964b064a062a940)) = box27086_1_gram8_run0 := by decide +kernel

private theorem box27086_1_gram8_run : box27086_1_gram6_right.bind (run row27086Orientation.signs 8 0xa09660b490a4a094a964b064a062a940) = box27086_1_gram8_run0 :=
  box27086_1_gram8_run0_eq

def box27086_1_gram8 : Tree 12 := .close 8 0xa09660b490a4a094a964b064a062a940
private theorem box27086_1_gram8_checked : box27086_1_gram8.checkToFrom row27086Orientation.signs (fun _ => false) box27086_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box27086_1_gram8_run (by decide +kernel)

def box27086_1_gram6 : Tree 12 := .split 61 0x64ba90b6ba9660b4b0a490a4a964a253a062a940321064ba90b6ba9660b4b0a4a964a5b3a2532150a940b34064ba90b6ba9660b4b0a4a964a5b35092a062b3a0a940b34064ba90b692a6ba9660b4b0a490a4a253a062a94090b6a0b460b4b0a490a4a964a5b3a253a062b340321064baa2532150a5b35021b3a0 4 6 (-91419445912498) box27086_1_gram7 box27086_1_gram8
private theorem box27086_1_gram6_checked : box27086_1_gram6.checkToFrom row27086Orientation.signs (fun _ => false) box27086_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box27086_1_gram6_run box27086_1_gram6_left_eq box27086_1_gram6_right_eq box27086_1_gram7_checked box27086_1_gram8_checked

def box27086_1_gram2 : Tree 12 := .split 6 0xb310b1a4a130b0a4b062a062 4 6 (-124929373640301) box27086_1_gram3 box27086_1_gram6
private theorem box27086_1_gram2_checked : box27086_1_gram2.checkToFrom row27086Orientation.signs (fun _ => false) box27086_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27086_1_gram2_run box27086_1_gram2_left_eq box27086_1_gram2_right_eq box27086_1_gram3_checked box27086_1_gram6_checked

def box27086_1_gram0 : Tree 12 := .split 7 0xa2533210a0b4a043609290412150 0 6 (111192209133547) box27086_1_gram1 box27086_1_gram2
private theorem box27086_1_gram0_checked : box27086_1_gram0.checkToFrom row27086Orientation.signs (fun _ => false) box27086_1_start = true :=
  Tree.checkToFrom_split_eq box27086_1_gram0_run box27086_1_gram0_left_eq box27086_1_gram0_right_eq box27086_1_gram1_checked box27086_1_gram2_checked

def box27086_1 : CoherenceTree 12 := .box box27086_1_gram0

theorem box27086_1_checked : box27086_1.withAngles row27086Pattern row27086Orientation.signs row27086Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27086Pattern) (s := row27086Orientation.signs) (cuts := row27086Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27086_1_gram0)
    box27086_1_start_eq box27086_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
