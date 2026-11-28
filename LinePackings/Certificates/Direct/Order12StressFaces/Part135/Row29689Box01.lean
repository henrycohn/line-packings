module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29689Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29689Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29689 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29689_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29689Pattern row29689Cuts (204526754952379, 205265626766245)))).map Grid.toRows)
private def box29689_1_start : Option (Grid 12) := box29689_1_startRows.map Grid.ofRows
private theorem box29689_1_start_eq : (some (angleStart row29689Pattern row29689Cuts (204526754952379, 205265626766245))) = box29689_1_start := by decide +kernel

private def box29689_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_1_start.bind (run row29689Orientation.signs 15 0x3210216061a47062a47060a27062b2a760a78194965370a260a2b4919281))).map Grid.toRows)
private def box29689_1_gram0_run0 : Option (Grid 12) := box29689_1_gram0_run0Rows.map Grid.ofRows
private theorem box29689_1_gram0_run0_eq : (box29689_1_start.bind (run row29689Orientation.signs 15 0x3210216061a47062a47060a27062b2a760a78194965370a260a2b4919281)) = box29689_1_gram0_run0 := by decide +kernel

private theorem box29689_1_gram0_run : box29689_1_start.bind (run row29689Orientation.signs 15 0x3210216061a47062a47060a27062b2a760a78194965370a260a2b4919281) = box29689_1_gram0_run0 :=
  box29689_1_gram0_run0_eq

private def box29689_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_1_gram0_run0 0 0 2 3 (82237909009004) false).map Grid.toRows)
private def box29689_1_gram0_left : Option (Grid 12) := box29689_1_gram0_leftRows.map Grid.ofRows
private theorem box29689_1_gram0_left_eq : splitChild? row29689Orientation.signs box29689_1_gram0_run0 0 0 2 3 (82237909009004) false = box29689_1_gram0_left := by decide +kernel

private def box29689_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_1_gram0_run0 0 0 2 3 (82237909009004) true).map Grid.toRows)
private def box29689_1_gram0_right : Option (Grid 12) := box29689_1_gram0_rightRows.map Grid.ofRows
private theorem box29689_1_gram0_right_eq : splitChild? row29689Orientation.signs box29689_1_gram0_run0 0 0 2 3 (82237909009004) true = box29689_1_gram0_right := by decide +kernel

private def box29689_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_1_gram0_left.bind (run row29689Orientation.signs 1 0x5263))).map Grid.toRows)
private def box29689_1_gram1_run0 : Option (Grid 12) := box29689_1_gram1_run0Rows.map Grid.ofRows
private theorem box29689_1_gram1_run0_eq : (box29689_1_gram0_left.bind (run row29689Orientation.signs 1 0x5263)) = box29689_1_gram1_run0 := by decide +kernel

private theorem box29689_1_gram1_run : box29689_1_gram0_left.bind (run row29689Orientation.signs 1 0x5263) = box29689_1_gram1_run0 :=
  box29689_1_gram1_run0_eq

private def box29689_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_1_gram1_run0 0 0 2 3 (48995719466445) false).map Grid.toRows)
private def box29689_1_gram1_left : Option (Grid 12) := box29689_1_gram1_leftRows.map Grid.ofRows
private theorem box29689_1_gram1_left_eq : splitChild? row29689Orientation.signs box29689_1_gram1_run0 0 0 2 3 (48995719466445) false = box29689_1_gram1_left := by decide +kernel

private def box29689_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_1_gram1_run0 0 0 2 3 (48995719466445) true).map Grid.toRows)
private def box29689_1_gram1_right : Option (Grid 12) := box29689_1_gram1_rightRows.map Grid.ofRows
private theorem box29689_1_gram1_right_eq : splitChild? row29689Orientation.signs box29689_1_gram1_run0 0 0 2 3 (48995719466445) true = box29689_1_gram1_right := by decide +kernel

private def box29689_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_1_gram1_left.bind (run row29689Orientation.signs 32 0x9584957497a3853285915491945195b775a654a652a683969486a9b597a3a5329651a9319521532121a0a470964095b7948697a392a35263965361a27062a13240a19651a9218321532121a0a47095b797a35263a953975373a263a261a260a27362a5329532a132a03292302130))).map Grid.toRows)
private def box29689_1_gram2_run0 : Option (Grid 12) := box29689_1_gram2_run0Rows.map Grid.ofRows
private theorem box29689_1_gram2_run0_eq : (box29689_1_gram1_left.bind (run row29689Orientation.signs 32 0x9584957497a3853285915491945195b775a654a652a683969486a9b597a3a5329651a9319521532121a0a470964095b7948697a392a35263965361a27062a13240a19651a9218321532121a0a47095b797a35263a953975373a263a261a260a27362a5329532a132a03292302130)) = box29689_1_gram2_run0 := by decide +kernel

private def box29689_1_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_1_gram2_run0.bind (run row29689Orientation.signs 23 0x9584957497a3853285915491945195b775a654a652a683969486a9b597a3a5329651a9319521532121a0a4709640))).map Grid.toRows)
private def box29689_1_gram2_run32 : Option (Grid 12) := box29689_1_gram2_run32Rows.map Grid.ofRows
private theorem box29689_1_gram2_run32_eq : (box29689_1_gram2_run0.bind (run row29689Orientation.signs 23 0x9584957497a3853285915491945195b775a654a652a683969486a9b597a3a5329651a9319521532121a0a4709640)) = box29689_1_gram2_run32 := by decide +kernel

private theorem box29689_1_gram2_run : box29689_1_gram1_left.bind (run row29689Orientation.signs 55 0x9584957497a3853285915491945195b775a654a652a683969486a9b597a3a5329651a9319521532121a0a470964095b7948697a392a35263965361a27062a13240a19651a9218321532121a0a47095b797a35263a953975373a263a261a260a27362a5329532a132a03292302130) = box29689_1_gram2_run32 :=
  run_from_eq row29689Orientation.signs 32 23 0x9584957497a3853285915491945195b775a654a652a683969486a9b597a3a5329651a9319521532121a0a470964095b7948697a392a35263965361a27062a13240a19651a9218321532121a0a47095b797a35263a953975373a263a261a260a27362a5329532a132a03292302130 box29689_1_gram2_run0_eq (box29689_1_gram2_run32_eq)

def box29689_1_gram2 : Tree 12 := .close 55 0x9584957497a3853285915491945195b775a654a652a683969486a9b597a3a5329651a9319521532121a0a470964095b7948697a392a35263965361a27062a13240a19651a9218321532121a0a47095b797a35263a953975373a263a261a260a27362a5329532a132a03292302130
private theorem box29689_1_gram2_checked : box29689_1_gram2.checkToFrom row29689Orientation.signs (fun _ => false) box29689_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box29689_1_gram2_run (by decide +kernel)

private def box29689_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_1_gram1_right.bind (run row29689Orientation.signs 32 0x6420429894b5b485958492849253853242a18591549194515321b470429895b7b09775a654a652a683969486b075b09396539741a5215321a47095b775a652a69486b375965340a19651a5215321a470974095b775a652a6948697a3948240a19651a921a521a47095b752a697a392a142a190a140a19681a9219621a521952183215021a4708164526373a263a271a261a27362a132a0322130))).map Grid.toRows)
private def box29689_1_gram3_run0 : Option (Grid 12) := box29689_1_gram3_run0Rows.map Grid.ofRows
private theorem box29689_1_gram3_run0_eq : (box29689_1_gram1_right.bind (run row29689Orientation.signs 32 0x6420429894b5b485958492849253853242a18591549194515321b470429895b7b09775a654a652a683969486b075b09396539741a5215321a47095b775a652a69486b375965340a19651a5215321a470974095b775a652a6948697a3948240a19651a921a521a47095b752a697a392a142a190a140a19681a9219621a521952183215021a4708164526373a263a271a261a27362a132a0322130)) = box29689_1_gram3_run0 := by decide +kernel

private def box29689_1_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_1_gram3_run0.bind (run row29689Orientation.signs 32 0x6420429894b5b485958492849253853242a18591549194515321b470429895b7b09775a654a652a683969486b075b09396539741a5215321a47095b775a652a69486b375965340a19651a5215321a470974095b775a652a69486))).map Grid.toRows)
private def box29689_1_gram3_run32 : Option (Grid 12) := box29689_1_gram3_run32Rows.map Grid.ofRows
private theorem box29689_1_gram3_run32_eq : (box29689_1_gram3_run0.bind (run row29689Orientation.signs 32 0x6420429894b5b485958492849253853242a18591549194515321b470429895b7b09775a654a652a683969486b075b09396539741a5215321a47095b775a652a69486b375965340a19651a5215321a470974095b775a652a69486)) = box29689_1_gram3_run32 := by decide +kernel

private def box29689_1_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_1_gram3_run32.bind (run row29689Orientation.signs 13 0x6420429894b5b485958492849253853242a18591549194515321))).map Grid.toRows)
private def box29689_1_gram3_run64 : Option (Grid 12) := box29689_1_gram3_run64Rows.map Grid.ofRows
private theorem box29689_1_gram3_run64_eq : (box29689_1_gram3_run32.bind (run row29689Orientation.signs 13 0x6420429894b5b485958492849253853242a18591549194515321)) = box29689_1_gram3_run64 := by decide +kernel

private theorem box29689_1_gram3_run : box29689_1_gram1_right.bind (run row29689Orientation.signs 77 0x6420429894b5b485958492849253853242a18591549194515321b470429895b7b09775a654a652a683969486b075b09396539741a5215321a47095b775a652a69486b375965340a19651a5215321a470974095b775a652a6948697a3948240a19651a921a521a47095b752a697a392a142a190a140a19681a9219621a521952183215021a4708164526373a263a271a261a27362a132a0322130) = box29689_1_gram3_run64 :=
  run_from_eq row29689Orientation.signs 32 45 0x6420429894b5b485958492849253853242a18591549194515321b470429895b7b09775a654a652a683969486b075b09396539741a5215321a47095b775a652a69486b375965340a19651a5215321a470974095b775a652a6948697a3948240a19651a921a521a47095b752a697a392a142a190a140a19681a9219621a521952183215021a4708164526373a263a271a261a27362a132a0322130 box29689_1_gram3_run0_eq (run_from_eq row29689Orientation.signs 32 13 0x6420429894b5b485958492849253853242a18591549194515321b470429895b7b09775a654a652a683969486b075b09396539741a5215321a47095b775a652a69486b375965340a19651a5215321a470974095b775a652a69486 box29689_1_gram3_run32_eq (box29689_1_gram3_run64_eq))

def box29689_1_gram3 : Tree 12 := .close 77 0x6420429894b5b485958492849253853242a18591549194515321b470429895b7b09775a654a652a683969486b075b09396539741a5215321a47095b775a652a69486b375965340a19651a5215321a470974095b775a652a6948697a3948240a19651a921a521a47095b752a697a392a142a190a140a19681a9219621a521952183215021a4708164526373a263a271a261a27362a132a0322130
private theorem box29689_1_gram3_checked : box29689_1_gram3.checkToFrom row29689Orientation.signs (fun _ => false) box29689_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box29689_1_gram3_run (by decide +kernel)

def box29689_1_gram1 : Tree 12 := .split 1 0x5263 2 3 (48995719466445) box29689_1_gram2 box29689_1_gram3
private theorem box29689_1_gram1_checked : box29689_1_gram1.checkToFrom row29689Orientation.signs (fun _ => false) box29689_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box29689_1_gram1_run box29689_1_gram1_left_eq box29689_1_gram1_right_eq box29689_1_gram2_checked box29689_1_gram3_checked

private def box29689_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_1_gram0_right.bind (run row29689Orientation.signs 27 0x9182913292812130321092bab2758164b2937563526373a263a261a27362a1329281a92121303210b375816473a261a2a162a1322130))).map Grid.toRows)
private def box29689_1_gram4_run0 : Option (Grid 12) := box29689_1_gram4_run0Rows.map Grid.ofRows
private theorem box29689_1_gram4_run0_eq : (box29689_1_gram0_right.bind (run row29689Orientation.signs 27 0x9182913292812130321092bab2758164b2937563526373a263a261a27362a1329281a92121303210b375816473a261a2a162a1322130)) = box29689_1_gram4_run0 := by decide +kernel

private theorem box29689_1_gram4_run : box29689_1_gram0_right.bind (run row29689Orientation.signs 27 0x9182913292812130321092bab2758164b2937563526373a263a261a27362a1329281a92121303210b375816473a261a2a162a1322130) = box29689_1_gram4_run0 :=
  box29689_1_gram4_run0_eq

def box29689_1_gram4 : Tree 12 := .close 27 0x9182913292812130321092bab2758164b2937563526373a263a261a27362a1329281a92121303210b375816473a261a2a162a1322130
private theorem box29689_1_gram4_checked : box29689_1_gram4.checkToFrom row29689Orientation.signs (fun _ => false) box29689_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box29689_1_gram4_run (by decide +kernel)

def box29689_1_gram0 : Tree 12 := .split 15 0x3210216061a47062a47060a27062b2a760a78194965370a260a2b4919281 2 3 (82237909009004) box29689_1_gram1 box29689_1_gram4
private theorem box29689_1_gram0_checked : box29689_1_gram0.checkToFrom row29689Orientation.signs (fun _ => false) box29689_1_start = true :=
  Tree.checkToFrom_split_eq box29689_1_gram0_run box29689_1_gram0_left_eq box29689_1_gram0_right_eq box29689_1_gram1_checked box29689_1_gram4_checked

def box29689_1 : CoherenceTree 12 := .box box29689_1_gram0

theorem box29689_1_checked : box29689_1.withAngles row29689Pattern row29689Orientation.signs row29689Cuts
    (fun _ _ => false) (204526754952379, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29689Pattern) (s := row29689Orientation.signs) (cuts := row29689Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 205265626766245)) (t := box29689_1_gram0)
    box29689_1_start_eq box29689_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
