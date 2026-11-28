module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29689Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29689Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29689 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29689_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29689Pattern row29689Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box29689_4_start : Option (Grid 12) := box29689_4_startRows.map Grid.ofRows
private theorem box29689_4_start_eq : (some (angleStart row29689Pattern row29689Cuts (206004498580110, 206373934487043))) = box29689_4_start := by decide +kernel

private def box29689_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_4_start.bind (run row29689Orientation.signs 11 0x3210216061a4a470706260a2b2a760a781948591b491))).map Grid.toRows)
private def box29689_4_gram0_run0 : Option (Grid 12) := box29689_4_gram0_run0Rows.map Grid.ofRows
private theorem box29689_4_gram0_run0_eq : (box29689_4_start.bind (run row29689Orientation.signs 11 0x3210216061a4a470706260a2b2a760a781948591b491)) = box29689_4_gram0_run0 := by decide +kernel

private theorem box29689_4_gram0_run : box29689_4_start.bind (run row29689Orientation.signs 11 0x3210216061a4a470706260a2b2a760a781948591b491) = box29689_4_gram0_run0 :=
  box29689_4_gram0_run0_eq

private def box29689_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_4_gram0_run0 0 0 2 3 (83445408295540) false).map Grid.toRows)
private def box29689_4_gram0_left : Option (Grid 12) := box29689_4_gram0_leftRows.map Grid.ofRows
private theorem box29689_4_gram0_left_eq : splitChild? row29689Orientation.signs box29689_4_gram0_run0 0 0 2 3 (83445408295540) false = box29689_4_gram0_left := by decide +kernel

private def box29689_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_4_gram0_run0 0 0 2 3 (83445408295540) true).map Grid.toRows)
private def box29689_4_gram0_right : Option (Grid 12) := box29689_4_gram0_rightRows.map Grid.ofRows
private theorem box29689_4_gram0_right_eq : splitChild? row29689Orientation.signs box29689_4_gram0_run0 0 0 2 3 (83445408295540) true = box29689_4_gram0_right := by decide +kernel

private def box29689_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_4_gram0_left.bind (run row29689Orientation.signs 2 0xa153a532))).map Grid.toRows)
private def box29689_4_gram1_run0 : Option (Grid 12) := box29689_4_gram1_run0Rows.map Grid.ofRows
private theorem box29689_4_gram1_run0_eq : (box29689_4_gram0_left.bind (run row29689Orientation.signs 2 0xa153a532)) = box29689_4_gram1_run0 := by decide +kernel

private theorem box29689_4_gram1_run : box29689_4_gram0_left.bind (run row29689Orientation.signs 2 0xa153a532) = box29689_4_gram1_run0 :=
  box29689_4_gram1_run0_eq

private def box29689_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_4_gram1_run0 0 0 2 3 (51754758190759) false).map Grid.toRows)
private def box29689_4_gram1_left : Option (Grid 12) := box29689_4_gram1_leftRows.map Grid.ofRows
private theorem box29689_4_gram1_left_eq : splitChild? row29689Orientation.signs box29689_4_gram1_run0 0 0 2 3 (51754758190759) false = box29689_4_gram1_left := by decide +kernel

private def box29689_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_4_gram1_run0 0 0 2 3 (51754758190759) true).map Grid.toRows)
private def box29689_4_gram1_right : Option (Grid 12) := box29689_4_gram1_rightRows.map Grid.ofRows
private theorem box29689_4_gram1_right_eq : splitChild? row29689Orientation.signs box29689_4_gram1_run0 0 0 2 3 (51754758190759) true = box29689_4_gram1_right := by decide +kernel

private def box29689_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_4_gram1_left.bind (run row29689Orientation.signs 32 0x954195b7549775a69486975497539653a5b28632a53254919541532197409640b29895b775a654a652a683969486b85496538632a532853240a154915321b4a0b2a0b470a47054709740964095b750b7b09775a652a683969486b075836497a350939653a53240a1a93150319621532121a0a47095b7b09775a697a392a35263965361a2a532a13290a140a1a931532121a08563526373a263a27362a13292302130))).map Grid.toRows)
private def box29689_4_gram2_run0 : Option (Grid 12) := box29689_4_gram2_run0Rows.map Grid.ofRows
private theorem box29689_4_gram2_run0_eq : (box29689_4_gram1_left.bind (run row29689Orientation.signs 32 0x954195b7549775a69486975497539653a5b28632a53254919541532197409640b29895b775a654a652a683969486b85496538632a532853240a154915321b4a0b2a0b470a47054709740964095b750b7b09775a652a683969486b075836497a350939653a53240a1a93150319621532121a0a47095b7b09775a697a392a35263965361a2a532a13290a140a1a931532121a08563526373a263a27362a13292302130)) = box29689_4_gram2_run0 := by decide +kernel

private def box29689_4_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_4_gram2_run0.bind (run row29689Orientation.signs 32 0x954195b7549775a69486975497539653a5b28632a53254919541532197409640b29895b775a654a652a683969486b85496538632a532853240a154915321b4a0b2a0b470a47054709740964095b750b7b09775a652a683969486b075836497a35093))).map Grid.toRows)
private def box29689_4_gram2_run32 : Option (Grid 12) := box29689_4_gram2_run32Rows.map Grid.ofRows
private theorem box29689_4_gram2_run32_eq : (box29689_4_gram2_run0.bind (run row29689Orientation.signs 32 0x954195b7549775a69486975497539653a5b28632a53254919541532197409640b29895b775a654a652a683969486b85496538632a532853240a154915321b4a0b2a0b470a47054709740964095b750b7b09775a652a683969486b075836497a35093)) = box29689_4_gram2_run32 := by decide +kernel

private def box29689_4_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_4_gram2_run32.bind (run row29689Orientation.signs 17 0x954195b7549775a69486975497539653a5b28632a53254919541532197409640b298))).map Grid.toRows)
private def box29689_4_gram2_run64 : Option (Grid 12) := box29689_4_gram2_run64Rows.map Grid.ofRows
private theorem box29689_4_gram2_run64_eq : (box29689_4_gram2_run32.bind (run row29689Orientation.signs 17 0x954195b7549775a69486975497539653a5b28632a53254919541532197409640b298)) = box29689_4_gram2_run64 := by decide +kernel

private theorem box29689_4_gram2_run : box29689_4_gram1_left.bind (run row29689Orientation.signs 81 0x954195b7549775a69486975497539653a5b28632a53254919541532197409640b29895b775a654a652a683969486b85496538632a532853240a154915321b4a0b2a0b470a47054709740964095b750b7b09775a652a683969486b075836497a350939653a53240a1a93150319621532121a0a47095b7b09775a697a392a35263965361a2a532a13290a140a1a931532121a08563526373a263a27362a13292302130) = box29689_4_gram2_run64 :=
  run_from_eq row29689Orientation.signs 32 49 0x954195b7549775a69486975497539653a5b28632a53254919541532197409640b29895b775a654a652a683969486b85496538632a532853240a154915321b4a0b2a0b470a47054709740964095b750b7b09775a652a683969486b075836497a350939653a53240a1a93150319621532121a0a47095b7b09775a697a392a35263965361a2a532a13290a140a1a931532121a08563526373a263a27362a13292302130 box29689_4_gram2_run0_eq (run_from_eq row29689Orientation.signs 32 17 0x954195b7549775a69486975497539653a5b28632a53254919541532197409640b29895b775a654a652a683969486b85496538632a532853240a154915321b4a0b2a0b470a47054709740964095b750b7b09775a652a683969486b075836497a35093 box29689_4_gram2_run32_eq (box29689_4_gram2_run64_eq))

def box29689_4_gram2 : Tree 12 := .close 81 0x954195b7549775a69486975497539653a5b28632a53254919541532197409640b29895b775a654a652a683969486b85496538632a532853240a154915321b4a0b2a0b470a47054709740964095b750b7b09775a652a683969486b075836497a350939653a53240a1a93150319621532121a0a47095b7b09775a697a392a35263965361a2a532a13290a140a1a931532121a08563526373a263a27362a13292302130
private theorem box29689_4_gram2_checked : box29689_4_gram2.checkToFrom row29689Orientation.signs (fun _ => false) box29689_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box29689_4_gram2_run (by decide +kernel)

private def box29689_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_4_gram1_right.bind (run row29689Orientation.signs 3 0x40a1a1322130))).map Grid.toRows)
private def box29689_4_gram3_run0 : Option (Grid 12) := box29689_4_gram3_run0Rows.map Grid.ofRows
private theorem box29689_4_gram3_run0_eq : (box29689_4_gram1_right.bind (run row29689Orientation.signs 3 0x40a1a1322130)) = box29689_4_gram3_run0 := by decide +kernel

private theorem box29689_4_gram3_run : box29689_4_gram1_right.bind (run row29689Orientation.signs 3 0x40a1a1322130) = box29689_4_gram3_run0 :=
  box29689_4_gram3_run0_eq

private def box29689_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_4_gram3_run0 0 0 2 3 (67600083243149) false).map Grid.toRows)
private def box29689_4_gram3_left : Option (Grid 12) := box29689_4_gram3_leftRows.map Grid.ofRows
private theorem box29689_4_gram3_left_eq : splitChild? row29689Orientation.signs box29689_4_gram3_run0 0 0 2 3 (67600083243149) false = box29689_4_gram3_left := by decide +kernel

private def box29689_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_4_gram3_run0 0 0 2 3 (67600083243149) true).map Grid.toRows)
private def box29689_4_gram3_right : Option (Grid 12) := box29689_4_gram3_rightRows.map Grid.ofRows
private theorem box29689_4_gram3_right_eq : splitChild? row29689Orientation.signs box29689_4_gram3_run0 0 0 2 3 (67600083243149) true = box29689_4_gram3_right := by decide +kernel

private def box29689_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_4_gram3_left.bind (run row29689Orientation.signs 18 0x4298925394a142a15321a47095b797a3526373a263a27362a932a132a03292a1a9212130))).map Grid.toRows)
private def box29689_4_gram4_run0 : Option (Grid 12) := box29689_4_gram4_run0Rows.map Grid.ofRows
private theorem box29689_4_gram4_run0_eq : (box29689_4_gram3_left.bind (run row29689Orientation.signs 18 0x4298925394a142a15321a47095b797a3526373a263a27362a932a132a03292a1a9212130)) = box29689_4_gram4_run0 := by decide +kernel

private theorem box29689_4_gram4_run : box29689_4_gram3_left.bind (run row29689Orientation.signs 18 0x4298925394a142a15321a47095b797a3526373a263a27362a932a132a03292a1a9212130) = box29689_4_gram4_run0 :=
  box29689_4_gram4_run0_eq

def box29689_4_gram4 : Tree 12 := .close 18 0x4298925394a142a15321a47095b797a3526373a263a27362a932a132a03292a1a9212130
private theorem box29689_4_gram4_checked : box29689_4_gram4.checkToFrom row29689Orientation.signs (fun _ => false) box29689_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box29689_4_gram4_run (by decide +kernel)

private def box29689_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_4_gram3_right.bind (run row29689Orientation.signs 11 0x9182913292a19281816461a2a932a13292a1a9212130))).map Grid.toRows)
private def box29689_4_gram5_run0 : Option (Grid 12) := box29689_4_gram5_run0Rows.map Grid.ofRows
private theorem box29689_4_gram5_run0_eq : (box29689_4_gram3_right.bind (run row29689Orientation.signs 11 0x9182913292a19281816461a2a932a13292a1a9212130)) = box29689_4_gram5_run0 := by decide +kernel

private theorem box29689_4_gram5_run : box29689_4_gram3_right.bind (run row29689Orientation.signs 11 0x9182913292a19281816461a2a932a13292a1a9212130) = box29689_4_gram5_run0 :=
  box29689_4_gram5_run0_eq

def box29689_4_gram5 : Tree 12 := .close 11 0x9182913292a19281816461a2a932a13292a1a9212130
private theorem box29689_4_gram5_checked : box29689_4_gram5.checkToFrom row29689Orientation.signs (fun _ => false) box29689_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box29689_4_gram5_run (by decide +kernel)

def box29689_4_gram3 : Tree 12 := .split 3 0x40a1a1322130 2 3 (67600083243149) box29689_4_gram4 box29689_4_gram5
private theorem box29689_4_gram3_checked : box29689_4_gram3.checkToFrom row29689Orientation.signs (fun _ => false) box29689_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box29689_4_gram3_run box29689_4_gram3_left_eq box29689_4_gram3_right_eq box29689_4_gram4_checked box29689_4_gram5_checked

def box29689_4_gram1 : Tree 12 := .split 2 0xa153a532 2 3 (51754758190759) box29689_4_gram2 box29689_4_gram3
private theorem box29689_4_gram1_checked : box29689_4_gram1.checkToFrom row29689Orientation.signs (fun _ => false) box29689_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box29689_4_gram1_run box29689_4_gram1_left_eq box29689_4_gram1_right_eq box29689_4_gram2_checked box29689_4_gram3_checked

private def box29689_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_4_gram0_right.bind (run row29689Orientation.signs 32 0xb39292a1b2919281b2a02130321092bab375b0758164b293756373a263a2b1a261a27352a132a032928152315031a9215321502121303210b3758164526373a261a2a162a1322130))).map Grid.toRows)
private def box29689_4_gram6_run0 : Option (Grid 12) := box29689_4_gram6_run0Rows.map Grid.ofRows
private theorem box29689_4_gram6_run0_eq : (box29689_4_gram0_right.bind (run row29689Orientation.signs 32 0xb39292a1b2919281b2a02130321092bab375b0758164b293756373a263a2b1a261a27352a132a032928152315031a9215321502121303210b3758164526373a261a2a162a1322130)) = box29689_4_gram6_run0 := by decide +kernel

private def box29689_4_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_4_gram6_run0.bind (run row29689Orientation.signs 4 0xb39292a1b2919281))).map Grid.toRows)
private def box29689_4_gram6_run32 : Option (Grid 12) := box29689_4_gram6_run32Rows.map Grid.ofRows
private theorem box29689_4_gram6_run32_eq : (box29689_4_gram6_run0.bind (run row29689Orientation.signs 4 0xb39292a1b2919281)) = box29689_4_gram6_run32 := by decide +kernel

private theorem box29689_4_gram6_run : box29689_4_gram0_right.bind (run row29689Orientation.signs 36 0xb39292a1b2919281b2a02130321092bab375b0758164b293756373a263a2b1a261a27352a132a032928152315031a9215321502121303210b3758164526373a261a2a162a1322130) = box29689_4_gram6_run32 :=
  run_from_eq row29689Orientation.signs 32 4 0xb39292a1b2919281b2a02130321092bab375b0758164b293756373a263a2b1a261a27352a132a032928152315031a9215321502121303210b3758164526373a261a2a162a1322130 box29689_4_gram6_run0_eq (box29689_4_gram6_run32_eq)

def box29689_4_gram6 : Tree 12 := .close 36 0xb39292a1b2919281b2a02130321092bab375b0758164b293756373a263a2b1a261a27352a132a032928152315031a9215321502121303210b3758164526373a261a2a162a1322130
private theorem box29689_4_gram6_checked : box29689_4_gram6.checkToFrom row29689Orientation.signs (fun _ => false) box29689_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box29689_4_gram6_run (by decide +kernel)

def box29689_4_gram0 : Tree 12 := .split 11 0x3210216061a4a470706260a2b2a760a781948591b491 2 3 (83445408295540) box29689_4_gram1 box29689_4_gram6
private theorem box29689_4_gram0_checked : box29689_4_gram0.checkToFrom row29689Orientation.signs (fun _ => false) box29689_4_start = true :=
  Tree.checkToFrom_split_eq box29689_4_gram0_run box29689_4_gram0_left_eq box29689_4_gram0_right_eq box29689_4_gram1_checked box29689_4_gram6_checked

def box29689_4 : CoherenceTree 12 := .box box29689_4_gram0

theorem box29689_4_checked : box29689_4.withAngles row29689Pattern row29689Orientation.signs row29689Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29689Pattern) (s := row29689Orientation.signs) (cuts := row29689Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box29689_4_gram0)
    box29689_4_start_eq box29689_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
