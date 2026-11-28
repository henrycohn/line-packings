module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29694Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29694Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29694 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29694_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29694Pattern row29694Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box29694_2_start : Option (Grid 12) := box29694_2_startRows.map Grid.ofRows
private theorem box29694_2_start_eq : (some (angleStart row29694Pattern row29694Cuts (206743370393976, 207112806300908))) = box29694_2_start := by decide +kernel

private def box29694_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_2_start.bind (run row29694Orientation.signs 8 0x2130321050a7948661b573a532a5b195))).map Grid.toRows)
private def box29694_2_gram0_run0 : Option (Grid 12) := box29694_2_gram0_run0Rows.map Grid.ofRows
private theorem box29694_2_gram0_run0_eq : (box29694_2_start.bind (run row29694Orientation.signs 8 0x2130321050a7948661b573a532a5b195)) = box29694_2_gram0_run0 := by decide +kernel

private theorem box29694_2_gram0_run : box29694_2_start.bind (run row29694Orientation.signs 8 0x2130321050a7948661b573a532a5b195) = box29694_2_gram0_run0 :=
  box29694_2_gram0_run0_eq

private def box29694_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_2_gram0_run0 0 0 1 6 (85465286231688) false).map Grid.toRows)
private def box29694_2_gram0_left : Option (Grid 12) := box29694_2_gram0_leftRows.map Grid.ofRows
private theorem box29694_2_gram0_left_eq : splitChild? row29694Orientation.signs box29694_2_gram0_run0 0 0 1 6 (85465286231688) false = box29694_2_gram0_left := by decide +kernel

private def box29694_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_2_gram0_run0 0 0 1 6 (85465286231688) true).map Grid.toRows)
private def box29694_2_gram0_right : Option (Grid 12) := box29694_2_gram0_rightRows.map Grid.ofRows
private theorem box29694_2_gram0_right_eq : splitChild? row29694Orientation.signs box29694_2_gram0_run0 0 0 1 6 (85465286231688) true = box29694_2_gram0_right := by decide +kernel

private def box29694_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_2_gram0_left.bind (run row29694Orientation.signs 1 0x6351))).map Grid.toRows)
private def box29694_2_gram1_run0 : Option (Grid 12) := box29694_2_gram1_run0Rows.map Grid.ofRows
private theorem box29694_2_gram1_run0_eq : (box29694_2_gram0_left.bind (run row29694Orientation.signs 1 0x6351)) = box29694_2_gram1_run0 := by decide +kernel

private theorem box29694_2_gram1_run : box29694_2_gram0_left.bind (run row29694Orientation.signs 1 0x6351) = box29694_2_gram1_run0 :=
  box29694_2_gram1_run0_eq

private def box29694_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_2_gram1_run0 0 0 1 2 (59975123351386) false).map Grid.toRows)
private def box29694_2_gram1_left : Option (Grid 12) := box29694_2_gram1_leftRows.map Grid.ofRows
private theorem box29694_2_gram1_left_eq : splitChild? row29694Orientation.signs box29694_2_gram1_run0 0 0 1 2 (59975123351386) false = box29694_2_gram1_left := by decide +kernel

private def box29694_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_2_gram1_run0 0 0 1 2 (59975123351386) true).map Grid.toRows)
private def box29694_2_gram1_right : Option (Grid 12) := box29694_2_gram1_rightRows.map Grid.ofRows
private theorem box29694_2_gram1_right_eq : splitChild? row29694Orientation.signs box29694_2_gram1_run0 0 0 1 2 (59975123351386) true = box29694_2_gram1_right := by decide +kernel

private def box29694_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_2_gram1_left.bind (run row29694Orientation.signs 3 0x439663213210))).map Grid.toRows)
private def box29694_2_gram2_run0 : Option (Grid 12) := box29694_2_gram2_run0Rows.map Grid.ofRows
private theorem box29694_2_gram2_run0_eq : (box29694_2_gram1_left.bind (run row29694Orientation.signs 3 0x439663213210)) = box29694_2_gram2_run0 := by decide +kernel

private theorem box29694_2_gram2_run : box29694_2_gram1_left.bind (run row29694Orientation.signs 3 0x439663213210) = box29694_2_gram2_run0 :=
  box29694_2_gram2_run0_eq

private def box29694_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_2_gram2_run0 0 0 1 6 (54048696577993) false).map Grid.toRows)
private def box29694_2_gram2_left : Option (Grid 12) := box29694_2_gram2_leftRows.map Grid.ofRows
private theorem box29694_2_gram2_left_eq : splitChild? row29694Orientation.signs box29694_2_gram2_run0 0 0 1 6 (54048696577993) false = box29694_2_gram2_left := by decide +kernel

private def box29694_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_2_gram2_run0 0 0 1 6 (54048696577993) true).map Grid.toRows)
private def box29694_2_gram2_right : Option (Grid 12) := box29694_2_gram2_rightRows.map Grid.ofRows
private theorem box29694_2_gram2_right_eq : splitChild? row29694Orientation.signs box29694_2_gram2_run0 0 0 1 6 (54048696577993) true = box29694_2_gram2_right := by decide +kernel

private def box29694_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_2_gram2_left.bind (run row29694Orientation.signs 6 0x429842766491946192614261))).map Grid.toRows)
private def box29694_2_gram3_run0 : Option (Grid 12) := box29694_2_gram3_run0Rows.map Grid.ofRows
private theorem box29694_2_gram3_run0_eq : (box29694_2_gram2_left.bind (run row29694Orientation.signs 6 0x429842766491946192614261)) = box29694_2_gram3_run0 := by decide +kernel

private theorem box29694_2_gram3_run : box29694_2_gram2_left.bind (run row29694Orientation.signs 6 0x429842766491946192614261) = box29694_2_gram3_run0 :=
  box29694_2_gram3_run0_eq

def box29694_2_gram3 : Tree 12 := .close 6 0x429842766491946192614261
private theorem box29694_2_gram3_checked : box29694_2_gram3.checkToFrom row29694Orientation.signs (fun _ => false) box29694_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box29694_2_gram3_run (by decide +kernel)

private def box29694_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_2_gram2_right.bind (run row29694Orientation.signs 16 0x2198817421a38763a1b2716292b1b26163212130839632a5b165836452616321))).map Grid.toRows)
private def box29694_2_gram4_run0 : Option (Grid 12) := box29694_2_gram4_run0Rows.map Grid.ofRows
private theorem box29694_2_gram4_run0_eq : (box29694_2_gram2_right.bind (run row29694Orientation.signs 16 0x2198817421a38763a1b2716292b1b26163212130839632a5b165836452616321)) = box29694_2_gram4_run0 := by decide +kernel

private theorem box29694_2_gram4_run : box29694_2_gram2_right.bind (run row29694Orientation.signs 16 0x2198817421a38763a1b2716292b1b26163212130839632a5b165836452616321) = box29694_2_gram4_run0 :=
  box29694_2_gram4_run0_eq

def box29694_2_gram4 : Tree 12 := .close 16 0x2198817421a38763a1b2716292b1b26163212130839632a5b165836452616321
private theorem box29694_2_gram4_checked : box29694_2_gram4.checkToFrom row29694Orientation.signs (fun _ => false) box29694_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box29694_2_gram4_run (by decide +kernel)

def box29694_2_gram2 : Tree 12 := .split 3 0x439663213210 1 6 (54048696577993) box29694_2_gram3 box29694_2_gram4
private theorem box29694_2_gram2_checked : box29694_2_gram2.checkToFrom row29694Orientation.signs (fun _ => false) box29694_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box29694_2_gram2_run box29694_2_gram2_left_eq box29694_2_gram2_right_eq box29694_2_gram3_checked box29694_2_gram4_checked

private def box29694_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_2_gram1_right.bind (run row29694Orientation.signs 1 0x3120))).map Grid.toRows)
private def box29694_2_gram5_run0 : Option (Grid 12) := box29694_2_gram5_run0Rows.map Grid.ofRows
private theorem box29694_2_gram5_run0_eq : (box29694_2_gram1_right.bind (run row29694Orientation.signs 1 0x3120)) = box29694_2_gram5_run0 := by decide +kernel

private theorem box29694_2_gram5_run : box29694_2_gram1_right.bind (run row29694Orientation.signs 1 0x3120) = box29694_2_gram5_run0 :=
  box29694_2_gram5_run0_eq

def box29694_2_gram5 : Tree 12 := .close 1 0x3120
private theorem box29694_2_gram5_checked : box29694_2_gram5.checkToFrom row29694Orientation.signs (fun _ => false) box29694_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box29694_2_gram5_run (by decide +kernel)

def box29694_2_gram1 : Tree 12 := .split 1 0x6351 1 2 (59975123351386) box29694_2_gram2 box29694_2_gram5
private theorem box29694_2_gram1_checked : box29694_2_gram1.checkToFrom row29694Orientation.signs (fun _ => false) box29694_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box29694_2_gram1_run box29694_2_gram1_left_eq box29694_2_gram1_right_eq box29694_2_gram2_checked box29694_2_gram5_checked

private def box29694_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_2_gram0_right.bind (run row29694Orientation.signs 32 0x907490739763735297b196b140b1b491b7615261b0619741b7a0b4a0213063103210948661b53275b16597a3b0a296b1b49163715261b061a4707130213061b532a5b165b0657162706252616051))).map Grid.toRows)
private def box29694_2_gram6_run0 : Option (Grid 12) := box29694_2_gram6_run0Rows.map Grid.ofRows
private theorem box29694_2_gram6_run0_eq : (box29694_2_gram0_right.bind (run row29694Orientation.signs 32 0x907490739763735297b196b140b1b491b7615261b0619741b7a0b4a0213063103210948661b53275b16597a3b0a296b1b49163715261b061a4707130213061b532a5b165b0657162706252616051)) = box29694_2_gram6_run0 := by decide +kernel

private def box29694_2_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_2_gram6_run0.bind (run row29694Orientation.signs 7 0x907490739763735297b196b140b1))).map Grid.toRows)
private def box29694_2_gram6_run32 : Option (Grid 12) := box29694_2_gram6_run32Rows.map Grid.ofRows
private theorem box29694_2_gram6_run32_eq : (box29694_2_gram6_run0.bind (run row29694Orientation.signs 7 0x907490739763735297b196b140b1)) = box29694_2_gram6_run32 := by decide +kernel

private theorem box29694_2_gram6_run : box29694_2_gram0_right.bind (run row29694Orientation.signs 39 0x907490739763735297b196b140b1b491b7615261b0619741b7a0b4a0213063103210948661b53275b16597a3b0a296b1b49163715261b061a4707130213061b532a5b165b0657162706252616051) = box29694_2_gram6_run32 :=
  run_from_eq row29694Orientation.signs 32 7 0x907490739763735297b196b140b1b491b7615261b0619741b7a0b4a0213063103210948661b53275b16597a3b0a296b1b49163715261b061a4707130213061b532a5b165b0657162706252616051 box29694_2_gram6_run0_eq (box29694_2_gram6_run32_eq)

def box29694_2_gram6 : Tree 12 := .close 39 0x907490739763735297b196b140b1b491b7615261b0619741b7a0b4a0213063103210948661b53275b16597a3b0a296b1b49163715261b061a4707130213061b532a5b165b0657162706252616051
private theorem box29694_2_gram6_checked : box29694_2_gram6.checkToFrom row29694Orientation.signs (fun _ => false) box29694_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box29694_2_gram6_run (by decide +kernel)

def box29694_2_gram0 : Tree 12 := .split 8 0x2130321050a7948661b573a532a5b195 1 6 (85465286231688) box29694_2_gram1 box29694_2_gram6
private theorem box29694_2_gram0_checked : box29694_2_gram0.checkToFrom row29694Orientation.signs (fun _ => false) box29694_2_start = true :=
  Tree.checkToFrom_split_eq box29694_2_gram0_run box29694_2_gram0_left_eq box29694_2_gram0_right_eq box29694_2_gram1_checked box29694_2_gram6_checked

def box29694_2 : CoherenceTree 12 := .box box29694_2_gram0

theorem box29694_2_checked : box29694_2.withAngles row29694Pattern row29694Orientation.signs row29694Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29694Pattern) (s := row29694Orientation.signs) (cuts := row29694Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box29694_2_gram0)
    box29694_2_start_eq box29694_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
