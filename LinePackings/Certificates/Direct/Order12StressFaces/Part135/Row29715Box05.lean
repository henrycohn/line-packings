module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29715 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29715_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29715Pattern row29715Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box29715_5_start : Option (Grid 12) := box29715_5_startRows.map Grid.ofRows
private theorem box29715_5_start_eq : (some (angleStart row29715Pattern row29715Cuts (206004498580110, 206373934487043))) = box29715_5_start := by decide +kernel

private def box29715_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_5_start.bind (run row29715Orientation.signs 5 0x21303210948673a52130))).map Grid.toRows)
private def box29715_5_gram0_run0 : Option (Grid 12) := box29715_5_gram0_run0Rows.map Grid.ofRows
private theorem box29715_5_gram0_run0_eq : (box29715_5_start.bind (run row29715Orientation.signs 5 0x21303210948673a52130)) = box29715_5_gram0_run0 := by decide +kernel

private theorem box29715_5_gram0_run : box29715_5_start.bind (run row29715Orientation.signs 5 0x21303210948673a52130) = box29715_5_gram0_run0 :=
  box29715_5_gram0_run0_eq

private def box29715_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_5_gram0_run0 0 0 2 4 (-109406886134330) false).map Grid.toRows)
private def box29715_5_gram0_left : Option (Grid 12) := box29715_5_gram0_leftRows.map Grid.ofRows
private theorem box29715_5_gram0_left_eq : splitChild? row29715Orientation.signs box29715_5_gram0_run0 0 0 2 4 (-109406886134330) false = box29715_5_gram0_left := by decide +kernel

private def box29715_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_5_gram0_run0 0 0 2 4 (-109406886134330) true).map Grid.toRows)
private def box29715_5_gram0_right : Option (Grid 12) := box29715_5_gram0_rightRows.map Grid.ofRows
private theorem box29715_5_gram0_right_eq : splitChild? row29715Orientation.signs box29715_5_gram0_run0 0 0 2 4 (-109406886134330) true = box29715_5_gram0_right := by decide +kernel

private def box29715_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_5_gram0_left.bind (run row29715Orientation.signs 1 0x2140))).map Grid.toRows)
private def box29715_5_gram1_run0 : Option (Grid 12) := box29715_5_gram1_run0Rows.map Grid.ofRows
private theorem box29715_5_gram1_run0_eq : (box29715_5_gram0_left.bind (run row29715Orientation.signs 1 0x2140)) = box29715_5_gram1_run0 := by decide +kernel

private theorem box29715_5_gram1_run : box29715_5_gram0_left.bind (run row29715Orientation.signs 1 0x2140) = box29715_5_gram1_run0 :=
  box29715_5_gram1_run0_eq

private def box29715_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_5_gram1_run0 0 0 1 2 (79718596161009) false).map Grid.toRows)
private def box29715_5_gram1_left : Option (Grid 12) := box29715_5_gram1_leftRows.map Grid.ofRows
private theorem box29715_5_gram1_left_eq : splitChild? row29715Orientation.signs box29715_5_gram1_run0 0 0 1 2 (79718596161009) false = box29715_5_gram1_left := by decide +kernel

private def box29715_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_5_gram1_run0 0 0 1 2 (79718596161009) true).map Grid.toRows)
private def box29715_5_gram1_right : Option (Grid 12) := box29715_5_gram1_rightRows.map Grid.ofRows
private theorem box29715_5_gram1_right_eq : splitChild? row29715Orientation.signs box29715_5_gram1_run0 0 0 1 2 (79718596161009) true = box29715_5_gram1_right := by decide +kernel

private theorem box29715_5_gram2_run : box29715_5_gram1_left.bind (run row29715Orientation.signs 0 0x0) = box29715_5_gram1_left :=
  run_from_zero row29715Orientation.signs 0 box29715_5_gram1_left

private def box29715_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_5_gram1_left 0 0 2 4 (-142803444029439) false).map Grid.toRows)
private def box29715_5_gram2_left : Option (Grid 12) := box29715_5_gram2_leftRows.map Grid.ofRows
private theorem box29715_5_gram2_left_eq : splitChild? row29715Orientation.signs box29715_5_gram1_left 0 0 2 4 (-142803444029439) false = box29715_5_gram2_left := by decide +kernel

private def box29715_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_5_gram1_left 0 0 2 4 (-142803444029439) true).map Grid.toRows)
private def box29715_5_gram2_right : Option (Grid 12) := box29715_5_gram2_rightRows.map Grid.ofRows
private theorem box29715_5_gram2_right_eq : splitChild? row29715Orientation.signs box29715_5_gram1_left 0 0 2 4 (-142803444029439) true = box29715_5_gram2_right := by decide +kernel

private def box29715_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_5_gram2_left.bind (run row29715Orientation.signs 1 0x6042))).map Grid.toRows)
private def box29715_5_gram3_run0 : Option (Grid 12) := box29715_5_gram3_run0Rows.map Grid.ofRows
private theorem box29715_5_gram3_run0_eq : (box29715_5_gram2_left.bind (run row29715Orientation.signs 1 0x6042)) = box29715_5_gram3_run0 := by decide +kernel

private theorem box29715_5_gram3_run : box29715_5_gram2_left.bind (run row29715Orientation.signs 1 0x6042) = box29715_5_gram3_run0 :=
  box29715_5_gram3_run0_eq

private def box29715_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_5_gram3_run0 0 0 1 2 (49891352123493) false).map Grid.toRows)
private def box29715_5_gram3_left : Option (Grid 12) := box29715_5_gram3_leftRows.map Grid.ofRows
private theorem box29715_5_gram3_left_eq : splitChild? row29715Orientation.signs box29715_5_gram3_run0 0 0 1 2 (49891352123493) false = box29715_5_gram3_left := by decide +kernel

private def box29715_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_5_gram3_run0 0 0 1 2 (49891352123493) true).map Grid.toRows)
private def box29715_5_gram3_right : Option (Grid 12) := box29715_5_gram3_rightRows.map Grid.ofRows
private theorem box29715_5_gram3_right_eq : splitChild? row29715Orientation.signs box29715_5_gram3_run0 0 0 1 2 (49891352123493) true = box29715_5_gram3_right := by decide +kernel

private def box29715_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_5_gram3_left.bind (run row29715Orientation.signs 13 0x815485218154852181548521b26585728742b291928142515241))).map Grid.toRows)
private def box29715_5_gram4_run0 : Option (Grid 12) := box29715_5_gram4_run0Rows.map Grid.ofRows
private theorem box29715_5_gram4_run0_eq : (box29715_5_gram3_left.bind (run row29715Orientation.signs 13 0x815485218154852181548521b26585728742b291928142515241)) = box29715_5_gram4_run0 := by decide +kernel

private theorem box29715_5_gram4_run : box29715_5_gram3_left.bind (run row29715Orientation.signs 13 0x815485218154852181548521b26585728742b291928142515241) = box29715_5_gram4_run0 :=
  box29715_5_gram4_run0_eq

private def box29715_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_5_gram4_run0 0 0 1 2 (34977730104735) false).map Grid.toRows)
private def box29715_5_gram4_left : Option (Grid 12) := box29715_5_gram4_leftRows.map Grid.ofRows
private theorem box29715_5_gram4_left_eq : splitChild? row29715Orientation.signs box29715_5_gram4_run0 0 0 1 2 (34977730104735) false = box29715_5_gram4_left := by decide +kernel

private def box29715_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_5_gram4_run0 0 0 1 2 (34977730104735) true).map Grid.toRows)
private def box29715_5_gram4_right : Option (Grid 12) := box29715_5_gram4_rightRows.map Grid.ofRows
private theorem box29715_5_gram4_right_eq : splitChild? row29715Orientation.signs box29715_5_gram4_run0 0 0 1 2 (34977730104735) true = box29715_5_gram4_right := by decide +kernel

private def box29715_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_5_gram4_left.bind (run row29715Orientation.signs 32 0x73ba73b9b3656392978292b1b78192815321b7a063106387839673a5b265b1657684815497a36192768271828572b0627352715287429132b891b291928142515241852183215321b021632061203210))).map Grid.toRows)
private def box29715_5_gram5_run0 : Option (Grid 12) := box29715_5_gram5_run0Rows.map Grid.ofRows
private theorem box29715_5_gram5_run0_eq : (box29715_5_gram4_left.bind (run row29715Orientation.signs 32 0x73ba73b9b3656392978292b1b78192815321b7a063106387839673a5b265b1657684815497a36192768271828572b0627352715287429132b891b291928142515241852183215321b021632061203210)) = box29715_5_gram5_run0 := by decide +kernel

private def box29715_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_5_gram5_run0.bind (run row29715Orientation.signs 8 0x73ba73b9b3656392978292b1b7819281))).map Grid.toRows)
private def box29715_5_gram5_run32 : Option (Grid 12) := box29715_5_gram5_run32Rows.map Grid.ofRows
private theorem box29715_5_gram5_run32_eq : (box29715_5_gram5_run0.bind (run row29715Orientation.signs 8 0x73ba73b9b3656392978292b1b7819281)) = box29715_5_gram5_run32 := by decide +kernel

private theorem box29715_5_gram5_run : box29715_5_gram4_left.bind (run row29715Orientation.signs 40 0x73ba73b9b3656392978292b1b78192815321b7a063106387839673a5b265b1657684815497a36192768271828572b0627352715287429132b891b291928142515241852183215321b021632061203210) = box29715_5_gram5_run32 :=
  run_from_eq row29715Orientation.signs 32 8 0x73ba73b9b3656392978292b1b78192815321b7a063106387839673a5b265b1657684815497a36192768271828572b0627352715287429132b891b291928142515241852183215321b021632061203210 box29715_5_gram5_run0_eq (box29715_5_gram5_run32_eq)

def box29715_5_gram5 : Tree 12 := .close 40 0x73ba73b9b3656392978292b1b78192815321b7a063106387839673a5b265b1657684815497a36192768271828572b0627352715287429132b891b291928142515241852183215321b021632061203210
private theorem box29715_5_gram5_checked : box29715_5_gram5.checkToFrom row29715Orientation.signs (fun _ => false) box29715_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box29715_5_gram5_run (by decide +kernel)

private def box29715_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_5_gram4_right.bind (run row29715Orientation.signs 7 0x4372735243525241532143213210))).map Grid.toRows)
private def box29715_5_gram6_run0 : Option (Grid 12) := box29715_5_gram6_run0Rows.map Grid.ofRows
private theorem box29715_5_gram6_run0_eq : (box29715_5_gram4_right.bind (run row29715Orientation.signs 7 0x4372735243525241532143213210)) = box29715_5_gram6_run0 := by decide +kernel

private theorem box29715_5_gram6_run : box29715_5_gram4_right.bind (run row29715Orientation.signs 7 0x4372735243525241532143213210) = box29715_5_gram6_run0 :=
  box29715_5_gram6_run0_eq

def box29715_5_gram6 : Tree 12 := .close 7 0x4372735243525241532143213210
private theorem box29715_5_gram6_checked : box29715_5_gram6.checkToFrom row29715Orientation.signs (fun _ => false) box29715_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box29715_5_gram6_run (by decide +kernel)

def box29715_5_gram4 : Tree 12 := .split 13 0x815485218154852181548521b26585728742b291928142515241 1 2 (34977730104735) box29715_5_gram5 box29715_5_gram6
private theorem box29715_5_gram4_checked : box29715_5_gram4.checkToFrom row29715Orientation.signs (fun _ => false) box29715_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box29715_5_gram4_run box29715_5_gram4_left_eq box29715_5_gram4_right_eq box29715_5_gram5_checked box29715_5_gram6_checked

private def box29715_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_5_gram3_right.bind (run row29715Orientation.signs 3 0x753252413210))).map Grid.toRows)
private def box29715_5_gram7_run0 : Option (Grid 12) := box29715_5_gram7_run0Rows.map Grid.ofRows
private theorem box29715_5_gram7_run0_eq : (box29715_5_gram3_right.bind (run row29715Orientation.signs 3 0x753252413210)) = box29715_5_gram7_run0 := by decide +kernel

private theorem box29715_5_gram7_run : box29715_5_gram3_right.bind (run row29715Orientation.signs 3 0x753252413210) = box29715_5_gram7_run0 :=
  box29715_5_gram7_run0_eq

def box29715_5_gram7 : Tree 12 := .close 3 0x753252413210
private theorem box29715_5_gram7_checked : box29715_5_gram7.checkToFrom row29715Orientation.signs (fun _ => false) box29715_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box29715_5_gram7_run (by decide +kernel)

def box29715_5_gram3 : Tree 12 := .split 1 0x6042 1 2 (49891352123493) box29715_5_gram4 box29715_5_gram7
private theorem box29715_5_gram3_checked : box29715_5_gram3.checkToFrom row29715Orientation.signs (fun _ => false) box29715_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box29715_5_gram3_run box29715_5_gram3_left_eq box29715_5_gram3_right_eq box29715_5_gram4_checked box29715_5_gram7_checked

private def box29715_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_5_gram2_right.bind (run row29715Orientation.signs 1 0x8742))).map Grid.toRows)
private def box29715_5_gram8_run0 : Option (Grid 12) := box29715_5_gram8_run0Rows.map Grid.ofRows
private theorem box29715_5_gram8_run0_eq : (box29715_5_gram2_right.bind (run row29715Orientation.signs 1 0x8742)) = box29715_5_gram8_run0 := by decide +kernel

private theorem box29715_5_gram8_run : box29715_5_gram2_right.bind (run row29715Orientation.signs 1 0x8742) = box29715_5_gram8_run0 :=
  box29715_5_gram8_run0_eq

private def box29715_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_5_gram8_run0 0 0 1 2 (49891352123493) false).map Grid.toRows)
private def box29715_5_gram8_left : Option (Grid 12) := box29715_5_gram8_leftRows.map Grid.ofRows
private theorem box29715_5_gram8_left_eq : splitChild? row29715Orientation.signs box29715_5_gram8_run0 0 0 1 2 (49891352123493) false = box29715_5_gram8_left := by decide +kernel

private def box29715_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_5_gram8_run0 0 0 1 2 (49891352123493) true).map Grid.toRows)
private def box29715_5_gram8_right : Option (Grid 12) := box29715_5_gram8_rightRows.map Grid.ofRows
private theorem box29715_5_gram8_right_eq : splitChild? row29715Orientation.signs box29715_5_gram8_run0 0 0 1 2 (49891352123493) true = box29715_5_gram8_right := by decide +kernel

private def box29715_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_5_gram8_left.bind (run row29715Orientation.signs 4 0x61927182b2919281))).map Grid.toRows)
private def box29715_5_gram9_run0 : Option (Grid 12) := box29715_5_gram9_run0Rows.map Grid.ofRows
private theorem box29715_5_gram9_run0_eq : (box29715_5_gram8_left.bind (run row29715Orientation.signs 4 0x61927182b2919281)) = box29715_5_gram9_run0 := by decide +kernel

private theorem box29715_5_gram9_run : box29715_5_gram8_left.bind (run row29715Orientation.signs 4 0x61927182b2919281) = box29715_5_gram9_run0 :=
  box29715_5_gram9_run0_eq

private def box29715_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_5_gram9_run0 0 0 2 4 (-126105165081885) false).map Grid.toRows)
private def box29715_5_gram9_left : Option (Grid 12) := box29715_5_gram9_leftRows.map Grid.ofRows
private theorem box29715_5_gram9_left_eq : splitChild? row29715Orientation.signs box29715_5_gram9_run0 0 0 2 4 (-126105165081885) false = box29715_5_gram9_left := by decide +kernel

private def box29715_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_5_gram9_run0 0 0 2 4 (-126105165081885) true).map Grid.toRows)
private def box29715_5_gram9_right : Option (Grid 12) := box29715_5_gram9_rightRows.map Grid.ofRows
private theorem box29715_5_gram9_right_eq : splitChild? row29715Orientation.signs box29715_5_gram9_run0 0 0 2 4 (-126105165081885) true = box29715_5_gram9_right := by decide +kernel

private def box29715_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_5_gram9_left.bind (run row29715Orientation.signs 2 0x87426042))).map Grid.toRows)
private def box29715_5_gram10_run0 : Option (Grid 12) := box29715_5_gram10_run0Rows.map Grid.ofRows
private theorem box29715_5_gram10_run0_eq : (box29715_5_gram9_left.bind (run row29715Orientation.signs 2 0x87426042)) = box29715_5_gram10_run0 := by decide +kernel

private theorem box29715_5_gram10_run : box29715_5_gram9_left.bind (run row29715Orientation.signs 2 0x87426042) = box29715_5_gram10_run0 :=
  box29715_5_gram10_run0_eq

private def box29715_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_5_gram10_run0 0 0 1 2 (34977730104735) false).map Grid.toRows)
private def box29715_5_gram10_left : Option (Grid 12) := box29715_5_gram10_leftRows.map Grid.ofRows
private theorem box29715_5_gram10_left_eq : splitChild? row29715Orientation.signs box29715_5_gram10_run0 0 0 1 2 (34977730104735) false = box29715_5_gram10_left := by decide +kernel

private def box29715_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_5_gram10_run0 0 0 1 2 (34977730104735) true).map Grid.toRows)
private def box29715_5_gram10_right : Option (Grid 12) := box29715_5_gram10_rightRows.map Grid.ofRows
private theorem box29715_5_gram10_right_eq : splitChild? row29715Orientation.signs box29715_5_gram10_run0 0 0 1 2 (34977730104735) true = box29715_5_gram10_right := by decide +kernel

private def box29715_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_5_gram10_left.bind (run row29715Orientation.signs 22 0x21b9b265b1655263639261929132928132815321639852b68396b26581747142524183216321632061203210))).map Grid.toRows)
private def box29715_5_gram11_run0 : Option (Grid 12) := box29715_5_gram11_run0Rows.map Grid.ofRows
private theorem box29715_5_gram11_run0_eq : (box29715_5_gram10_left.bind (run row29715Orientation.signs 22 0x21b9b265b1655263639261929132928132815321639852b68396b26581747142524183216321632061203210)) = box29715_5_gram11_run0 := by decide +kernel

private theorem box29715_5_gram11_run : box29715_5_gram10_left.bind (run row29715Orientation.signs 22 0x21b9b265b1655263639261929132928132815321639852b68396b26581747142524183216321632061203210) = box29715_5_gram11_run0 :=
  box29715_5_gram11_run0_eq

def box29715_5_gram11 : Tree 12 := .close 22 0x21b9b265b1655263639261929132928132815321639852b68396b26581747142524183216321632061203210
private theorem box29715_5_gram11_checked : box29715_5_gram11.checkToFrom row29715Orientation.signs (fun _ => false) box29715_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box29715_5_gram11_run (by decide +kernel)

private def box29715_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_5_gram10_right.bind (run row29715Orientation.signs 7 0x4382837243727352524143213210))).map Grid.toRows)
private def box29715_5_gram12_run0 : Option (Grid 12) := box29715_5_gram12_run0Rows.map Grid.ofRows
private theorem box29715_5_gram12_run0_eq : (box29715_5_gram10_right.bind (run row29715Orientation.signs 7 0x4382837243727352524143213210)) = box29715_5_gram12_run0 := by decide +kernel

private theorem box29715_5_gram12_run : box29715_5_gram10_right.bind (run row29715Orientation.signs 7 0x4382837243727352524143213210) = box29715_5_gram12_run0 :=
  box29715_5_gram12_run0_eq

def box29715_5_gram12 : Tree 12 := .close 7 0x4382837243727352524143213210
private theorem box29715_5_gram12_checked : box29715_5_gram12.checkToFrom row29715Orientation.signs (fun _ => false) box29715_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box29715_5_gram12_run (by decide +kernel)

def box29715_5_gram10 : Tree 12 := .split 2 0x87426042 1 2 (34977730104735) box29715_5_gram11 box29715_5_gram12
private theorem box29715_5_gram10_checked : box29715_5_gram10.checkToFrom row29715Orientation.signs (fun _ => false) box29715_5_gram9_left = true :=
  Tree.checkToFrom_split_eq box29715_5_gram10_run box29715_5_gram10_left_eq box29715_5_gram10_right_eq box29715_5_gram11_checked box29715_5_gram12_checked

private def box29715_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_5_gram9_right.bind (run row29715Orientation.signs 9 0xb562b291928152b6b2658174874271425241))).map Grid.toRows)
private def box29715_5_gram13_run0 : Option (Grid 12) := box29715_5_gram13_run0Rows.map Grid.ofRows
private theorem box29715_5_gram13_run0_eq : (box29715_5_gram9_right.bind (run row29715Orientation.signs 9 0xb562b291928152b6b2658174874271425241)) = box29715_5_gram13_run0 := by decide +kernel

private theorem box29715_5_gram13_run : box29715_5_gram9_right.bind (run row29715Orientation.signs 9 0xb562b291928152b6b2658174874271425241) = box29715_5_gram13_run0 :=
  box29715_5_gram13_run0_eq

def box29715_5_gram13 : Tree 12 := .close 9 0xb562b291928152b6b2658174874271425241
private theorem box29715_5_gram13_checked : box29715_5_gram13.checkToFrom row29715Orientation.signs (fun _ => false) box29715_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box29715_5_gram13_run (by decide +kernel)

def box29715_5_gram9 : Tree 12 := .split 4 0x61927182b2919281 2 4 (-126105165081885) box29715_5_gram10 box29715_5_gram13
private theorem box29715_5_gram9_checked : box29715_5_gram9.checkToFrom row29715Orientation.signs (fun _ => false) box29715_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box29715_5_gram9_run box29715_5_gram9_left_eq box29715_5_gram9_right_eq box29715_5_gram10_checked box29715_5_gram13_checked

private def box29715_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_5_gram8_right.bind (run row29715Orientation.signs 8 0x42737382438283724372832143213210))).map Grid.toRows)
private def box29715_5_gram14_run0 : Option (Grid 12) := box29715_5_gram14_run0Rows.map Grid.ofRows
private theorem box29715_5_gram14_run0_eq : (box29715_5_gram8_right.bind (run row29715Orientation.signs 8 0x42737382438283724372832143213210)) = box29715_5_gram14_run0 := by decide +kernel

private theorem box29715_5_gram14_run : box29715_5_gram8_right.bind (run row29715Orientation.signs 8 0x42737382438283724372832143213210) = box29715_5_gram14_run0 :=
  box29715_5_gram14_run0_eq

def box29715_5_gram14 : Tree 12 := .close 8 0x42737382438283724372832143213210
private theorem box29715_5_gram14_checked : box29715_5_gram14.checkToFrom row29715Orientation.signs (fun _ => false) box29715_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box29715_5_gram14_run (by decide +kernel)

def box29715_5_gram8 : Tree 12 := .split 1 0x8742 1 2 (49891352123493) box29715_5_gram9 box29715_5_gram14
private theorem box29715_5_gram8_checked : box29715_5_gram8.checkToFrom row29715Orientation.signs (fun _ => false) box29715_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box29715_5_gram8_run box29715_5_gram8_left_eq box29715_5_gram8_right_eq box29715_5_gram9_checked box29715_5_gram14_checked

def box29715_5_gram2 : Tree 12 := .split 0 0x0 2 4 (-142803444029439) box29715_5_gram3 box29715_5_gram8
private theorem box29715_5_gram2_checked : box29715_5_gram2.checkToFrom row29715Orientation.signs (fun _ => false) box29715_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box29715_5_gram2_run box29715_5_gram2_left_eq box29715_5_gram2_right_eq box29715_5_gram3_checked box29715_5_gram8_checked

private def box29715_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_5_gram1_right.bind (run row29715Orientation.signs 10 0x4382837243727352874242515241432121303210))).map Grid.toRows)
private def box29715_5_gram15_run0 : Option (Grid 12) := box29715_5_gram15_run0Rows.map Grid.ofRows
private theorem box29715_5_gram15_run0_eq : (box29715_5_gram1_right.bind (run row29715Orientation.signs 10 0x4382837243727352874242515241432121303210)) = box29715_5_gram15_run0 := by decide +kernel

private theorem box29715_5_gram15_run : box29715_5_gram1_right.bind (run row29715Orientation.signs 10 0x4382837243727352874242515241432121303210) = box29715_5_gram15_run0 :=
  box29715_5_gram15_run0_eq

def box29715_5_gram15 : Tree 12 := .close 10 0x4382837243727352874242515241432121303210
private theorem box29715_5_gram15_checked : box29715_5_gram15.checkToFrom row29715Orientation.signs (fun _ => false) box29715_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box29715_5_gram15_run (by decide +kernel)

def box29715_5_gram1 : Tree 12 := .split 1 0x2140 1 2 (79718596161009) box29715_5_gram2 box29715_5_gram15
private theorem box29715_5_gram1_checked : box29715_5_gram1.checkToFrom row29715Orientation.signs (fun _ => false) box29715_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box29715_5_gram1_run box29715_5_gram1_left_eq box29715_5_gram1_right_eq box29715_5_gram2_checked box29715_5_gram15_checked

private def box29715_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_5_gram0_right.bind (run row29715Orientation.signs 1 0x8742))).map Grid.toRows)
private def box29715_5_gram16_run0 : Option (Grid 12) := box29715_5_gram16_run0Rows.map Grid.ofRows
private theorem box29715_5_gram16_run0_eq : (box29715_5_gram0_right.bind (run row29715Orientation.signs 1 0x8742)) = box29715_5_gram16_run0 := by decide +kernel

private theorem box29715_5_gram16_run : box29715_5_gram0_right.bind (run row29715Orientation.signs 1 0x8742) = box29715_5_gram16_run0 :=
  box29715_5_gram16_run0_eq

private def box29715_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_5_gram16_run0 0 0 1 2 (85889272239705) false).map Grid.toRows)
private def box29715_5_gram16_left : Option (Grid 12) := box29715_5_gram16_leftRows.map Grid.ofRows
private theorem box29715_5_gram16_left_eq : splitChild? row29715Orientation.signs box29715_5_gram16_run0 0 0 1 2 (85889272239705) false = box29715_5_gram16_left := by decide +kernel

private def box29715_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_5_gram16_run0 0 0 1 2 (85889272239705) true).map Grid.toRows)
private def box29715_5_gram16_right : Option (Grid 12) := box29715_5_gram16_rightRows.map Grid.ofRows
private theorem box29715_5_gram16_right_eq : splitChild? row29715Orientation.signs box29715_5_gram16_run0 0 0 1 2 (85889272239705) true = box29715_5_gram16_right := by decide +kernel

private def box29715_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_5_gram16_left.bind (run row29715Orientation.signs 1 0x9281))).map Grid.toRows)
private def box29715_5_gram17_run0 : Option (Grid 12) := box29715_5_gram17_run0Rows.map Grid.ofRows
private theorem box29715_5_gram17_run0_eq : (box29715_5_gram16_left.bind (run row29715Orientation.signs 1 0x9281)) = box29715_5_gram17_run0 := by decide +kernel

private theorem box29715_5_gram17_run : box29715_5_gram16_left.bind (run row29715Orientation.signs 1 0x9281) = box29715_5_gram17_run0 :=
  box29715_5_gram17_run0_eq

private def box29715_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_5_gram17_run0 0 0 2 4 (-66710211644353) false).map Grid.toRows)
private def box29715_5_gram17_left : Option (Grid 12) := box29715_5_gram17_leftRows.map Grid.ofRows
private theorem box29715_5_gram17_left_eq : splitChild? row29715Orientation.signs box29715_5_gram17_run0 0 0 2 4 (-66710211644353) false = box29715_5_gram17_left := by decide +kernel

private def box29715_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_5_gram17_run0 0 0 2 4 (-66710211644353) true).map Grid.toRows)
private def box29715_5_gram17_right : Option (Grid 12) := box29715_5_gram17_rightRows.map Grid.ofRows
private theorem box29715_5_gram17_right_eq : splitChild? row29715Orientation.signs box29715_5_gram17_run0 0 0 2 4 (-66710211644353) true = box29715_5_gram17_right := by decide +kernel

private theorem box29715_5_gram18_run : box29715_5_gram17_left.bind (run row29715Orientation.signs 0 0x0) = box29715_5_gram17_left :=
  run_from_zero row29715Orientation.signs 0 box29715_5_gram17_left

private def box29715_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_5_gram17_left 0 0 1 2 (52976690162841) false).map Grid.toRows)
private def box29715_5_gram18_left : Option (Grid 12) := box29715_5_gram18_leftRows.map Grid.ofRows
private theorem box29715_5_gram18_left_eq : splitChild? row29715Orientation.signs box29715_5_gram17_left 0 0 1 2 (52976690162841) false = box29715_5_gram18_left := by decide +kernel

private def box29715_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_5_gram17_left 0 0 1 2 (52976690162841) true).map Grid.toRows)
private def box29715_5_gram18_right : Option (Grid 12) := box29715_5_gram18_rightRows.map Grid.ofRows
private theorem box29715_5_gram18_right_eq : splitChild? row29715Orientation.signs box29715_5_gram17_left 0 0 1 2 (52976690162841) true = box29715_5_gram18_right := by decide +kernel

private def box29715_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_5_gram18_left.bind (run row29715Orientation.signs 6 0x514252b6b265b29192815241))).map Grid.toRows)
private def box29715_5_gram19_run0 : Option (Grid 12) := box29715_5_gram19_run0Rows.map Grid.ofRows
private theorem box29715_5_gram19_run0_eq : (box29715_5_gram18_left.bind (run row29715Orientation.signs 6 0x514252b6b265b29192815241)) = box29715_5_gram19_run0 := by decide +kernel

private theorem box29715_5_gram19_run : box29715_5_gram18_left.bind (run row29715Orientation.signs 6 0x514252b6b265b29192815241) = box29715_5_gram19_run0 :=
  box29715_5_gram19_run0_eq

def box29715_5_gram19 : Tree 12 := .close 6 0x514252b6b265b29192815241
private theorem box29715_5_gram19_checked : box29715_5_gram19.checkToFrom row29715Orientation.signs (fun _ => false) box29715_5_gram18_left = true :=
  Tree.checkToFrom_close_eq box29715_5_gram19_run (by decide +kernel)

private def box29715_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_5_gram18_right.bind (run row29715Orientation.signs 32 0x536263425321639852438372437263ba52b673a5b26542735243a6724372b321532152b673a5b26576845273a2538732532152b6b265527352b673a5b26552735321432152b6b2655273738243828372524183213210))).map Grid.toRows)
private def box29715_5_gram20_run0 : Option (Grid 12) := box29715_5_gram20_run0Rows.map Grid.ofRows
private theorem box29715_5_gram20_run0_eq : (box29715_5_gram18_right.bind (run row29715Orientation.signs 32 0x536263425321639852438372437263ba52b673a5b26542735243a6724372b321532152b673a5b26576845273a2538732532152b6b265527352b673a5b26552735321432152b6b2655273738243828372524183213210)) = box29715_5_gram20_run0 := by decide +kernel

private def box29715_5_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_5_gram20_run0.bind (run row29715Orientation.signs 11 0x536263425321639852438372437263ba52b673a5b265))).map Grid.toRows)
private def box29715_5_gram20_run32 : Option (Grid 12) := box29715_5_gram20_run32Rows.map Grid.ofRows
private theorem box29715_5_gram20_run32_eq : (box29715_5_gram20_run0.bind (run row29715Orientation.signs 11 0x536263425321639852438372437263ba52b673a5b265)) = box29715_5_gram20_run32 := by decide +kernel

private theorem box29715_5_gram20_run : box29715_5_gram18_right.bind (run row29715Orientation.signs 43 0x536263425321639852438372437263ba52b673a5b26542735243a6724372b321532152b673a5b26576845273a2538732532152b6b265527352b673a5b26552735321432152b6b2655273738243828372524183213210) = box29715_5_gram20_run32 :=
  run_from_eq row29715Orientation.signs 32 11 0x536263425321639852438372437263ba52b673a5b26542735243a6724372b321532152b673a5b26576845273a2538732532152b6b265527352b673a5b26552735321432152b6b2655273738243828372524183213210 box29715_5_gram20_run0_eq (box29715_5_gram20_run32_eq)

def box29715_5_gram20 : Tree 12 := .close 43 0x536263425321639852438372437263ba52b673a5b26542735243a6724372b321532152b673a5b26576845273a2538732532152b6b265527352b673a5b26552735321432152b6b2655273738243828372524183213210
private theorem box29715_5_gram20_checked : box29715_5_gram20.checkToFrom row29715Orientation.signs (fun _ => false) box29715_5_gram18_right = true :=
  Tree.checkToFrom_close_eq box29715_5_gram20_run (by decide +kernel)

def box29715_5_gram18 : Tree 12 := .split 0 0x0 1 2 (52976690162841) box29715_5_gram19 box29715_5_gram20
private theorem box29715_5_gram18_checked : box29715_5_gram18.checkToFrom row29715Orientation.signs (fun _ => false) box29715_5_gram17_left = true :=
  Tree.checkToFrom_split_eq box29715_5_gram18_run box29715_5_gram18_left_eq box29715_5_gram18_right_eq box29715_5_gram19_checked box29715_5_gram20_checked

private def box29715_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_5_gram17_right.bind (run row29715Orientation.signs 12 0x924194214287948692648672874276429421428776848742))).map Grid.toRows)
private def box29715_5_gram21_run0 : Option (Grid 12) := box29715_5_gram21_run0Rows.map Grid.ofRows
private theorem box29715_5_gram21_run0_eq : (box29715_5_gram17_right.bind (run row29715Orientation.signs 12 0x924194214287948692648672874276429421428776848742)) = box29715_5_gram21_run0 := by decide +kernel

private theorem box29715_5_gram21_run : box29715_5_gram17_right.bind (run row29715Orientation.signs 12 0x924194214287948692648672874276429421428776848742) = box29715_5_gram21_run0 :=
  box29715_5_gram21_run0_eq

def box29715_5_gram21 : Tree 12 := .close 12 0x924194214287948692648672874276429421428776848742
private theorem box29715_5_gram21_checked : box29715_5_gram21.checkToFrom row29715Orientation.signs (fun _ => false) box29715_5_gram17_right = true :=
  Tree.checkToFrom_close_eq box29715_5_gram21_run (by decide +kernel)

def box29715_5_gram17 : Tree 12 := .split 1 0x9281 2 4 (-66710211644353) box29715_5_gram18 box29715_5_gram21
private theorem box29715_5_gram17_checked : box29715_5_gram17.checkToFrom row29715Orientation.signs (fun _ => false) box29715_5_gram16_left = true :=
  Tree.checkToFrom_split_eq box29715_5_gram17_run box29715_5_gram17_left_eq box29715_5_gram17_right_eq box29715_5_gram18_checked box29715_5_gram21_checked

private def box29715_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_5_gram16_right.bind (run row29715Orientation.signs 15 0x715475a373827132832153212130321052b6b26552737382832121303210))).map Grid.toRows)
private def box29715_5_gram22_run0 : Option (Grid 12) := box29715_5_gram22_run0Rows.map Grid.ofRows
private theorem box29715_5_gram22_run0_eq : (box29715_5_gram16_right.bind (run row29715Orientation.signs 15 0x715475a373827132832153212130321052b6b26552737382832121303210)) = box29715_5_gram22_run0 := by decide +kernel

private theorem box29715_5_gram22_run : box29715_5_gram16_right.bind (run row29715Orientation.signs 15 0x715475a373827132832153212130321052b6b26552737382832121303210) = box29715_5_gram22_run0 :=
  box29715_5_gram22_run0_eq

def box29715_5_gram22 : Tree 12 := .close 15 0x715475a373827132832153212130321052b6b26552737382832121303210
private theorem box29715_5_gram22_checked : box29715_5_gram22.checkToFrom row29715Orientation.signs (fun _ => false) box29715_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box29715_5_gram22_run (by decide +kernel)

def box29715_5_gram16 : Tree 12 := .split 1 0x8742 1 2 (85889272239705) box29715_5_gram17 box29715_5_gram22
private theorem box29715_5_gram16_checked : box29715_5_gram16.checkToFrom row29715Orientation.signs (fun _ => false) box29715_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box29715_5_gram16_run box29715_5_gram16_left_eq box29715_5_gram16_right_eq box29715_5_gram17_checked box29715_5_gram22_checked

def box29715_5_gram0 : Tree 12 := .split 5 0x21303210948673a52130 2 4 (-109406886134330) box29715_5_gram1 box29715_5_gram16
private theorem box29715_5_gram0_checked : box29715_5_gram0.checkToFrom row29715Orientation.signs (fun _ => false) box29715_5_start = true :=
  Tree.checkToFrom_split_eq box29715_5_gram0_run box29715_5_gram0_left_eq box29715_5_gram0_right_eq box29715_5_gram1_checked box29715_5_gram16_checked

def box29715_5 : CoherenceTree 12 := .box box29715_5_gram0

theorem box29715_5_checked : box29715_5.withAngles row29715Pattern row29715Orientation.signs row29715Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29715Pattern) (s := row29715Orientation.signs) (cuts := row29715Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box29715_5_gram0)
    box29715_5_start_eq box29715_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
