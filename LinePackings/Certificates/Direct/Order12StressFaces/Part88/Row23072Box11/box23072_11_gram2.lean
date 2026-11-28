module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box11.Bounds

/-! # Gram checks for row 23072 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box23072_11_gram2_run : box23072_11_gram1_left.bind (run row23072Orientation.signs 0 0x0) = box23072_11_gram1_left :=
  run_from_zero row23072Orientation.signs 0 box23072_11_gram1_left

private def box23072_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram1_left 0 0 0 5 (165254104200589) false).map Grid.toRows)
private def box23072_11_gram2_left : Option (Grid 12) := box23072_11_gram2_leftRows.map Grid.ofRows
private theorem box23072_11_gram2_left_eq : splitChild? row23072Orientation.signs box23072_11_gram1_left 0 0 0 5 (165254104200589) false = box23072_11_gram2_left := by decide +kernel

private def box23072_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram1_left 0 0 0 5 (165254104200589) true).map Grid.toRows)
private def box23072_11_gram2_right : Option (Grid 12) := box23072_11_gram2_rightRows.map Grid.ofRows
private theorem box23072_11_gram2_right_eq : splitChild? row23072Orientation.signs box23072_11_gram1_left 0 0 0 5 (165254104200589) true = box23072_11_gram2_right := by decide +kernel

private def box23072_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram2_left.bind (run row23072Orientation.signs 15 0x325121305320321021502130321021535021215021305320321050212150))).map Grid.toRows)
private def box23072_11_gram3_run0 : Option (Grid 12) := box23072_11_gram3_run0Rows.map Grid.ofRows
private theorem box23072_11_gram3_run0_eq : (box23072_11_gram2_left.bind (run row23072Orientation.signs 15 0x325121305320321021502130321021535021215021305320321050212150)) = box23072_11_gram3_run0 := by decide +kernel

private theorem box23072_11_gram3_run : box23072_11_gram2_left.bind (run row23072Orientation.signs 15 0x325121305320321021502130321021535021215021305320321050212150) = box23072_11_gram3_run0 :=
  box23072_11_gram3_run0_eq

def box23072_11_gram3 : Tree 12 := .close 15 0x325121305320321021502130321021535021215021305320321050212150
private theorem box23072_11_gram3_checked : box23072_11_gram3.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box23072_11_gram3_run (by decide +kernel)

private def box23072_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram2_right.bind (run row23072Orientation.signs 2 0x706276a2))).map Grid.toRows)
private def box23072_11_gram4_run0 : Option (Grid 12) := box23072_11_gram4_run0Rows.map Grid.ofRows
private theorem box23072_11_gram4_run0_eq : (box23072_11_gram2_right.bind (run row23072Orientation.signs 2 0x706276a2)) = box23072_11_gram4_run0 := by decide +kernel

private theorem box23072_11_gram4_run : box23072_11_gram2_right.bind (run row23072Orientation.signs 2 0x706276a2) = box23072_11_gram4_run0 :=
  box23072_11_gram4_run0_eq

private def box23072_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram4_run0 0 0 1 11 (47885108687234) false).map Grid.toRows)
private def box23072_11_gram4_left : Option (Grid 12) := box23072_11_gram4_leftRows.map Grid.ofRows
private theorem box23072_11_gram4_left_eq : splitChild? row23072Orientation.signs box23072_11_gram4_run0 0 0 1 11 (47885108687234) false = box23072_11_gram4_left := by decide +kernel

private def box23072_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram4_run0 0 0 1 11 (47885108687234) true).map Grid.toRows)
private def box23072_11_gram4_right : Option (Grid 12) := box23072_11_gram4_rightRows.map Grid.ofRows
private theorem box23072_11_gram4_right_eq : splitChild? row23072Orientation.signs box23072_11_gram4_run0 0 0 1 11 (47885108687234) true = box23072_11_gram4_right := by decide +kernel

private def box23072_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram4_left.bind (run row23072Orientation.signs 10 0x312021b661a4a1b8a8b7b781b751b25171206120))).map Grid.toRows)
private def box23072_11_gram5_run0 : Option (Grid 12) := box23072_11_gram5_run0Rows.map Grid.ofRows
private theorem box23072_11_gram5_run0_eq : (box23072_11_gram4_left.bind (run row23072Orientation.signs 10 0x312021b661a4a1b8a8b7b781b751b25171206120)) = box23072_11_gram5_run0 := by decide +kernel

private theorem box23072_11_gram5_run : box23072_11_gram4_left.bind (run row23072Orientation.signs 10 0x312021b661a4a1b8a8b7b781b751b25171206120) = box23072_11_gram5_run0 :=
  box23072_11_gram5_run0_eq

def box23072_11_gram5 : Tree 12 := .close 10 0x312021b661a4a1b8a8b7b781b751b25171206120
private theorem box23072_11_gram5_checked : box23072_11_gram5.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box23072_11_gram5_run (by decide +kernel)

private def box23072_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram4_right.bind (run row23072Orientation.signs 1 0x61b5))).map Grid.toRows)
private def box23072_11_gram6_run0 : Option (Grid 12) := box23072_11_gram6_run0Rows.map Grid.ofRows
private theorem box23072_11_gram6_run0_eq : (box23072_11_gram4_right.bind (run row23072Orientation.signs 1 0x61b5)) = box23072_11_gram6_run0 := by decide +kernel

private theorem box23072_11_gram6_run : box23072_11_gram4_right.bind (run row23072Orientation.signs 1 0x61b5) = box23072_11_gram6_run0 :=
  box23072_11_gram6_run0_eq

private def box23072_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram6_run0 0 0 0 5 (186737609111148) false).map Grid.toRows)
private def box23072_11_gram6_left : Option (Grid 12) := box23072_11_gram6_leftRows.map Grid.ofRows
private theorem box23072_11_gram6_left_eq : splitChild? row23072Orientation.signs box23072_11_gram6_run0 0 0 0 5 (186737609111148) false = box23072_11_gram6_left := by decide +kernel

private def box23072_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram6_run0 0 0 0 5 (186737609111148) true).map Grid.toRows)
private def box23072_11_gram6_right : Option (Grid 12) := box23072_11_gram6_rightRows.map Grid.ofRows
private theorem box23072_11_gram6_right_eq : splitChild? row23072Orientation.signs box23072_11_gram6_run0 0 0 0 5 (186737609111148) true = box23072_11_gram6_right := by decide +kernel

private def box23072_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram6_left.bind (run row23072Orientation.signs 3 0x213032102150))).map Grid.toRows)
private def box23072_11_gram7_run0 : Option (Grid 12) := box23072_11_gram7_run0Rows.map Grid.ofRows
private theorem box23072_11_gram7_run0_eq : (box23072_11_gram6_left.bind (run row23072Orientation.signs 3 0x213032102150)) = box23072_11_gram7_run0 := by decide +kernel

private theorem box23072_11_gram7_run : box23072_11_gram6_left.bind (run row23072Orientation.signs 3 0x213032102150) = box23072_11_gram7_run0 :=
  box23072_11_gram7_run0_eq

private def box23072_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram7_run0 0 0 1 11 (59079677828302) false).map Grid.toRows)
private def box23072_11_gram7_left : Option (Grid 12) := box23072_11_gram7_leftRows.map Grid.ofRows
private theorem box23072_11_gram7_left_eq : splitChild? row23072Orientation.signs box23072_11_gram7_run0 0 0 1 11 (59079677828302) false = box23072_11_gram7_left := by decide +kernel

private def box23072_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram7_run0 0 0 1 11 (59079677828302) true).map Grid.toRows)
private def box23072_11_gram7_right : Option (Grid 12) := box23072_11_gram7_rightRows.map Grid.ofRows
private theorem box23072_11_gram7_right_eq : splitChild? row23072Orientation.signs box23072_11_gram7_run0 0 0 1 11 (59079677828302) true = box23072_11_gram7_right := by decide +kernel

private def box23072_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram7_left.bind (run row23072Orientation.signs 11 0xb261b25161b02130321021b661a4a1b8a8b2b251b051))).map Grid.toRows)
private def box23072_11_gram8_run0 : Option (Grid 12) := box23072_11_gram8_run0Rows.map Grid.ofRows
private theorem box23072_11_gram8_run0_eq : (box23072_11_gram7_left.bind (run row23072Orientation.signs 11 0xb261b25161b02130321021b661a4a1b8a8b2b251b051)) = box23072_11_gram8_run0 := by decide +kernel

private theorem box23072_11_gram8_run : box23072_11_gram7_left.bind (run row23072Orientation.signs 11 0xb261b25161b02130321021b661a4a1b8a8b2b251b051) = box23072_11_gram8_run0 :=
  box23072_11_gram8_run0_eq

def box23072_11_gram8 : Tree 12 := .close 11 0xb261b25161b02130321021b661a4a1b8a8b2b251b051
private theorem box23072_11_gram8_checked : box23072_11_gram8.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box23072_11_gram8_run (by decide +kernel)

private def box23072_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram7_right.bind (run row23072Orientation.signs 23 0x10b5b094b06440b1b4a1a1b8a164a8616490b960a164405161b0a1b4605286b154b165b061b0b490b960b460b051))).map Grid.toRows)
private def box23072_11_gram9_run0 : Option (Grid 12) := box23072_11_gram9_run0Rows.map Grid.ofRows
private theorem box23072_11_gram9_run0_eq : (box23072_11_gram7_right.bind (run row23072Orientation.signs 23 0x10b5b094b06440b1b4a1a1b8a164a8616490b960a164405161b0a1b4605286b154b165b061b0b490b960b460b051)) = box23072_11_gram9_run0 := by decide +kernel

private theorem box23072_11_gram9_run : box23072_11_gram7_right.bind (run row23072Orientation.signs 23 0x10b5b094b06440b1b4a1a1b8a164a8616490b960a164405161b0a1b4605286b154b165b061b0b490b960b460b051) = box23072_11_gram9_run0 :=
  box23072_11_gram9_run0_eq

def box23072_11_gram9 : Tree 12 := .close 23 0x10b5b094b06440b1b4a1a1b8a164a8616490b960a164405161b0a1b4605286b154b165b061b0b490b960b460b051
private theorem box23072_11_gram9_checked : box23072_11_gram9.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box23072_11_gram9_run (by decide +kernel)

def box23072_11_gram7 : Tree 12 := .split 3 0x213032102150 1 11 (59079677828302) box23072_11_gram8 box23072_11_gram9
private theorem box23072_11_gram7_checked : box23072_11_gram7.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box23072_11_gram7_run box23072_11_gram7_left_eq box23072_11_gram7_right_eq box23072_11_gram8_checked box23072_11_gram9_checked

private def box23072_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram6_right.bind (run row23072Orientation.signs 1 0x2150))).map Grid.toRows)
private def box23072_11_gram10_run0 : Option (Grid 12) := box23072_11_gram10_run0Rows.map Grid.ofRows
private theorem box23072_11_gram10_run0_eq : (box23072_11_gram6_right.bind (run row23072Orientation.signs 1 0x2150)) = box23072_11_gram10_run0 := by decide +kernel

private theorem box23072_11_gram10_run : box23072_11_gram6_right.bind (run row23072Orientation.signs 1 0x2150) = box23072_11_gram10_run0 :=
  box23072_11_gram10_run0_eq

private def box23072_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram10_run0 0 0 1 11 (59079677828302) false).map Grid.toRows)
private def box23072_11_gram10_left : Option (Grid 12) := box23072_11_gram10_leftRows.map Grid.ofRows
private theorem box23072_11_gram10_left_eq : splitChild? row23072Orientation.signs box23072_11_gram10_run0 0 0 1 11 (59079677828302) false = box23072_11_gram10_left := by decide +kernel

private def box23072_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram10_run0 0 0 1 11 (59079677828302) true).map Grid.toRows)
private def box23072_11_gram10_right : Option (Grid 12) := box23072_11_gram10_rightRows.map Grid.ofRows
private theorem box23072_11_gram10_right_eq : splitChild? row23072Orientation.signs box23072_11_gram10_run0 0 0 1 11 (59079677828302) true = box23072_11_gram10_right := by decide +kernel

private def box23072_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram10_left.bind (run row23072Orientation.signs 6 0xb1a4b460a1b8a8b2b251b051))).map Grid.toRows)
private def box23072_11_gram11_run0 : Option (Grid 12) := box23072_11_gram11_run0Rows.map Grid.ofRows
private theorem box23072_11_gram11_run0_eq : (box23072_11_gram10_left.bind (run row23072Orientation.signs 6 0xb1a4b460a1b8a8b2b251b051)) = box23072_11_gram11_run0 := by decide +kernel

private theorem box23072_11_gram11_run : box23072_11_gram10_left.bind (run row23072Orientation.signs 6 0xb1a4b460a1b8a8b2b251b051) = box23072_11_gram11_run0 :=
  box23072_11_gram11_run0_eq

def box23072_11_gram11 : Tree 12 := .close 6 0xb1a4b460a1b8a8b2b251b051
private theorem box23072_11_gram11_checked : box23072_11_gram11.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box23072_11_gram11_run (by decide +kernel)

private def box23072_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram10_right.bind (run row23072Orientation.signs 12 0xb094b064b4a1a1b8a861a164a19486b191b061b0b960b051))).map Grid.toRows)
private def box23072_11_gram12_run0 : Option (Grid 12) := box23072_11_gram12_run0Rows.map Grid.ofRows
private theorem box23072_11_gram12_run0_eq : (box23072_11_gram10_right.bind (run row23072Orientation.signs 12 0xb094b064b4a1a1b8a861a164a19486b191b061b0b960b051)) = box23072_11_gram12_run0 := by decide +kernel

private theorem box23072_11_gram12_run : box23072_11_gram10_right.bind (run row23072Orientation.signs 12 0xb094b064b4a1a1b8a861a164a19486b191b061b0b960b051) = box23072_11_gram12_run0 :=
  box23072_11_gram12_run0_eq

def box23072_11_gram12 : Tree 12 := .close 12 0xb094b064b4a1a1b8a861a164a19486b191b061b0b960b051
private theorem box23072_11_gram12_checked : box23072_11_gram12.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram10_right = true :=
  Tree.checkToFrom_close_eq box23072_11_gram12_run (by decide +kernel)

def box23072_11_gram10 : Tree 12 := .split 1 0x2150 1 11 (59079677828302) box23072_11_gram11 box23072_11_gram12
private theorem box23072_11_gram10_checked : box23072_11_gram10.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box23072_11_gram10_run box23072_11_gram10_left_eq box23072_11_gram10_right_eq box23072_11_gram11_checked box23072_11_gram12_checked

def box23072_11_gram6 : Tree 12 := .split 1 0x61b5 0 5 (186737609111148) box23072_11_gram7 box23072_11_gram10
private theorem box23072_11_gram6_checked : box23072_11_gram6.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box23072_11_gram6_run box23072_11_gram6_left_eq box23072_11_gram6_right_eq box23072_11_gram7_checked box23072_11_gram10_checked

def box23072_11_gram4 : Tree 12 := .split 2 0x706276a2 1 11 (47885108687234) box23072_11_gram5 box23072_11_gram6
private theorem box23072_11_gram4_checked : box23072_11_gram4.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box23072_11_gram4_run box23072_11_gram4_left_eq box23072_11_gram4_right_eq box23072_11_gram5_checked box23072_11_gram6_checked

def box23072_11_gram2 : Tree 12 := .split 0 0x0 0 5 (165254104200589) box23072_11_gram3 box23072_11_gram4
theorem box23072_11_gram2_checked : box23072_11_gram2.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box23072_11_gram2_run box23072_11_gram2_left_eq box23072_11_gram2_right_eq box23072_11_gram3_checked box23072_11_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
