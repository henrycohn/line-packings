module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30493 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30493_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30493Pattern row30493Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box30493_12_start : Option (Grid 12) := box30493_12_startRows.map Grid.ofRows
theorem box30493_12_start_eq : (some (angleStart row30493Pattern row30493Cuts (208221114021707, 208590549928640))) = box30493_12_start := by decide +kernel

def box30493_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_start.bind (run row30493Orientation.signs 2 0xb1655061))).map Grid.toRows)
def box30493_12_gram0_run0 : Option (Grid 12) := box30493_12_gram0_run0Rows.map Grid.ofRows
theorem box30493_12_gram0_run0_eq : (box30493_12_start.bind (run row30493Orientation.signs 2 0xb1655061)) = box30493_12_gram0_run0 := by decide +kernel

theorem box30493_12_gram0_run : box30493_12_start.bind (run row30493Orientation.signs 2 0xb1655061) = box30493_12_gram0_run0 :=
  box30493_12_gram0_run0_eq

def box30493_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram0_run0 0 0 3 5 (-117589355706549) false).map Grid.toRows)
def box30493_12_gram0_left : Option (Grid 12) := box30493_12_gram0_leftRows.map Grid.ofRows
theorem box30493_12_gram0_left_eq : splitChild? row30493Orientation.signs box30493_12_gram0_run0 0 0 3 5 (-117589355706549) false = box30493_12_gram0_left := by decide +kernel

def box30493_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram0_run0 0 0 3 5 (-117589355706549) true).map Grid.toRows)
def box30493_12_gram0_right : Option (Grid 12) := box30493_12_gram0_rightRows.map Grid.ofRows
theorem box30493_12_gram0_right_eq : splitChild? row30493Orientation.signs box30493_12_gram0_run0 0 0 3 5 (-117589355706549) true = box30493_12_gram0_right := by decide +kernel

theorem box30493_12_gram12_run : box30493_12_gram0_right.bind (run row30493Orientation.signs 0 0x0) = box30493_12_gram0_right :=
  run_from_zero row30493Orientation.signs 0 box30493_12_gram0_right

def box30493_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram0_right 0 0 2 3 (102363927392846) false).map Grid.toRows)
def box30493_12_gram12_left : Option (Grid 12) := box30493_12_gram12_leftRows.map Grid.ofRows
theorem box30493_12_gram12_left_eq : splitChild? row30493Orientation.signs box30493_12_gram0_right 0 0 2 3 (102363927392846) false = box30493_12_gram12_left := by decide +kernel

def box30493_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram0_right 0 0 2 3 (102363927392846) true).map Grid.toRows)
def box30493_12_gram12_right : Option (Grid 12) := box30493_12_gram12_rightRows.map Grid.ofRows
theorem box30493_12_gram12_right_eq : splitChild? row30493Orientation.signs box30493_12_gram0_right 0 0 2 3 (102363927392846) true = box30493_12_gram12_right := by decide +kernel

theorem box30493_12_gram13_run : box30493_12_gram12_left.bind (run row30493Orientation.signs 0 0x0) = box30493_12_gram12_left :=
  run_from_zero row30493Orientation.signs 0 box30493_12_gram12_left

def box30493_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram12_left 0 0 3 5 (-72088758595504) false).map Grid.toRows)
def box30493_12_gram13_left : Option (Grid 12) := box30493_12_gram13_leftRows.map Grid.ofRows
theorem box30493_12_gram13_left_eq : splitChild? row30493Orientation.signs box30493_12_gram12_left 0 0 3 5 (-72088758595504) false = box30493_12_gram13_left := by decide +kernel

def box30493_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram12_left 0 0 3 5 (-72088758595504) true).map Grid.toRows)
def box30493_12_gram13_right : Option (Grid 12) := box30493_12_gram13_rightRows.map Grid.ofRows
theorem box30493_12_gram13_right_eq : splitChild? row30493Orientation.signs box30493_12_gram12_left 0 0 3 5 (-72088758595504) true = box30493_12_gram13_right := by decide +kernel

theorem box30493_12_gram14_run : box30493_12_gram13_left.bind (run row30493Orientation.signs 0 0x0) = box30493_12_gram13_left :=
  run_from_zero row30493Orientation.signs 0 box30493_12_gram13_left

def box30493_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram13_left 0 0 2 3 (64476044438652) false).map Grid.toRows)
def box30493_12_gram14_left : Option (Grid 12) := box30493_12_gram14_leftRows.map Grid.ofRows
theorem box30493_12_gram14_left_eq : splitChild? row30493Orientation.signs box30493_12_gram13_left 0 0 2 3 (64476044438652) false = box30493_12_gram14_left := by decide +kernel

def box30493_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram13_left 0 0 2 3 (64476044438652) true).map Grid.toRows)
def box30493_12_gram14_right : Option (Grid 12) := box30493_12_gram14_rightRows.map Grid.ofRows
theorem box30493_12_gram14_right_eq : splitChild? row30493Orientation.signs box30493_12_gram13_left 0 0 2 3 (64476044438652) true = box30493_12_gram14_right := by decide +kernel

theorem box30493_12_gram16_run : box30493_12_gram14_right.bind (run row30493Orientation.signs 0 0x0) = box30493_12_gram14_right :=
  run_from_zero row30493Orientation.signs 0 box30493_12_gram14_right

def box30493_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram14_right 0 0 3 5 (-94839057151027) false).map Grid.toRows)
def box30493_12_gram16_left : Option (Grid 12) := box30493_12_gram16_leftRows.map Grid.ofRows
theorem box30493_12_gram16_left_eq : splitChild? row30493Orientation.signs box30493_12_gram14_right 0 0 3 5 (-94839057151027) false = box30493_12_gram16_left := by decide +kernel

def box30493_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram14_right 0 0 3 5 (-94839057151027) true).map Grid.toRows)
def box30493_12_gram16_right : Option (Grid 12) := box30493_12_gram16_rightRows.map Grid.ofRows
theorem box30493_12_gram16_right_eq : splitChild? row30493Orientation.signs box30493_12_gram14_right 0 0 3 5 (-94839057151027) true = box30493_12_gram16_right := by decide +kernel

theorem box30493_12_gram17_run : box30493_12_gram16_left.bind (run row30493Orientation.signs 0 0x0) = box30493_12_gram16_left :=
  run_from_zero row30493Orientation.signs 0 box30493_12_gram16_left

def box30493_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram16_left 0 0 2 3 (83419985915749) false).map Grid.toRows)
def box30493_12_gram17_left : Option (Grid 12) := box30493_12_gram17_leftRows.map Grid.ofRows
theorem box30493_12_gram17_left_eq : splitChild? row30493Orientation.signs box30493_12_gram16_left 0 0 2 3 (83419985915749) false = box30493_12_gram17_left := by decide +kernel

def box30493_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram16_left 0 0 2 3 (83419985915749) true).map Grid.toRows)
def box30493_12_gram17_right : Option (Grid 12) := box30493_12_gram17_rightRows.map Grid.ofRows
theorem box30493_12_gram17_right_eq : splitChild? row30493Orientation.signs box30493_12_gram16_left 0 0 2 3 (83419985915749) true = box30493_12_gram17_right := by decide +kernel

def box30493_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram17_left.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
def box30493_12_gram18_run0 : Option (Grid 12) := box30493_12_gram18_run0Rows.map Grid.ofRows
theorem box30493_12_gram18_run0_eq : (box30493_12_gram17_left.bind (run row30493Orientation.signs 1 0x7032)) = box30493_12_gram18_run0 := by decide +kernel

theorem box30493_12_gram18_run : box30493_12_gram17_left.bind (run row30493Orientation.signs 1 0x7032) = box30493_12_gram18_run0 :=
  box30493_12_gram18_run0_eq

def box30493_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram18_run0 0 0 3 5 (-106214206428788) false).map Grid.toRows)
def box30493_12_gram18_left : Option (Grid 12) := box30493_12_gram18_leftRows.map Grid.ofRows
theorem box30493_12_gram18_left_eq : splitChild? row30493Orientation.signs box30493_12_gram18_run0 0 0 3 5 (-106214206428788) false = box30493_12_gram18_left := by decide +kernel

def box30493_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram18_run0 0 0 3 5 (-106214206428788) true).map Grid.toRows)
def box30493_12_gram18_right : Option (Grid 12) := box30493_12_gram18_rightRows.map Grid.ofRows
theorem box30493_12_gram18_right_eq : splitChild? row30493Orientation.signs box30493_12_gram18_run0 0 0 3 5 (-106214206428788) true = box30493_12_gram18_right := by decide +kernel

def box30493_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram18_left.bind (run row30493Orientation.signs 4 0xb360b07521535032))).map Grid.toRows)
def box30493_12_gram19_run0 : Option (Grid 12) := box30493_12_gram19_run0Rows.map Grid.ofRows
theorem box30493_12_gram19_run0_eq : (box30493_12_gram18_left.bind (run row30493Orientation.signs 4 0xb360b07521535032)) = box30493_12_gram19_run0 := by decide +kernel

theorem box30493_12_gram19_run : box30493_12_gram18_left.bind (run row30493Orientation.signs 4 0xb360b07521535032) = box30493_12_gram19_run0 :=
  box30493_12_gram19_run0_eq

def box30493_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram19_run0 0 0 2 3 (73948015177200) false).map Grid.toRows)
def box30493_12_gram19_left : Option (Grid 12) := box30493_12_gram19_leftRows.map Grid.ofRows
theorem box30493_12_gram19_left_eq : splitChild? row30493Orientation.signs box30493_12_gram19_run0 0 0 2 3 (73948015177200) false = box30493_12_gram19_left := by decide +kernel

def box30493_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram19_run0 0 0 2 3 (73948015177200) true).map Grid.toRows)
def box30493_12_gram19_right : Option (Grid 12) := box30493_12_gram19_rightRows.map Grid.ofRows
theorem box30493_12_gram19_right_eq : splitChild? row30493Orientation.signs box30493_12_gram19_run0 0 0 2 3 (73948015177200) true = box30493_12_gram19_right := by decide +kernel

theorem box30493_12_gram80_run : box30493_12_gram16_right.bind (run row30493Orientation.signs 0 0x0) = box30493_12_gram16_right :=
  run_from_zero row30493Orientation.signs 0 box30493_12_gram16_right

def box30493_12_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram16_right 0 0 2 3 (83419985915749) false).map Grid.toRows)
def box30493_12_gram80_left : Option (Grid 12) := box30493_12_gram80_leftRows.map Grid.ofRows
theorem box30493_12_gram80_left_eq : splitChild? row30493Orientation.signs box30493_12_gram16_right 0 0 2 3 (83419985915749) false = box30493_12_gram80_left := by decide +kernel

def box30493_12_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram16_right 0 0 2 3 (83419985915749) true).map Grid.toRows)
def box30493_12_gram80_right : Option (Grid 12) := box30493_12_gram80_rightRows.map Grid.ofRows
theorem box30493_12_gram80_right_eq : splitChild? row30493Orientation.signs box30493_12_gram16_right 0 0 2 3 (83419985915749) true = box30493_12_gram80_right := by decide +kernel

def box30493_12_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram80_left.bind (run row30493Orientation.signs 2 0x87207032))).map Grid.toRows)
def box30493_12_gram81_run0 : Option (Grid 12) := box30493_12_gram81_run0Rows.map Grid.ofRows
theorem box30493_12_gram81_run0_eq : (box30493_12_gram80_left.bind (run row30493Orientation.signs 2 0x87207032)) = box30493_12_gram81_run0 := by decide +kernel

theorem box30493_12_gram81_run : box30493_12_gram80_left.bind (run row30493Orientation.signs 2 0x87207032) = box30493_12_gram81_run0 :=
  box30493_12_gram81_run0_eq

def box30493_12_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram81_run0 0 0 3 5 (-83463907873266) false).map Grid.toRows)
def box30493_12_gram81_left : Option (Grid 12) := box30493_12_gram81_leftRows.map Grid.ofRows
theorem box30493_12_gram81_left_eq : splitChild? row30493Orientation.signs box30493_12_gram81_run0 0 0 3 5 (-83463907873266) false = box30493_12_gram81_left := by decide +kernel

def box30493_12_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram81_run0 0 0 3 5 (-83463907873266) true).map Grid.toRows)
def box30493_12_gram81_right : Option (Grid 12) := box30493_12_gram81_rightRows.map Grid.ofRows
theorem box30493_12_gram81_right_eq : splitChild? row30493Orientation.signs box30493_12_gram81_run0 0 0 3 5 (-83463907873266) true = box30493_12_gram81_right := by decide +kernel

def box30493_12_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram80_right.bind (run row30493Orientation.signs 2 0x95327032))).map Grid.toRows)
def box30493_12_gram106_run0 : Option (Grid 12) := box30493_12_gram106_run0Rows.map Grid.ofRows
theorem box30493_12_gram106_run0_eq : (box30493_12_gram80_right.bind (run row30493Orientation.signs 2 0x95327032)) = box30493_12_gram106_run0 := by decide +kernel

theorem box30493_12_gram106_run : box30493_12_gram80_right.bind (run row30493Orientation.signs 2 0x95327032) = box30493_12_gram106_run0 :=
  box30493_12_gram106_run0_eq

def box30493_12_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram106_run0 0 0 3 5 (-83463907873266) false).map Grid.toRows)
def box30493_12_gram106_left : Option (Grid 12) := box30493_12_gram106_leftRows.map Grid.ofRows
theorem box30493_12_gram106_left_eq : splitChild? row30493Orientation.signs box30493_12_gram106_run0 0 0 3 5 (-83463907873266) false = box30493_12_gram106_left := by decide +kernel

def box30493_12_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram106_run0 0 0 3 5 (-83463907873266) true).map Grid.toRows)
def box30493_12_gram106_right : Option (Grid 12) := box30493_12_gram106_rightRows.map Grid.ofRows
theorem box30493_12_gram106_right_eq : splitChild? row30493Orientation.signs box30493_12_gram106_run0 0 0 3 5 (-83463907873266) true = box30493_12_gram106_right := by decide +kernel

theorem box30493_12_gram137_run : box30493_12_gram13_right.bind (run row30493Orientation.signs 0 0x0) = box30493_12_gram13_right :=
  run_from_zero row30493Orientation.signs 0 box30493_12_gram13_right

def box30493_12_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram13_right 0 0 2 3 (64476044438652) false).map Grid.toRows)
def box30493_12_gram137_left : Option (Grid 12) := box30493_12_gram137_leftRows.map Grid.ofRows
theorem box30493_12_gram137_left_eq : splitChild? row30493Orientation.signs box30493_12_gram13_right 0 0 2 3 (64476044438652) false = box30493_12_gram137_left := by decide +kernel

def box30493_12_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram13_right 0 0 2 3 (64476044438652) true).map Grid.toRows)
def box30493_12_gram137_right : Option (Grid 12) := box30493_12_gram137_rightRows.map Grid.ofRows
theorem box30493_12_gram137_right_eq : splitChild? row30493Orientation.signs box30493_12_gram13_right 0 0 2 3 (64476044438652) true = box30493_12_gram137_right := by decide +kernel

def box30493_12_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram137_right.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
def box30493_12_gram139_run0 : Option (Grid 12) := box30493_12_gram139_run0Rows.map Grid.ofRows
theorem box30493_12_gram139_run0_eq : (box30493_12_gram137_right.bind (run row30493Orientation.signs 1 0x7032)) = box30493_12_gram139_run0 := by decide +kernel

theorem box30493_12_gram139_run : box30493_12_gram137_right.bind (run row30493Orientation.signs 1 0x7032) = box30493_12_gram139_run0 :=
  box30493_12_gram139_run0_eq

def box30493_12_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram139_run0 0 0 3 5 (-49338460039981) false).map Grid.toRows)
def box30493_12_gram139_left : Option (Grid 12) := box30493_12_gram139_leftRows.map Grid.ofRows
theorem box30493_12_gram139_left_eq : splitChild? row30493Orientation.signs box30493_12_gram139_run0 0 0 3 5 (-49338460039981) false = box30493_12_gram139_left := by decide +kernel

def box30493_12_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram139_run0 0 0 3 5 (-49338460039981) true).map Grid.toRows)
def box30493_12_gram139_right : Option (Grid 12) := box30493_12_gram139_rightRows.map Grid.ofRows
theorem box30493_12_gram139_right_eq : splitChild? row30493Orientation.signs box30493_12_gram139_run0 0 0 3 5 (-49338460039981) true = box30493_12_gram139_right := by decide +kernel

theorem box30493_12_gram140_run : box30493_12_gram139_left.bind (run row30493Orientation.signs 0 0x0) = box30493_12_gram139_left :=
  run_from_zero row30493Orientation.signs 0 box30493_12_gram139_left

def box30493_12_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram139_left 0 0 2 3 (83419985915749) false).map Grid.toRows)
def box30493_12_gram140_left : Option (Grid 12) := box30493_12_gram140_leftRows.map Grid.ofRows
theorem box30493_12_gram140_left_eq : splitChild? row30493Orientation.signs box30493_12_gram139_left 0 0 2 3 (83419985915749) false = box30493_12_gram140_left := by decide +kernel

def box30493_12_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram139_left 0 0 2 3 (83419985915749) true).map Grid.toRows)
def box30493_12_gram140_right : Option (Grid 12) := box30493_12_gram140_rightRows.map Grid.ofRows
theorem box30493_12_gram140_right_eq : splitChild? row30493Orientation.signs box30493_12_gram139_left 0 0 2 3 (83419985915749) true = box30493_12_gram140_right := by decide +kernel

def box30493_12_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram140_left.bind (run row30493Orientation.signs 3 0x956363527032))).map Grid.toRows)
def box30493_12_gram141_run0 : Option (Grid 12) := box30493_12_gram141_run0Rows.map Grid.ofRows
theorem box30493_12_gram141_run0_eq : (box30493_12_gram140_left.bind (run row30493Orientation.signs 3 0x956363527032)) = box30493_12_gram141_run0 := by decide +kernel

theorem box30493_12_gram141_run : box30493_12_gram140_left.bind (run row30493Orientation.signs 3 0x956363527032) = box30493_12_gram141_run0 :=
  box30493_12_gram141_run0_eq

def box30493_12_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram141_run0 0 0 3 5 (-60713609317743) false).map Grid.toRows)
def box30493_12_gram141_left : Option (Grid 12) := box30493_12_gram141_leftRows.map Grid.ofRows
theorem box30493_12_gram141_left_eq : splitChild? row30493Orientation.signs box30493_12_gram141_run0 0 0 3 5 (-60713609317743) false = box30493_12_gram141_left := by decide +kernel

def box30493_12_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram141_run0 0 0 3 5 (-60713609317743) true).map Grid.toRows)
def box30493_12_gram141_right : Option (Grid 12) := box30493_12_gram141_rightRows.map Grid.ofRows
theorem box30493_12_gram141_right_eq : splitChild? row30493Orientation.signs box30493_12_gram141_run0 0 0 3 5 (-60713609317743) true = box30493_12_gram141_right := by decide +kernel

theorem box30493_12_gram156_run : box30493_12_gram140_right.bind (run row30493Orientation.signs 0 0x0) = box30493_12_gram140_right :=
  run_from_zero row30493Orientation.signs 0 box30493_12_gram140_right

def box30493_12_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram140_right 0 0 3 5 (-60713609317743) false).map Grid.toRows)
def box30493_12_gram156_left : Option (Grid 12) := box30493_12_gram156_leftRows.map Grid.ofRows
theorem box30493_12_gram156_left_eq : splitChild? row30493Orientation.signs box30493_12_gram140_right 0 0 3 5 (-60713609317743) false = box30493_12_gram156_left := by decide +kernel

def box30493_12_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram140_right 0 0 3 5 (-60713609317743) true).map Grid.toRows)
def box30493_12_gram156_right : Option (Grid 12) := box30493_12_gram156_rightRows.map Grid.ofRows
theorem box30493_12_gram156_right_eq : splitChild? row30493Orientation.signs box30493_12_gram140_right 0 0 3 5 (-60713609317743) true = box30493_12_gram156_right := by decide +kernel

def box30493_12_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram12_right.bind (run row30493Orientation.signs 3 0xb26398322130))).map Grid.toRows)
def box30493_12_gram188_run0 : Option (Grid 12) := box30493_12_gram188_run0Rows.map Grid.ofRows
theorem box30493_12_gram188_run0_eq : (box30493_12_gram12_right.bind (run row30493Orientation.signs 3 0xb26398322130)) = box30493_12_gram188_run0 := by decide +kernel

theorem box30493_12_gram188_run : box30493_12_gram12_right.bind (run row30493Orientation.signs 3 0xb26398322130) = box30493_12_gram188_run0 :=
  box30493_12_gram188_run0_eq

def box30493_12_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram188_run0 0 0 3 5 (-72088758595504) false).map Grid.toRows)
def box30493_12_gram188_left : Option (Grid 12) := box30493_12_gram188_leftRows.map Grid.ofRows
theorem box30493_12_gram188_left_eq : splitChild? row30493Orientation.signs box30493_12_gram188_run0 0 0 3 5 (-72088758595504) false = box30493_12_gram188_left := by decide +kernel

def box30493_12_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram188_run0 0 0 3 5 (-72088758595504) true).map Grid.toRows)
def box30493_12_gram188_right : Option (Grid 12) := box30493_12_gram188_rightRows.map Grid.ofRows
theorem box30493_12_gram188_right_eq : splitChild? row30493Orientation.signs box30493_12_gram188_run0 0 0 3 5 (-72088758595504) true = box30493_12_gram188_right := by decide +kernel

def box30493_12_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram188_left.bind (run row30493Orientation.signs 5 0xb3727032312032652153))).map Grid.toRows)
def box30493_12_gram189_run0 : Option (Grid 12) := box30493_12_gram189_run0Rows.map Grid.ofRows
theorem box30493_12_gram189_run0_eq : (box30493_12_gram188_left.bind (run row30493Orientation.signs 5 0xb3727032312032652153)) = box30493_12_gram189_run0 := by decide +kernel

theorem box30493_12_gram189_run : box30493_12_gram188_left.bind (run row30493Orientation.signs 5 0xb3727032312032652153) = box30493_12_gram189_run0 :=
  box30493_12_gram189_run0_eq

def box30493_12_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram189_run0 0 0 3 5 (-94839057151027) false).map Grid.toRows)
def box30493_12_gram189_left : Option (Grid 12) := box30493_12_gram189_leftRows.map Grid.ofRows
theorem box30493_12_gram189_left_eq : splitChild? row30493Orientation.signs box30493_12_gram189_run0 0 0 3 5 (-94839057151027) false = box30493_12_gram189_left := by decide +kernel

def box30493_12_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram189_run0 0 0 3 5 (-94839057151027) true).map Grid.toRows)
def box30493_12_gram189_right : Option (Grid 12) := box30493_12_gram189_rightRows.map Grid.ofRows
theorem box30493_12_gram189_right_eq : splitChild? row30493Orientation.signs box30493_12_gram189_run0 0 0 3 5 (-94839057151027) true = box30493_12_gram189_right := by decide +kernel

def box30493_12_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram189_right.bind (run row30493Orientation.signs 2 0x32657153))).map Grid.toRows)
def box30493_12_gram191_run0 : Option (Grid 12) := box30493_12_gram191_run0Rows.map Grid.ofRows
theorem box30493_12_gram191_run0_eq : (box30493_12_gram189_right.bind (run row30493Orientation.signs 2 0x32657153)) = box30493_12_gram191_run0 := by decide +kernel

theorem box30493_12_gram191_run : box30493_12_gram189_right.bind (run row30493Orientation.signs 2 0x32657153) = box30493_12_gram191_run0 :=
  box30493_12_gram191_run0_eq

def box30493_12_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram191_run0 0 0 2 3 (117306281240626) false).map Grid.toRows)
def box30493_12_gram191_left : Option (Grid 12) := box30493_12_gram191_leftRows.map Grid.ofRows
theorem box30493_12_gram191_left_eq : splitChild? row30493Orientation.signs box30493_12_gram191_run0 0 0 2 3 (117306281240626) false = box30493_12_gram191_left := by decide +kernel

def box30493_12_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram191_run0 0 0 2 3 (117306281240626) true).map Grid.toRows)
def box30493_12_gram191_right : Option (Grid 12) := box30493_12_gram191_rightRows.map Grid.ofRows
theorem box30493_12_gram191_right_eq : splitChild? row30493Orientation.signs box30493_12_gram191_run0 0 0 2 3 (117306281240626) true = box30493_12_gram191_right := by decide +kernel

theorem box30493_12_gram206_run : box30493_12_gram188_right.bind (run row30493Orientation.signs 0 0x0) = box30493_12_gram188_right :=
  run_from_zero row30493Orientation.signs 0 box30493_12_gram188_right

def box30493_12_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram188_right 0 0 2 3 (133003127764581) false).map Grid.toRows)
def box30493_12_gram206_left : Option (Grid 12) := box30493_12_gram206_leftRows.map Grid.ofRows
theorem box30493_12_gram206_left_eq : splitChild? row30493Orientation.signs box30493_12_gram188_right 0 0 2 3 (133003127764581) false = box30493_12_gram206_left := by decide +kernel

def box30493_12_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram188_right 0 0 2 3 (133003127764581) true).map Grid.toRows)
def box30493_12_gram206_right : Option (Grid 12) := box30493_12_gram206_rightRows.map Grid.ofRows
theorem box30493_12_gram206_right_eq : splitChild? row30493Orientation.signs box30493_12_gram188_right 0 0 2 3 (133003127764581) true = box30493_12_gram206_right := by decide +kernel

def box30493_12_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram206_left.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
def box30493_12_gram207_run0 : Option (Grid 12) := box30493_12_gram207_run0Rows.map Grid.ofRows
theorem box30493_12_gram207_run0_eq : (box30493_12_gram206_left.bind (run row30493Orientation.signs 1 0x7032)) = box30493_12_gram207_run0 := by decide +kernel

theorem box30493_12_gram207_run : box30493_12_gram206_left.bind (run row30493Orientation.signs 1 0x7032) = box30493_12_gram207_run0 :=
  box30493_12_gram207_run0_eq

def box30493_12_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram207_run0 0 0 3 5 (-49338460039981) false).map Grid.toRows)
def box30493_12_gram207_left : Option (Grid 12) := box30493_12_gram207_leftRows.map Grid.ofRows
theorem box30493_12_gram207_left_eq : splitChild? row30493Orientation.signs box30493_12_gram207_run0 0 0 3 5 (-49338460039981) false = box30493_12_gram207_left := by decide +kernel

def box30493_12_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram207_run0 0 0 3 5 (-49338460039981) true).map Grid.toRows)
def box30493_12_gram207_right : Option (Grid 12) := box30493_12_gram207_rightRows.map Grid.ofRows
theorem box30493_12_gram207_right_eq : splitChild? row30493Orientation.signs box30493_12_gram207_run0 0 0 3 5 (-49338460039981) true = box30493_12_gram207_right := by decide +kernel

theorem box30493_12_gram208_run : box30493_12_gram207_left.bind (run row30493Orientation.signs 0 0x0) = box30493_12_gram207_left :=
  run_from_zero row30493Orientation.signs 0 box30493_12_gram207_left

def box30493_12_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram207_left 0 0 2 3 (117683527578713) false).map Grid.toRows)
def box30493_12_gram208_left : Option (Grid 12) := box30493_12_gram208_leftRows.map Grid.ofRows
theorem box30493_12_gram208_left_eq : splitChild? row30493Orientation.signs box30493_12_gram207_left 0 0 2 3 (117683527578713) false = box30493_12_gram208_left := by decide +kernel

def box30493_12_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram207_left 0 0 2 3 (117683527578713) true).map Grid.toRows)
def box30493_12_gram208_right : Option (Grid 12) := box30493_12_gram208_rightRows.map Grid.ofRows
theorem box30493_12_gram208_right_eq : splitChild? row30493Orientation.signs box30493_12_gram207_left 0 0 2 3 (117683527578713) true = box30493_12_gram208_right := by decide +kernel

def box30493_12_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram208_left.bind (run row30493Orientation.signs 2 0x31202153))).map Grid.toRows)
def box30493_12_gram209_run0 : Option (Grid 12) := box30493_12_gram209_run0Rows.map Grid.ofRows
theorem box30493_12_gram209_run0_eq : (box30493_12_gram208_left.bind (run row30493Orientation.signs 2 0x31202153)) = box30493_12_gram209_run0 := by decide +kernel

theorem box30493_12_gram209_run : box30493_12_gram208_left.bind (run row30493Orientation.signs 2 0x31202153) = box30493_12_gram209_run0 :=
  box30493_12_gram209_run0_eq

def box30493_12_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram209_run0 0 0 3 5 (-60713609317743) false).map Grid.toRows)
def box30493_12_gram209_left : Option (Grid 12) := box30493_12_gram209_leftRows.map Grid.ofRows
theorem box30493_12_gram209_left_eq : splitChild? row30493Orientation.signs box30493_12_gram209_run0 0 0 3 5 (-60713609317743) false = box30493_12_gram209_left := by decide +kernel

def box30493_12_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram209_run0 0 0 3 5 (-60713609317743) true).map Grid.toRows)
def box30493_12_gram209_right : Option (Grid 12) := box30493_12_gram209_rightRows.map Grid.ofRows
theorem box30493_12_gram209_right_eq : splitChild? row30493Orientation.signs box30493_12_gram209_run0 0 0 3 5 (-60713609317743) true = box30493_12_gram209_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
