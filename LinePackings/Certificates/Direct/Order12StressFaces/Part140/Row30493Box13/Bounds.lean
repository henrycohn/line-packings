module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30493 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30493_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30493Pattern row30493Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box30493_13_start : Option (Grid 12) := box30493_13_startRows.map Grid.ofRows
theorem box30493_13_start_eq : (some (angleStart row30493Pattern row30493Cuts (208590549928640, 208959985835573))) = box30493_13_start := by decide +kernel

def box30493_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_start.bind (run row30493Orientation.signs 2 0xb1655061))).map Grid.toRows)
def box30493_13_gram0_run0 : Option (Grid 12) := box30493_13_gram0_run0Rows.map Grid.ofRows
theorem box30493_13_gram0_run0_eq : (box30493_13_start.bind (run row30493Orientation.signs 2 0xb1655061)) = box30493_13_gram0_run0 := by decide +kernel

theorem box30493_13_gram0_run : box30493_13_start.bind (run row30493Orientation.signs 2 0xb1655061) = box30493_13_gram0_run0 :=
  box30493_13_gram0_run0_eq

def box30493_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram0_run0 0 0 3 5 (-118321138968951) false).map Grid.toRows)
def box30493_13_gram0_left : Option (Grid 12) := box30493_13_gram0_leftRows.map Grid.ofRows
theorem box30493_13_gram0_left_eq : splitChild? row30493Orientation.signs box30493_13_gram0_run0 0 0 3 5 (-118321138968951) false = box30493_13_gram0_left := by decide +kernel

def box30493_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram0_run0 0 0 3 5 (-118321138968951) true).map Grid.toRows)
def box30493_13_gram0_right : Option (Grid 12) := box30493_13_gram0_rightRows.map Grid.ofRows
theorem box30493_13_gram0_right_eq : splitChild? row30493Orientation.signs box30493_13_gram0_run0 0 0 3 5 (-118321138968951) true = box30493_13_gram0_right := by decide +kernel

theorem box30493_13_gram8_run : box30493_13_gram0_right.bind (run row30493Orientation.signs 0 0x0) = box30493_13_gram0_right :=
  run_from_zero row30493Orientation.signs 0 box30493_13_gram0_right

def box30493_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram0_right 0 0 2 3 (102184143185146) false).map Grid.toRows)
def box30493_13_gram8_left : Option (Grid 12) := box30493_13_gram8_leftRows.map Grid.ofRows
theorem box30493_13_gram8_left_eq : splitChild? row30493Orientation.signs box30493_13_gram0_right 0 0 2 3 (102184143185146) false = box30493_13_gram8_left := by decide +kernel

def box30493_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram0_right 0 0 2 3 (102184143185146) true).map Grid.toRows)
def box30493_13_gram8_right : Option (Grid 12) := box30493_13_gram8_rightRows.map Grid.ofRows
theorem box30493_13_gram8_right_eq : splitChild? row30493Orientation.signs box30493_13_gram0_right 0 0 2 3 (102184143185146) true = box30493_13_gram8_right := by decide +kernel

theorem box30493_13_gram9_run : box30493_13_gram8_left.bind (run row30493Orientation.signs 0 0x0) = box30493_13_gram8_left :=
  run_from_zero row30493Orientation.signs 0 box30493_13_gram8_left

def box30493_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram8_left 0 0 3 5 (-73001715535640) false).map Grid.toRows)
def box30493_13_gram9_left : Option (Grid 12) := box30493_13_gram9_leftRows.map Grid.ofRows
theorem box30493_13_gram9_left_eq : splitChild? row30493Orientation.signs box30493_13_gram8_left 0 0 3 5 (-73001715535640) false = box30493_13_gram9_left := by decide +kernel

def box30493_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram8_left 0 0 3 5 (-73001715535640) true).map Grid.toRows)
def box30493_13_gram9_right : Option (Grid 12) := box30493_13_gram9_rightRows.map Grid.ofRows
theorem box30493_13_gram9_right_eq : splitChild? row30493Orientation.signs box30493_13_gram8_left 0 0 3 5 (-73001715535640) true = box30493_13_gram9_right := by decide +kernel

theorem box30493_13_gram10_run : box30493_13_gram9_left.bind (run row30493Orientation.signs 0 0x0) = box30493_13_gram9_left :=
  run_from_zero row30493Orientation.signs 0 box30493_13_gram9_left

def box30493_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram9_left 0 0 2 3 (64933217643737) false).map Grid.toRows)
def box30493_13_gram10_left : Option (Grid 12) := box30493_13_gram10_leftRows.map Grid.ofRows
theorem box30493_13_gram10_left_eq : splitChild? row30493Orientation.signs box30493_13_gram9_left 0 0 2 3 (64933217643737) false = box30493_13_gram10_left := by decide +kernel

def box30493_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram9_left 0 0 2 3 (64933217643737) true).map Grid.toRows)
def box30493_13_gram10_right : Option (Grid 12) := box30493_13_gram10_rightRows.map Grid.ofRows
theorem box30493_13_gram10_right_eq : splitChild? row30493Orientation.signs box30493_13_gram9_left 0 0 2 3 (64933217643737) true = box30493_13_gram10_right := by decide +kernel

theorem box30493_13_gram12_run : box30493_13_gram10_right.bind (run row30493Orientation.signs 0 0x0) = box30493_13_gram10_right :=
  run_from_zero row30493Orientation.signs 0 box30493_13_gram10_right

def box30493_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram10_right 0 0 3 5 (-95661427252296) false).map Grid.toRows)
def box30493_13_gram12_left : Option (Grid 12) := box30493_13_gram12_leftRows.map Grid.ofRows
theorem box30493_13_gram12_left_eq : splitChild? row30493Orientation.signs box30493_13_gram10_right 0 0 3 5 (-95661427252296) false = box30493_13_gram12_left := by decide +kernel

def box30493_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram10_right 0 0 3 5 (-95661427252296) true).map Grid.toRows)
def box30493_13_gram12_right : Option (Grid 12) := box30493_13_gram12_rightRows.map Grid.ofRows
theorem box30493_13_gram12_right_eq : splitChild? row30493Orientation.signs box30493_13_gram10_right 0 0 3 5 (-95661427252296) true = box30493_13_gram12_right := by decide +kernel

theorem box30493_13_gram13_run : box30493_13_gram12_left.bind (run row30493Orientation.signs 0 0x0) = box30493_13_gram12_left :=
  run_from_zero row30493Orientation.signs 0 box30493_13_gram12_left

def box30493_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram12_left 0 0 2 3 (83558680414441) false).map Grid.toRows)
def box30493_13_gram13_left : Option (Grid 12) := box30493_13_gram13_leftRows.map Grid.ofRows
theorem box30493_13_gram13_left_eq : splitChild? row30493Orientation.signs box30493_13_gram12_left 0 0 2 3 (83558680414441) false = box30493_13_gram13_left := by decide +kernel

def box30493_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram12_left 0 0 2 3 (83558680414441) true).map Grid.toRows)
def box30493_13_gram13_right : Option (Grid 12) := box30493_13_gram13_rightRows.map Grid.ofRows
theorem box30493_13_gram13_right_eq : splitChild? row30493Orientation.signs box30493_13_gram12_left 0 0 2 3 (83558680414441) true = box30493_13_gram13_right := by decide +kernel

def box30493_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram13_left.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
def box30493_13_gram14_run0 : Option (Grid 12) := box30493_13_gram14_run0Rows.map Grid.ofRows
theorem box30493_13_gram14_run0_eq : (box30493_13_gram13_left.bind (run row30493Orientation.signs 1 0x7032)) = box30493_13_gram14_run0 := by decide +kernel

theorem box30493_13_gram14_run : box30493_13_gram13_left.bind (run row30493Orientation.signs 1 0x7032) = box30493_13_gram14_run0 :=
  box30493_13_gram14_run0_eq

def box30493_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram14_run0 0 0 3 5 (-106991283110624) false).map Grid.toRows)
def box30493_13_gram14_left : Option (Grid 12) := box30493_13_gram14_leftRows.map Grid.ofRows
theorem box30493_13_gram14_left_eq : splitChild? row30493Orientation.signs box30493_13_gram14_run0 0 0 3 5 (-106991283110624) false = box30493_13_gram14_left := by decide +kernel

def box30493_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram14_run0 0 0 3 5 (-106991283110624) true).map Grid.toRows)
def box30493_13_gram14_right : Option (Grid 12) := box30493_13_gram14_rightRows.map Grid.ofRows
theorem box30493_13_gram14_right_eq : splitChild? row30493Orientation.signs box30493_13_gram14_run0 0 0 3 5 (-106991283110624) true = box30493_13_gram14_right := by decide +kernel

def box30493_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram14_left.bind (run row30493Orientation.signs 5 0xb360b075715321535032))).map Grid.toRows)
def box30493_13_gram15_run0 : Option (Grid 12) := box30493_13_gram15_run0Rows.map Grid.ofRows
theorem box30493_13_gram15_run0_eq : (box30493_13_gram14_left.bind (run row30493Orientation.signs 5 0xb360b075715321535032)) = box30493_13_gram15_run0 := by decide +kernel

theorem box30493_13_gram15_run : box30493_13_gram14_left.bind (run row30493Orientation.signs 5 0xb360b075715321535032) = box30493_13_gram15_run0 :=
  box30493_13_gram15_run0_eq

def box30493_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram15_run0 0 0 2 3 (74245949029089) false).map Grid.toRows)
def box30493_13_gram15_left : Option (Grid 12) := box30493_13_gram15_leftRows.map Grid.ofRows
theorem box30493_13_gram15_left_eq : splitChild? row30493Orientation.signs box30493_13_gram15_run0 0 0 2 3 (74245949029089) false = box30493_13_gram15_left := by decide +kernel

def box30493_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram15_run0 0 0 2 3 (74245949029089) true).map Grid.toRows)
def box30493_13_gram15_right : Option (Grid 12) := box30493_13_gram15_rightRows.map Grid.ofRows
theorem box30493_13_gram15_right_eq : splitChild? row30493Orientation.signs box30493_13_gram15_run0 0 0 2 3 (74245949029089) true = box30493_13_gram15_right := by decide +kernel

def box30493_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram13_right.bind (run row30493Orientation.signs 2 0x21537032))).map Grid.toRows)
def box30493_13_gram59_run0 : Option (Grid 12) := box30493_13_gram59_run0Rows.map Grid.ofRows
theorem box30493_13_gram59_run0_eq : (box30493_13_gram13_right.bind (run row30493Orientation.signs 2 0x21537032)) = box30493_13_gram59_run0 := by decide +kernel

theorem box30493_13_gram59_run : box30493_13_gram13_right.bind (run row30493Orientation.signs 2 0x21537032) = box30493_13_gram59_run0 :=
  box30493_13_gram59_run0_eq

def box30493_13_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram59_run0 0 0 3 5 (-106991283110624) false).map Grid.toRows)
def box30493_13_gram59_left : Option (Grid 12) := box30493_13_gram59_leftRows.map Grid.ofRows
theorem box30493_13_gram59_left_eq : splitChild? row30493Orientation.signs box30493_13_gram59_run0 0 0 3 5 (-106991283110624) false = box30493_13_gram59_left := by decide +kernel

def box30493_13_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram59_run0 0 0 3 5 (-106991283110624) true).map Grid.toRows)
def box30493_13_gram59_right : Option (Grid 12) := box30493_13_gram59_rightRows.map Grid.ofRows
theorem box30493_13_gram59_right_eq : splitChild? row30493Orientation.signs box30493_13_gram59_run0 0 0 3 5 (-106991283110624) true = box30493_13_gram59_right := by decide +kernel

theorem box30493_13_gram82_run : box30493_13_gram12_right.bind (run row30493Orientation.signs 0 0x0) = box30493_13_gram12_right :=
  run_from_zero row30493Orientation.signs 0 box30493_13_gram12_right

def box30493_13_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram12_right 0 0 2 3 (83558680414441) false).map Grid.toRows)
def box30493_13_gram82_left : Option (Grid 12) := box30493_13_gram82_leftRows.map Grid.ofRows
theorem box30493_13_gram82_left_eq : splitChild? row30493Orientation.signs box30493_13_gram12_right 0 0 2 3 (83558680414441) false = box30493_13_gram82_left := by decide +kernel

def box30493_13_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram12_right 0 0 2 3 (83558680414441) true).map Grid.toRows)
def box30493_13_gram82_right : Option (Grid 12) := box30493_13_gram82_rightRows.map Grid.ofRows
theorem box30493_13_gram82_right_eq : splitChild? row30493Orientation.signs box30493_13_gram12_right 0 0 2 3 (83558680414441) true = box30493_13_gram82_right := by decide +kernel

def box30493_13_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram82_left.bind (run row30493Orientation.signs 2 0x87207032))).map Grid.toRows)
def box30493_13_gram83_run0 : Option (Grid 12) := box30493_13_gram83_run0Rows.map Grid.ofRows
theorem box30493_13_gram83_run0_eq : (box30493_13_gram82_left.bind (run row30493Orientation.signs 2 0x87207032)) = box30493_13_gram83_run0 := by decide +kernel

theorem box30493_13_gram83_run : box30493_13_gram82_left.bind (run row30493Orientation.signs 2 0x87207032) = box30493_13_gram83_run0 :=
  box30493_13_gram83_run0_eq

def box30493_13_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram83_run0 0 0 3 5 (-84331571393968) false).map Grid.toRows)
def box30493_13_gram83_left : Option (Grid 12) := box30493_13_gram83_leftRows.map Grid.ofRows
theorem box30493_13_gram83_left_eq : splitChild? row30493Orientation.signs box30493_13_gram83_run0 0 0 3 5 (-84331571393968) false = box30493_13_gram83_left := by decide +kernel

def box30493_13_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram83_run0 0 0 3 5 (-84331571393968) true).map Grid.toRows)
def box30493_13_gram83_right : Option (Grid 12) := box30493_13_gram83_rightRows.map Grid.ofRows
theorem box30493_13_gram83_right_eq : splitChild? row30493Orientation.signs box30493_13_gram83_run0 0 0 3 5 (-84331571393968) true = box30493_13_gram83_right := by decide +kernel

def box30493_13_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram82_right.bind (run row30493Orientation.signs 2 0x95327032))).map Grid.toRows)
def box30493_13_gram110_run0 : Option (Grid 12) := box30493_13_gram110_run0Rows.map Grid.ofRows
theorem box30493_13_gram110_run0_eq : (box30493_13_gram82_right.bind (run row30493Orientation.signs 2 0x95327032)) = box30493_13_gram110_run0 := by decide +kernel

theorem box30493_13_gram110_run : box30493_13_gram82_right.bind (run row30493Orientation.signs 2 0x95327032) = box30493_13_gram110_run0 :=
  box30493_13_gram110_run0_eq

def box30493_13_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram110_run0 0 0 3 5 (-84331571393968) false).map Grid.toRows)
def box30493_13_gram110_left : Option (Grid 12) := box30493_13_gram110_leftRows.map Grid.ofRows
theorem box30493_13_gram110_left_eq : splitChild? row30493Orientation.signs box30493_13_gram110_run0 0 0 3 5 (-84331571393968) false = box30493_13_gram110_left := by decide +kernel

def box30493_13_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram110_run0 0 0 3 5 (-84331571393968) true).map Grid.toRows)
def box30493_13_gram110_right : Option (Grid 12) := box30493_13_gram110_rightRows.map Grid.ofRows
theorem box30493_13_gram110_right_eq : splitChild? row30493Orientation.signs box30493_13_gram110_run0 0 0 3 5 (-84331571393968) true = box30493_13_gram110_right := by decide +kernel

theorem box30493_13_gram111_run : box30493_13_gram110_left.bind (run row30493Orientation.signs 0 0x0) = box30493_13_gram110_left :=
  run_from_zero row30493Orientation.signs 0 box30493_13_gram110_left

def box30493_13_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram110_left 0 0 2 3 (92871411799793) false).map Grid.toRows)
def box30493_13_gram111_left : Option (Grid 12) := box30493_13_gram111_leftRows.map Grid.ofRows
theorem box30493_13_gram111_left_eq : splitChild? row30493Orientation.signs box30493_13_gram110_left 0 0 2 3 (92871411799793) false = box30493_13_gram111_left := by decide +kernel

def box30493_13_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram110_left 0 0 2 3 (92871411799793) true).map Grid.toRows)
def box30493_13_gram111_right : Option (Grid 12) := box30493_13_gram111_rightRows.map Grid.ofRows
theorem box30493_13_gram111_right_eq : splitChild? row30493Orientation.signs box30493_13_gram110_left 0 0 2 3 (92871411799793) true = box30493_13_gram111_right := by decide +kernel

def box30493_13_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram110_right.bind (run row30493Orientation.signs 2 0x87208253))).map Grid.toRows)
def box30493_13_gram132_run0 : Option (Grid 12) := box30493_13_gram132_run0Rows.map Grid.ofRows
theorem box30493_13_gram132_run0_eq : (box30493_13_gram110_right.bind (run row30493Orientation.signs 2 0x87208253)) = box30493_13_gram132_run0 := by decide +kernel

theorem box30493_13_gram132_run : box30493_13_gram110_right.bind (run row30493Orientation.signs 2 0x87208253) = box30493_13_gram132_run0 :=
  box30493_13_gram132_run0_eq

def box30493_13_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram132_run0 0 0 2 3 (92871411799793) false).map Grid.toRows)
def box30493_13_gram132_left : Option (Grid 12) := box30493_13_gram132_leftRows.map Grid.ofRows
theorem box30493_13_gram132_left_eq : splitChild? row30493Orientation.signs box30493_13_gram132_run0 0 0 2 3 (92871411799793) false = box30493_13_gram132_left := by decide +kernel

def box30493_13_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram132_run0 0 0 2 3 (92871411799793) true).map Grid.toRows)
def box30493_13_gram132_right : Option (Grid 12) := box30493_13_gram132_rightRows.map Grid.ofRows
theorem box30493_13_gram132_right_eq : splitChild? row30493Orientation.signs box30493_13_gram132_run0 0 0 2 3 (92871411799793) true = box30493_13_gram132_right := by decide +kernel

theorem box30493_13_gram147_run : box30493_13_gram9_right.bind (run row30493Orientation.signs 0 0x0) = box30493_13_gram9_right :=
  run_from_zero row30493Orientation.signs 0 box30493_13_gram9_right

def box30493_13_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram9_right 0 0 2 3 (64933217643737) false).map Grid.toRows)
def box30493_13_gram147_left : Option (Grid 12) := box30493_13_gram147_leftRows.map Grid.ofRows
theorem box30493_13_gram147_left_eq : splitChild? row30493Orientation.signs box30493_13_gram9_right 0 0 2 3 (64933217643737) false = box30493_13_gram147_left := by decide +kernel

def box30493_13_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram9_right 0 0 2 3 (64933217643737) true).map Grid.toRows)
def box30493_13_gram147_right : Option (Grid 12) := box30493_13_gram147_rightRows.map Grid.ofRows
theorem box30493_13_gram147_right_eq : splitChild? row30493Orientation.signs box30493_13_gram9_right 0 0 2 3 (64933217643737) true = box30493_13_gram147_right := by decide +kernel

def box30493_13_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram147_right.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
def box30493_13_gram149_run0 : Option (Grid 12) := box30493_13_gram149_run0Rows.map Grid.ofRows
theorem box30493_13_gram149_run0_eq : (box30493_13_gram147_right.bind (run row30493Orientation.signs 1 0x7032)) = box30493_13_gram149_run0 := by decide +kernel

theorem box30493_13_gram149_run : box30493_13_gram147_right.bind (run row30493Orientation.signs 1 0x7032) = box30493_13_gram149_run0 :=
  box30493_13_gram149_run0_eq

def box30493_13_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram149_run0 0 0 3 5 (-50342003818984) false).map Grid.toRows)
def box30493_13_gram149_left : Option (Grid 12) := box30493_13_gram149_leftRows.map Grid.ofRows
theorem box30493_13_gram149_left_eq : splitChild? row30493Orientation.signs box30493_13_gram149_run0 0 0 3 5 (-50342003818984) false = box30493_13_gram149_left := by decide +kernel

def box30493_13_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram149_run0 0 0 3 5 (-50342003818984) true).map Grid.toRows)
def box30493_13_gram149_right : Option (Grid 12) := box30493_13_gram149_rightRows.map Grid.ofRows
theorem box30493_13_gram149_right_eq : splitChild? row30493Orientation.signs box30493_13_gram149_run0 0 0 3 5 (-50342003818984) true = box30493_13_gram149_right := by decide +kernel

theorem box30493_13_gram150_run : box30493_13_gram149_left.bind (run row30493Orientation.signs 0 0x0) = box30493_13_gram149_left :=
  run_from_zero row30493Orientation.signs 0 box30493_13_gram149_left

def box30493_13_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram149_left 0 0 2 3 (83558680414441) false).map Grid.toRows)
def box30493_13_gram150_left : Option (Grid 12) := box30493_13_gram150_leftRows.map Grid.ofRows
theorem box30493_13_gram150_left_eq : splitChild? row30493Orientation.signs box30493_13_gram149_left 0 0 2 3 (83558680414441) false = box30493_13_gram150_left := by decide +kernel

def box30493_13_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram149_left 0 0 2 3 (83558680414441) true).map Grid.toRows)
def box30493_13_gram150_right : Option (Grid 12) := box30493_13_gram150_rightRows.map Grid.ofRows
theorem box30493_13_gram150_right_eq : splitChild? row30493Orientation.signs box30493_13_gram149_left 0 0 2 3 (83558680414441) true = box30493_13_gram150_right := by decide +kernel

def box30493_13_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram150_left.bind (run row30493Orientation.signs 1 0x5073))).map Grid.toRows)
def box30493_13_gram151_run0 : Option (Grid 12) := box30493_13_gram151_run0Rows.map Grid.ofRows
theorem box30493_13_gram151_run0_eq : (box30493_13_gram150_left.bind (run row30493Orientation.signs 1 0x5073)) = box30493_13_gram151_run0 := by decide +kernel

theorem box30493_13_gram151_run : box30493_13_gram150_left.bind (run row30493Orientation.signs 1 0x5073) = box30493_13_gram151_run0 :=
  box30493_13_gram151_run0_eq

def box30493_13_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram151_run0 0 0 3 5 (-61671859677312) false).map Grid.toRows)
def box30493_13_gram151_left : Option (Grid 12) := box30493_13_gram151_leftRows.map Grid.ofRows
theorem box30493_13_gram151_left_eq : splitChild? row30493Orientation.signs box30493_13_gram151_run0 0 0 3 5 (-61671859677312) false = box30493_13_gram151_left := by decide +kernel

def box30493_13_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram151_run0 0 0 3 5 (-61671859677312) true).map Grid.toRows)
def box30493_13_gram151_right : Option (Grid 12) := box30493_13_gram151_rightRows.map Grid.ofRows
theorem box30493_13_gram151_right_eq : splitChild? row30493Orientation.signs box30493_13_gram151_run0 0 0 3 5 (-61671859677312) true = box30493_13_gram151_right := by decide +kernel

theorem box30493_13_gram168_run : box30493_13_gram150_right.bind (run row30493Orientation.signs 0 0x0) = box30493_13_gram150_right :=
  run_from_zero row30493Orientation.signs 0 box30493_13_gram150_right

def box30493_13_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram150_right 0 0 3 5 (-61671859677312) false).map Grid.toRows)
def box30493_13_gram168_left : Option (Grid 12) := box30493_13_gram168_leftRows.map Grid.ofRows
theorem box30493_13_gram168_left_eq : splitChild? row30493Orientation.signs box30493_13_gram150_right 0 0 3 5 (-61671859677312) false = box30493_13_gram168_left := by decide +kernel

def box30493_13_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram150_right 0 0 3 5 (-61671859677312) true).map Grid.toRows)
def box30493_13_gram168_right : Option (Grid 12) := box30493_13_gram168_rightRows.map Grid.ofRows
theorem box30493_13_gram168_right_eq : splitChild? row30493Orientation.signs box30493_13_gram150_right 0 0 3 5 (-61671859677312) true = box30493_13_gram168_right := by decide +kernel

def box30493_13_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram168_left.bind (run row30493Orientation.signs 2 0x87208253))).map Grid.toRows)
def box30493_13_gram169_run0 : Option (Grid 12) := box30493_13_gram169_run0Rows.map Grid.ofRows
theorem box30493_13_gram169_run0_eq : (box30493_13_gram168_left.bind (run row30493Orientation.signs 2 0x87208253)) = box30493_13_gram169_run0 := by decide +kernel

theorem box30493_13_gram169_run : box30493_13_gram168_left.bind (run row30493Orientation.signs 2 0x87208253) = box30493_13_gram169_run0 :=
  box30493_13_gram169_run0_eq

def box30493_13_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram169_run0 0 0 2 3 (92871411799793) false).map Grid.toRows)
def box30493_13_gram169_left : Option (Grid 12) := box30493_13_gram169_leftRows.map Grid.ofRows
theorem box30493_13_gram169_left_eq : splitChild? row30493Orientation.signs box30493_13_gram169_run0 0 0 2 3 (92871411799793) false = box30493_13_gram169_left := by decide +kernel

def box30493_13_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram169_run0 0 0 2 3 (92871411799793) true).map Grid.toRows)
def box30493_13_gram169_right : Option (Grid 12) := box30493_13_gram169_rightRows.map Grid.ofRows
theorem box30493_13_gram169_right_eq : splitChild? row30493Orientation.signs box30493_13_gram169_run0 0 0 2 3 (92871411799793) true = box30493_13_gram169_right := by decide +kernel

def box30493_13_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram149_right.bind (run row30493Orientation.signs 3 0x63b5b3755073))).map Grid.toRows)
def box30493_13_gram191_run0 : Option (Grid 12) := box30493_13_gram191_run0Rows.map Grid.ofRows
theorem box30493_13_gram191_run0_eq : (box30493_13_gram149_right.bind (run row30493Orientation.signs 3 0x63b5b3755073)) = box30493_13_gram191_run0 := by decide +kernel

theorem box30493_13_gram191_run : box30493_13_gram149_right.bind (run row30493Orientation.signs 3 0x63b5b3755073) = box30493_13_gram191_run0 :=
  box30493_13_gram191_run0_eq

def box30493_13_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram191_run0 0 0 2 3 (83558680414441) false).map Grid.toRows)
def box30493_13_gram191_left : Option (Grid 12) := box30493_13_gram191_leftRows.map Grid.ofRows
theorem box30493_13_gram191_left_eq : splitChild? row30493Orientation.signs box30493_13_gram191_run0 0 0 2 3 (83558680414441) false = box30493_13_gram191_left := by decide +kernel

def box30493_13_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram191_run0 0 0 2 3 (83558680414441) true).map Grid.toRows)
def box30493_13_gram191_right : Option (Grid 12) := box30493_13_gram191_rightRows.map Grid.ofRows
theorem box30493_13_gram191_right_eq : splitChild? row30493Orientation.signs box30493_13_gram191_run0 0 0 2 3 (83558680414441) true = box30493_13_gram191_right := by decide +kernel

def box30493_13_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram8_right.bind (run row30493Orientation.signs 2 0xb2639832))).map Grid.toRows)
def box30493_13_gram202_run0 : Option (Grid 12) := box30493_13_gram202_run0Rows.map Grid.ofRows
theorem box30493_13_gram202_run0_eq : (box30493_13_gram8_right.bind (run row30493Orientation.signs 2 0xb2639832)) = box30493_13_gram202_run0 := by decide +kernel

theorem box30493_13_gram202_run : box30493_13_gram8_right.bind (run row30493Orientation.signs 2 0xb2639832) = box30493_13_gram202_run0 :=
  box30493_13_gram202_run0_eq

def box30493_13_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram202_run0 0 0 3 5 (-73001715535640) false).map Grid.toRows)
def box30493_13_gram202_left : Option (Grid 12) := box30493_13_gram202_leftRows.map Grid.ofRows
theorem box30493_13_gram202_left_eq : splitChild? row30493Orientation.signs box30493_13_gram202_run0 0 0 3 5 (-73001715535640) false = box30493_13_gram202_left := by decide +kernel

def box30493_13_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram202_run0 0 0 3 5 (-73001715535640) true).map Grid.toRows)
def box30493_13_gram202_right : Option (Grid 12) := box30493_13_gram202_rightRows.map Grid.ofRows
theorem box30493_13_gram202_right_eq : splitChild? row30493Orientation.signs box30493_13_gram202_run0 0 0 3 5 (-73001715535640) true = box30493_13_gram202_right := by decide +kernel

def box30493_13_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram202_left.bind (run row30493Orientation.signs 5 0xb3723120326521539532))).map Grid.toRows)
def box30493_13_gram203_run0 : Option (Grid 12) := box30493_13_gram203_run0Rows.map Grid.ofRows
theorem box30493_13_gram203_run0_eq : (box30493_13_gram202_left.bind (run row30493Orientation.signs 5 0xb3723120326521539532)) = box30493_13_gram203_run0 := by decide +kernel

theorem box30493_13_gram203_run : box30493_13_gram202_left.bind (run row30493Orientation.signs 5 0xb3723120326521539532) = box30493_13_gram203_run0 :=
  box30493_13_gram203_run0_eq

def box30493_13_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram203_run0 0 0 3 5 (-95661427252296) false).map Grid.toRows)
def box30493_13_gram203_left : Option (Grid 12) := box30493_13_gram203_leftRows.map Grid.ofRows
theorem box30493_13_gram203_left_eq : splitChild? row30493Orientation.signs box30493_13_gram203_run0 0 0 3 5 (-95661427252296) false = box30493_13_gram203_left := by decide +kernel

def box30493_13_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram203_run0 0 0 3 5 (-95661427252296) true).map Grid.toRows)
def box30493_13_gram203_right : Option (Grid 12) := box30493_13_gram203_rightRows.map Grid.ofRows
theorem box30493_13_gram203_right_eq : splitChild? row30493Orientation.signs box30493_13_gram203_run0 0 0 3 5 (-95661427252296) true = box30493_13_gram203_right := by decide +kernel

def box30493_13_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram203_right.bind (run row30493Orientation.signs 2 0x32657153))).map Grid.toRows)
def box30493_13_gram205_run0 : Option (Grid 12) := box30493_13_gram205_run0Rows.map Grid.ofRows
theorem box30493_13_gram205_run0_eq : (box30493_13_gram203_right.bind (run row30493Orientation.signs 2 0x32657153)) = box30493_13_gram205_run0 := by decide +kernel

theorem box30493_13_gram205_run : box30493_13_gram203_right.bind (run row30493Orientation.signs 2 0x32657153) = box30493_13_gram205_run0 :=
  box30493_13_gram205_run0_eq

def box30493_13_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram205_run0 0 0 2 3 (116494731403394) false).map Grid.toRows)
def box30493_13_gram205_left : Option (Grid 12) := box30493_13_gram205_leftRows.map Grid.ofRows
theorem box30493_13_gram205_left_eq : splitChild? row30493Orientation.signs box30493_13_gram205_run0 0 0 2 3 (116494731403394) false = box30493_13_gram205_left := by decide +kernel

def box30493_13_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram205_run0 0 0 2 3 (116494731403394) true).map Grid.toRows)
def box30493_13_gram205_right : Option (Grid 12) := box30493_13_gram205_rightRows.map Grid.ofRows
theorem box30493_13_gram205_right_eq : splitChild? row30493Orientation.signs box30493_13_gram205_run0 0 0 2 3 (116494731403394) true = box30493_13_gram205_right := by decide +kernel

def box30493_13_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram205_left.bind (run row30493Orientation.signs 2 0x71207032))).map Grid.toRows)
def box30493_13_gram206_run0 : Option (Grid 12) := box30493_13_gram206_run0Rows.map Grid.ofRows
theorem box30493_13_gram206_run0_eq : (box30493_13_gram205_left.bind (run row30493Orientation.signs 2 0x71207032)) = box30493_13_gram206_run0 := by decide +kernel

theorem box30493_13_gram206_run : box30493_13_gram205_left.bind (run row30493Orientation.signs 2 0x71207032) = box30493_13_gram206_run0 :=
  box30493_13_gram206_run0_eq

def box30493_13_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram206_run0 0 0 3 5 (-84331571393968) false).map Grid.toRows)
def box30493_13_gram206_left : Option (Grid 12) := box30493_13_gram206_leftRows.map Grid.ofRows
theorem box30493_13_gram206_left_eq : splitChild? row30493Orientation.signs box30493_13_gram206_run0 0 0 3 5 (-84331571393968) false = box30493_13_gram206_left := by decide +kernel

def box30493_13_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram206_run0 0 0 3 5 (-84331571393968) true).map Grid.toRows)
def box30493_13_gram206_right : Option (Grid 12) := box30493_13_gram206_rightRows.map Grid.ofRows
theorem box30493_13_gram206_right_eq : splitChild? row30493Orientation.signs box30493_13_gram206_run0 0 0 3 5 (-84331571393968) true = box30493_13_gram206_right := by decide +kernel

theorem box30493_13_gram224_run : box30493_13_gram202_right.bind (run row30493Orientation.signs 0 0x0) = box30493_13_gram202_right :=
  run_from_zero row30493Orientation.signs 0 box30493_13_gram202_right

def box30493_13_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram202_right 0 0 2 3 (132194739960944) false).map Grid.toRows)
def box30493_13_gram224_left : Option (Grid 12) := box30493_13_gram224_leftRows.map Grid.ofRows
theorem box30493_13_gram224_left_eq : splitChild? row30493Orientation.signs box30493_13_gram202_right 0 0 2 3 (132194739960944) false = box30493_13_gram224_left := by decide +kernel

def box30493_13_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram202_right 0 0 2 3 (132194739960944) true).map Grid.toRows)
def box30493_13_gram224_right : Option (Grid 12) := box30493_13_gram224_rightRows.map Grid.ofRows
theorem box30493_13_gram224_right_eq : splitChild? row30493Orientation.signs box30493_13_gram202_right 0 0 2 3 (132194739960944) true = box30493_13_gram224_right := by decide +kernel

def box30493_13_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram224_left.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
def box30493_13_gram225_run0 : Option (Grid 12) := box30493_13_gram225_run0Rows.map Grid.ofRows
theorem box30493_13_gram225_run0_eq : (box30493_13_gram224_left.bind (run row30493Orientation.signs 1 0x7032)) = box30493_13_gram225_run0 := by decide +kernel

theorem box30493_13_gram225_run : box30493_13_gram224_left.bind (run row30493Orientation.signs 1 0x7032) = box30493_13_gram225_run0 :=
  box30493_13_gram225_run0_eq

def box30493_13_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram225_run0 0 0 3 5 (-50342003818984) false).map Grid.toRows)
def box30493_13_gram225_left : Option (Grid 12) := box30493_13_gram225_leftRows.map Grid.ofRows
theorem box30493_13_gram225_left_eq : splitChild? row30493Orientation.signs box30493_13_gram225_run0 0 0 3 5 (-50342003818984) false = box30493_13_gram225_left := by decide +kernel

def box30493_13_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram225_run0 0 0 3 5 (-50342003818984) true).map Grid.toRows)
def box30493_13_gram225_right : Option (Grid 12) := box30493_13_gram225_rightRows.map Grid.ofRows
theorem box30493_13_gram225_right_eq : splitChild? row30493Orientation.signs box30493_13_gram225_run0 0 0 3 5 (-50342003818984) true = box30493_13_gram225_right := by decide +kernel

theorem box30493_13_gram226_run : box30493_13_gram225_left.bind (run row30493Orientation.signs 0 0x0) = box30493_13_gram225_left :=
  run_from_zero row30493Orientation.signs 0 box30493_13_gram225_left

def box30493_13_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram225_left 0 0 2 3 (117189441573045) false).map Grid.toRows)
def box30493_13_gram226_left : Option (Grid 12) := box30493_13_gram226_leftRows.map Grid.ofRows
theorem box30493_13_gram226_left_eq : splitChild? row30493Orientation.signs box30493_13_gram225_left 0 0 2 3 (117189441573045) false = box30493_13_gram226_left := by decide +kernel

def box30493_13_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram225_left 0 0 2 3 (117189441573045) true).map Grid.toRows)
def box30493_13_gram226_right : Option (Grid 12) := box30493_13_gram226_rightRows.map Grid.ofRows
theorem box30493_13_gram226_right_eq : splitChild? row30493Orientation.signs box30493_13_gram225_left 0 0 2 3 (117189441573045) true = box30493_13_gram226_right := by decide +kernel

def box30493_13_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram226_left.bind (run row30493Orientation.signs 2 0x50737032))).map Grid.toRows)
def box30493_13_gram227_run0 : Option (Grid 12) := box30493_13_gram227_run0Rows.map Grid.ofRows
theorem box30493_13_gram227_run0_eq : (box30493_13_gram226_left.bind (run row30493Orientation.signs 2 0x50737032)) = box30493_13_gram227_run0 := by decide +kernel

theorem box30493_13_gram227_run : box30493_13_gram226_left.bind (run row30493Orientation.signs 2 0x50737032) = box30493_13_gram227_run0 :=
  box30493_13_gram227_run0_eq

def box30493_13_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram227_run0 0 0 3 5 (-61671859677312) false).map Grid.toRows)
def box30493_13_gram227_left : Option (Grid 12) := box30493_13_gram227_leftRows.map Grid.ofRows
theorem box30493_13_gram227_left_eq : splitChild? row30493Orientation.signs box30493_13_gram227_run0 0 0 3 5 (-61671859677312) false = box30493_13_gram227_left := by decide +kernel

def box30493_13_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram227_run0 0 0 3 5 (-61671859677312) true).map Grid.toRows)
def box30493_13_gram227_right : Option (Grid 12) := box30493_13_gram227_rightRows.map Grid.ofRows
theorem box30493_13_gram227_right_eq : splitChild? row30493Orientation.signs box30493_13_gram227_run0 0 0 3 5 (-61671859677312) true = box30493_13_gram227_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
